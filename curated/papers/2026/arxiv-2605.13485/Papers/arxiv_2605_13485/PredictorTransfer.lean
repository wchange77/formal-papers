module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amirmehdi Jafari Fesharaki, Mohammadamin
   Rami, Aslan Tchamkerten, "Effective Context in Transformers: An Analysis of Fragmentation and
   Tokenization", arXiv:2605.13485 (v1), https://arxiv.org/abs/2605.13485. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_13485.Defs
public import Papers.arxiv_2605_13485.GreedyVocab
public import Papers.arxiv_2605_13485.GreedyTokenizer
public import Papers.arxiv_2605_13485.PredictorTransferBase

/-!
# Predictor Transfer Disproof, Stationary Transfer, and Tokenized Optimality

Formalizes Section 4 and Appendix
Proofs A.2–A.3 of
`arXiv:2605.13485v1` building on `PredictorTransferBase.lean`:

- Refutes the literal unguarded terminal-token finite-sequence bound (`thm:predictor_transfer`)
  via the binary prefix-closed vocabulary `boolFullTokenVocab = {0, 1, 00, 01}` and uniform source
  predictor (`literal_predictor_transfer_false`, `nonvacuous_predictorTransfer_witness`), whose
  sharp finite-sequence repairs (`predictor_transfer_interior` and
  `predictor_transfer_of_nonfull_last`) appear in `PredictorTransferBase.lean`.
- Establishes exact asymptotic population loss transfer under `tokenizedLaw`
  (`tokPopulationLossReal_transferPredictor_eq`), plus suffix-invariance lemmas
  (`sufWindow_pastWindow_eq`, `transferPredictorBySpan_pastWindow_eq`) reused in Section 4.
- Proves `cor:tok_no_loss` (`tok_no_loss`, generalizing to any two-sided stationary process, plus
  `tok_no_loss_of_isKthOrderMarkov`) via smoothed source predictors `smoothedPredictor` and the
  limit `η → 0+`.

## Main declarations

- `Papers.arxiv_2605_13485.boolFullTokenVocab`,
  `Papers.arxiv_2605_13485.unifBoolPredictor`,
  `Papers.arxiv_2605_13485.nonvacuous_predictorTransfer_witness`,
  `Papers.arxiv_2605_13485.literal_predictor_transfer_false`.
- `Papers.arxiv_2605_13485.sufWindow_pastWindow_eq`,
  `Papers.arxiv_2605_13485.transferPredictorBySpan_pastWindow_eq`,
  `Papers.arxiv_2605_13485.tokPopulationLossReal_transferPredictor_eq`.
- `Papers.arxiv_2605_13485.smoothedPredictor`,
  `Papers.arxiv_2605_13485.tendsto_sourceLossReal_smoothedPredictor`,
  `Papers.arxiv_2605_13485.tok_no_loss`,
  `Papers.arxiv_2605_13485.tok_no_loss_of_isKthOrderMarkov`.

## Source correspondence

In `main.tex`:
- Literal Theorem 4.1 (`main.tex:940-969`): refuted by `literal_predictor_transfer_false` with
  non-vacuity witness `nonvacuous_predictorTransfer_witness`.
- Stationary asymptotic loss transfer (`main.tex:971-974, 1544-1837`):
  `tokPopulationLossReal_transferPredictor_eq`.
- Corollary 4.2 (`main.tex:979-999, 1843-1889`): `tok_no_loss` and
  `tok_no_loss_of_isKthOrderMarkov`.

## Formalization Notes

- `thm:predictor_transfer` (`main.tex:940-969`) does not exclude a terminal token `z_m` satisfying
  `extSet 𝒵 z_m = Finset.univ` (`R_m = 0`). On `boolFullTokenVocab = {[false], [true],
  [false, false], [false, true]}` (`w = 1`, `w_s(1) = 1`) with uniform source predictor
  `unifBoolPredictor` (`λ_q = 1/2`), `boolTok0 = [false]` has `extSet = Finset.univ` and appears
  as the terminal token of `[false, false, false]`; `literal_predictor_transfer_false` proves
  under standard Lean axioms that no `qtilde : ContextPredictor 1 (Token boolFullTokenVocab)`
  satisfies the literal `O(1)` empirical loss bound over all nonempty `y : List Bool`.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal Topology
open Filter MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2605_13485

/-! ### 1. Concrete Terminal-Token Witness and Disproof of Literal `thm:predictor_transfer` -/

section CounterexampleDisproof

private lemma mem_boolFullTokenVocab_iff (l : List Bool) :
    l ∈ ({[false], [true], [false, false], [false, true]} : Finset (List Bool)) ↔
      l = [false] ∨ l = [true] ∨ l = [false, false] ∨ l = [false, true] := by
  simp [Finset.mem_insert, Finset.mem_singleton]

/-- Prefix-closed binary vocabulary `{0, 1, 00, 01}` where token `0` has `extSet = univ`. -/
def boolFullTokenVocab : GreedyVocab Bool where
  vocab := {[false], [true], [false, false], [false, true]}
  singletons_mem := fun a ↦ by cases a <;> decide
  nil_notMem := by decide
  prefix_closed := by
    intro z hz p hp hne
    rw [mem_boolFullTokenVocab_iff] at hz ⊢
    rcases hp with ⟨t, ht⟩
    rcases p with _ | ⟨a, _ | ⟨b, _ | ⟨c, p'⟩⟩⟩
    · exact absurd rfl hne
    · cases a <;> simp
    · rcases hz with rfl | rfl | rfl | rfl <;> cases t <;> simp_all
    · rcases hz with rfl | rfl | rfl | rfl <;> simp_all

/-- The single-symbol token `[false]` in `boolFullTokenVocab`. -/
def boolTok0 : Token boolFullTokenVocab :=
  mkToken boolFullTokenVocab [false] (by simp [boolFullTokenVocab])

/-- The single-symbol token `[true]` in `boolFullTokenVocab`. -/
def boolTok1 : Token boolFullTokenVocab :=
  mkToken boolFullTokenVocab [true] (by simp [boolFullTokenVocab])

/-- The two-symbol token `[false, false]` in `boolFullTokenVocab`. -/
def boolTok00 : Token boolFullTokenVocab :=
  mkToken boolFullTokenVocab [false, false] (by simp [boolFullTokenVocab])

/-- The two-symbol token `[false, true]` in `boolFullTokenVocab`. -/
def boolTok01 : Token boolFullTokenVocab :=
  mkToken boolFullTokenVocab [false, true] (by simp [boolFullTokenVocab])

@[simp]
private lemma decodeToken_boolTok0 : decodeToken boolTok0 = [false] :=
  decodeToken_mkToken _ _ _

@[simp]
private lemma decodeToken_boolTok1 : decodeToken boolTok1 = [true] :=
  decodeToken_mkToken _ _ _

@[simp]
private lemma decodeToken_boolTok00 : decodeToken boolTok00 = [false, false] :=
  decodeToken_mkToken _ _ _

@[simp]
private lemma decodeToken_boolTok01 : decodeToken boolTok01 = [false, true] :=
  decodeToken_mkToken _ _ _

/-- Uniform binary `1`-context source predictor `q(y ∣ c) = 1/2`. -/
def unifBoolPredictor : ContextPredictor 1 Bool :=
  fun _ ↦ PMF.uniformFintype Bool

private lemma token_boolFullTokenVocab_cases (z : Token boolFullTokenVocab) :
    z = boolTok0 ∨ z = boolTok1 ∨ z = boolTok00 ∨ z = boolTok01 := by
  have hmem : decodeToken z ∈ boolFullTokenVocab.vocab := decodeToken_mem z
  simp only [boolFullTokenVocab, Finset.mem_insert, Finset.mem_singleton] at hmem
  rcases hmem with h | h | h | h
  · exact Or.inl (decodeToken_injective _ (h.trans decodeToken_boolTok0.symm))
  · exact Or.inr (Or.inl (decodeToken_injective _ (h.trans decodeToken_boolTok1.symm)))
  · exact Or.inr (Or.inr (Or.inl (decodeToken_injective _ (h.trans decodeToken_boolTok00.symm))))
  · exact Or.inr (Or.inr (Or.inr (decodeToken_injective _ (h.trans decodeToken_boolTok01.symm))))

lemma extSet_boolTok0_eq_univ : extSet boolFullTokenVocab boolTok0 = Finset.univ := by
  ext a
  rw [mem_extSet_iff]
  simp only [decodeToken_boolTok0, List.singleton_append, Finset.mem_univ, iff_true]
  cases a <;> simp [boolFullTokenVocab]

lemma worstCaseSpan_boolFullTokenVocab_one : worstCaseSpan boolFullTokenVocab 1 = 1 := by
  refine le_antisymm ?_ (by simpa using le_worstCaseSpan boolFullTokenVocab 1)
  have hval : IsValidTokenWindow boolFullTokenVocab 1 (fun _ : Fin 1 ↦ boolTok0) := by
    rw [isValidTokenWindow_iff]
    intro i hi
    omega
  have hle := worstCaseSpan_le_sourceSpan hval
  simpa [sourceSpan_def] using hle

/-- Non-vacuity witness verifying that `(boolFullTokenVocab, 1, 1/2, unifBoolPredictor)`
satisfies every hypothesis of `thm:predictor_transfer`, while `boolTok0` has `extSet = univ` and
appears as the terminal token of `[false, false, false]`. -/
theorem nonvacuous_predictorTransfer_witness :
    (1 : ℕ) ≤ 1 ∧
      worstCaseSpan boolFullTokenVocab 1 = 1 ∧
      (0 : ℝ) < (1 / 2 : ℝ) ∧
      (∀ (c : Fin 1 → Bool) (a : Bool),
        ENNReal.ofReal (1 / 2 : ℝ) ≤ unifBoolPredictor c a) ∧
      extSet boolFullTokenVocab boolTok0 = Finset.univ ∧
      greedyParse boolFullTokenVocab [false, false, false] = [boolTok00, boolTok0] := by
  refine ⟨le_rfl, worstCaseSpan_boolFullTokenVocab_one, by norm_num, ?_,
    extSet_boolTok0_eq_univ, ?_⟩
  · intro c a
    have hhalf : (2 : ℝ≥0∞)⁻¹ = ENNReal.ofReal (1 / 2 : ℝ) := by
      rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat]
    rw [unifBoolPredictor, PMF.uniformFintype_apply, Fintype.card_bool, Nat.cast_ofNat, hhalf]
  · have h00 : [false] ++ [false] ∈ boolFullTokenVocab.vocab := by simp [boolFullTokenVocab]
    have h000 : [false, false] ++ [false] ∉ boolFullTokenVocab.vocab := by
      simp [boolFullTokenVocab]
    rw [greedyParse_cons]; dsimp only
    rw [greedyMatchAux_cons_mem _ _ _ _ _ h00]; simp only [List.cons_append, List.nil_append]
    rw [greedyMatchAux_cons_notMem _ _ _ _ _ h000]
    rw [greedyParse_cons]; dsimp only
    rw [greedyMatchAux_nil, greedyParse_nil]
    rfl

private lemma empiricalLossReal_unifBoolPredictor (y : List Bool) :
    empiricalLossReal unifBoolPredictor y = ((y.length - 1 : ℕ) : ℝ) := by
  have hpos : ∀ (c : Fin 1 → Bool) (a : Bool), unifBoolPredictor c a ≠ 0 := fun _ _ ↦ by
    rw [unifBoolPredictor, PMF.uniformFintype_apply]
    simp
  rw [empiricalLossReal_eq_sum_of_ne_top fun _ ↦ hpos _ _]
  have hterm : ∀ i : Fin (y.length - 1),
      -Real.logb 2 (unifBoolPredictor (fun j : Fin 1 ↦ y[i.1 + j.1]'(by omega))
        (y[i.1 + 1]'(by omega))).toReal = 1 := fun _ ↦ by
    rw [unifBoolPredictor, PMF.uniformFintype_apply, Fintype.card_bool, Nat.cast_ofNat,
      ENNReal.toReal_inv, ENNReal.toReal_ofNat, Real.logb_inv,
      Real.logb_self_eq_one (by norm_num), neg_neg]
  simp_rw [hterm]
  simp

private lemma isGreedyAdjacent_of_ne_boolTok0 {u v : Token boolFullTokenVocab} (hu : u ≠ boolTok0) :
    IsGreedyAdjacent boolFullTokenVocab u v := by
  have hcases := token_boolFullTokenVocab_cases u
  have hne1 : u = boolTok1 ∨ u = boolTok00 ∨ u = boolTok01 :=
    hcases.resolve_left hu
  rw [isGreedyAdjacent_def]
  rcases hne1 with rfl | rfl | rfl <;>
    simp only [decodeToken_boolTok1, decodeToken_boolTok00, decodeToken_boolTok01] <;>
    cases (decodeToken v).head (decodeToken_ne_nil v) <;>
    simp [boolFullTokenVocab]

private lemma greedyParse_of_ne_boolTok0_init (zs : List (Token boolFullTokenVocab))
    (hinit : ∀ i (hi : i + 1 < zs.length), zs[i] ≠ boolTok0) :
    greedyParse boolFullTokenVocab (decodeTokens zs) = zs :=
  (greedyParse_decodeTokens_iff_list boolFullTokenVocab zs).mpr fun i hi ↦
    isGreedyAdjacent_of_ne_boolTok0 (hinit i hi)

private lemma eq_of_nat_mul_sub_bdd {α β r C : ℝ}
    (h : ∀ n : ℕ, 1 ≤ n → |(n : ℝ) * α - ((n : ℝ) * β + r)| ≤ C) : α = β := by
  by_contra hne
  have hpos : 0 < |α - β| := abs_pos.mpr (sub_ne_zero.mpr hne)
  obtain ⟨n, hn⟩ := exists_nat_gt ((C + |r|) / |α - β|)
  set m := max n 1
  have hm1 : 1 ≤ m := le_max_right n 1
  have hmgt : (C + |r|) / |α - β| < (m : ℝ) :=
    lt_of_lt_of_le hn (by exact_mod_cast le_max_left n 1)
  have hmul : C + |r| < (m : ℝ) * |α - β| := (div_lt_iff₀ hpos).mp hmgt
  have hbd := h m hm1
  have htri : |(m : ℝ) * α - (m : ℝ) * β| ≤ C + |r| := by
    have heq : (m : ℝ) * α - (m : ℝ) * β =
        ((m : ℝ) * α - ((m : ℝ) * β + r)) + r := by ring
    rw [heq]
    exact (abs_add_le _ _).trans (add_le_add hbd le_rfl)
  rw [← mul_sub, abs_mul, abs_of_nonneg (Nat.cast_nonneg m)] at htri
  linarith

private lemma real_eq_rpow_of_neg_logb_eq {x k : ℝ} (hx : 0 < x) (h : -Real.logb 2 x = k) :
    x = (2 : ℝ) ^ (-k) := by
  have h' : Real.logb 2 x = -k := by linarith
  rw [← Real.rpow_logb (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1) hx, h']

private lemma empiricalLossENNReal_cons_cons {α : Type*} (q : ContextPredictor 1 α)
    (a b : α) (t : List α) :
    empiricalLossENNReal q (a :: b :: t) =
      negLog2ENNReal (q (fun _ ↦ a) b) + empiricalLossENNReal q (b :: t) := by
  rw [empiricalLossENNReal_def, empiricalLossENNReal_def]
  have hlen1 : (a :: b :: t).length - 1 = t.length + 1 := by simp
  have hlen2 : (b :: t).length - 1 = t.length := by simp
  let e1 : Fin ((a :: b :: t).length - 1) ≃ Fin (t.length + 1) := finCongr hlen1
  let e2 : Fin ((b :: t).length - 1) ≃ Fin t.length := finCongr hlen2
  have hsum1 :
      (∑ i : Fin ((a :: b :: t).length - 1),
        negLog2ENNReal (q (fun j : Fin 1 ↦ (a :: b :: t)[i.1 + j.1]'(by omega))
          ((a :: b :: t)[i.1 + 1]'(by omega)))) =
      ∑ i : Fin (t.length + 1),
        negLog2ENNReal (q (fun j : Fin 1 ↦ (a :: b :: t)[i.1 + j.1]'(by dsimp; omega))
          ((a :: b :: t)[i.1 + 1]'(by dsimp; omega))) :=
    Fintype.sum_equiv e1 _ _ fun _ ↦ rfl
  have hsum2 :
      (∑ i : Fin ((b :: t).length - 1),
        negLog2ENNReal (q (fun j : Fin 1 ↦ (b :: t)[i.1 + j.1]'(by omega))
          ((b :: t)[i.1 + 1]'(by omega)))) =
      ∑ i : Fin t.length,
        negLog2ENNReal (q (fun j : Fin 1 ↦ (b :: t)[i.1 + j.1]'(by dsimp; omega))
          ((b :: t)[i.1 + 1]'(by dsimp; omega))) :=
    Fintype.sum_equiv e2 _ _ fun _ ↦ rfl
  rw [hsum1, hsum2, Fin.sum_univ_succ]
  congr 1
  · simp only [Fin.val_zero, zero_add]
    have hctx : (fun j : Fin 1 ↦ (a :: b :: t)[j.1]'(by dsimp; omega)) = fun _ ↦ a := by
      ext j; simp [Fin.eq_zero j]
    rw [hctx]
    rfl
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Fin.val_succ, List.getElem_cons_succ]
    have hctx : (fun j : Fin 1 ↦ (a :: b :: t)[i.1 + 1 + j.1]'(by dsimp; omega)) =
        fun j : Fin 1 ↦ (b :: t)[i.1 + j.1]'(by dsimp; omega) := by
      ext j; simp [Fin.eq_zero j]
    rw [hctx]

private lemma empiricalLoss_replicate (qtilde : ContextPredictor 1 (Token boolFullTokenVocab))
    {C : ℝ}
    (hC : ∀ y : List Bool, y ≠ [] →
      empiricalLossENNReal qtilde (greedyParse boolFullTokenVocab y) ≠ ∞ ∧
        |empiricalLossReal qtilde (greedyParse boolFullTokenVocab y) -
            empiricalLossReal unifBoolPredictor y| ≤ C)
    (u : Token boolFullTokenVocab) (hu : u ≠ boolTok0) :
    (qtilde (fun _ ↦ u) u).toReal = (2 : ℝ) ^ (-((decodeToken u).length : ℝ)) := by
  have hrep : ∀ n : ℕ, empiricalLossENNReal qtilde (List.replicate (n + 1) u) =
      (n : ℝ≥0∞) * negLog2ENNReal (qtilde (fun _ ↦ u) u) := fun n ↦ by
    induction n with
    | zero => simp [empiricalLossENNReal_of_le]
    | succ n ih =>
      change empiricalLossENNReal qtilde (u :: u :: List.replicate n u) = _
      rw [empiricalLossENNReal_cons_cons, show u :: List.replicate n u = List.replicate (n + 1) u
        from rfl, ih]
      push_cast; ring
  have hparse : ∀ n : ℕ, greedyParse boolFullTokenVocab
      (decodeTokens (List.replicate (n + 1) u)) = List.replicate (n + 1) u := fun n ↦
    greedyParse_of_ne_boolTok0_init _ fun i hi ↦ by simp [hu]
  have hlen_dec : ∀ n : ℕ, (decodeTokens (List.replicate (n + 1) u)).length =
      (n + 1) * (decodeToken u).length := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
      change (decodeTokens (u :: List.replicate (n + 1) u)).length = _
      rw [decodeTokens_cons, List.length_append, ih]
      ring
  have hne1 : decodeTokens (List.replicate 2 u) ≠ [] := by
    intro hnil
    have h0 := congrArg List.length hnil
    rw [hlen_dec 1] at h0
    have h1 := one_le_length_decodeToken u
    have hpos : 0 < 2 * (decodeToken u).length := Nat.mul_pos (by omega) h1
    simp only [List.length_nil] at h0
    omega
  have hq_nz : qtilde (fun _ ↦ u) u ≠ 0 := by
    have hfin := (hC _ hne1).1
    rw [hparse 1, hrep 1, Nat.cast_one, one_mul] at hfin
    exact (negLog2ENNReal_ne_top_iff (PMF.apply_ne_top _ _)).1 hfin
  have hq_pos : 0 < (qtilde (fun _ ↦ u) u).toReal :=
    ENNReal.toReal_pos hq_nz (PMF.apply_ne_top _ _)
  have hbdd : ∀ n : ℕ, 1 ≤ n →
      |(n : ℝ) * (-Real.logb 2 (qtilde (fun _ ↦ u) u).toReal) -
          ((n : ℝ) * ((decodeToken u).length : ℝ) + ((decodeToken u).length - 1 : ℝ))| ≤ C := by
    intro n hn
    have hne : decodeTokens (List.replicate (n + 1) u) ≠ [] := by
      intro hnil
      have h0 := congrArg List.length hnil
      rw [hlen_dec n] at h0
      have h1 := one_le_length_decodeToken u
      have hpos : 0 < (n + 1) * (decodeToken u).length := Nat.mul_pos (Nat.succ_pos _) h1
      simp only [List.length_nil] at h0
      omega
    have hbd := (hC _ hne).2
    rw [hparse n, empiricalLossReal_def, hrep n, ENNReal.toReal_mul, ENNReal.toReal_natCast,
      toReal_negLog2ENNReal hq_nz (PMF.coe_le_one _ _),
      empiricalLossReal_unifBoolPredictor, hlen_dec n] at hbd
    have hcast : (((n + 1) * (decodeToken u).length - 1 : ℕ) : ℝ) =
        (n : ℝ) * ((decodeToken u).length : ℝ) + ((decodeToken u).length - 1 : ℝ) := by
      have h1 := one_le_length_decodeToken u
      have h2 : 1 ≤ (n + 1) * (decodeToken u).length := by nlinarith
      rw [Nat.cast_sub h2, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      ring
    rwa [hcast] at hbd
  exact real_eq_rpow_of_neg_logb_eq hq_pos (eq_of_nat_mul_sub_bdd hbdd)

private def altTokList {α : Type*} (u v : α) : ℕ → List α
  | 0 => []
  | m + 1 => u :: v :: altTokList u v m

private lemma altTokList_length {α : Type*} (u v : α) (m : ℕ) :
    (altTokList u v m).length = 2 * m := by
  induction m with
  | zero => simp [altTokList]
  | succ m ih => simp [altTokList, ih]; omega

private lemma altTokList_mem {α : Type*} (u v : α) (m : ℕ) {x : α}
    (hx : x ∈ altTokList u v m) : x = u ∨ x = v := by
  induction m with
  | zero => simp [altTokList] at hx
  | succ m ih =>
    simp only [altTokList, List.mem_cons] at hx
    rcases hx with rfl | rfl | hx
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact ih hx

private lemma length_decodeTokens_altTokList {𝒴 : Type*} {𝒵 : GreedyVocab 𝒴}
    (u v : Token 𝒵) (m : ℕ) :
    (decodeTokens (altTokList u v m)).length =
      m * ((decodeToken u).length + (decodeToken v).length) := by
  induction m with
  | zero => simp [altTokList]
  | succ m ih =>
    simp only [altTokList, decodeTokens_cons, List.length_append, ih]
    ring

private lemma empiricalLoss_altTokList (qtilde : ContextPredictor 1 (Token boolFullTokenVocab))
    {C : ℝ}
    (hC : ∀ y : List Bool, y ≠ [] →
      empiricalLossENNReal qtilde (greedyParse boolFullTokenVocab y) ≠ ∞ ∧
        |empiricalLossReal qtilde (greedyParse boolFullTokenVocab y) -
            empiricalLossReal unifBoolPredictor y| ≤ C)
    {u v : Token boolFullTokenVocab} (hu : u ≠ boolTok0) (hv : v ≠ boolTok0) :
    (qtilde (fun _ ↦ u) v).toReal * (qtilde (fun _ ↦ v) u).toReal =
      (2 : ℝ) ^ (-(((decodeToken u).length + (decodeToken v).length : ℕ) : ℝ)) := by
  have henn : ∀ n : ℕ, empiricalLossENNReal qtilde (altTokList u v (n + 1)) =
      ((n : ℝ≥0∞) + 1) * negLog2ENNReal (qtilde (fun _ ↦ u) v) +
        (n : ℝ≥0∞) * negLog2ENNReal (qtilde (fun _ ↦ v) u) := fun n ↦ by
    induction n with
    | zero =>
      simp only [altTokList, Nat.cast_zero, zero_add, one_mul, zero_mul, add_zero]
      rw [empiricalLossENNReal_cons_cons, empiricalLossENNReal_of_le qtilde (by simp), add_zero]
    | succ n ih =>
      have heq : altTokList u v (n + 2) = u :: v :: altTokList u v (n + 1) := rfl
      have heq2 : v :: altTokList u v (n + 1) = v :: u :: (v :: altTokList u v n) := rfl
      rw [heq, empiricalLossENNReal_cons_cons, heq2, empiricalLossENNReal_cons_cons]
      have ih' : empiricalLossENNReal qtilde (u :: v :: altTokList u v n) =
          ((n : ℝ≥0∞) + 1) * negLog2ENNReal (qtilde (fun _ ↦ u) v) +
            (n : ℝ≥0∞) * negLog2ENNReal (qtilde (fun _ ↦ v) u) := ih
      rw [ih']
      push_cast; ring
  have hparse : ∀ n : ℕ, greedyParse boolFullTokenVocab (decodeTokens (altTokList u v (n + 1))) =
      altTokList u v (n + 1) := fun n ↦
    greedyParse_of_ne_boolTok0_init _ fun i hi ↦ by
      rcases altTokList_mem u v (n + 1) (List.getElem_mem (Nat.lt_of_succ_lt hi)) with h | h
      · simpa [h] using hu
      · simpa [h] using hv
  have hne1 : decodeTokens (altTokList u v 2) ≠ [] := by
    intro hnil
    have h0 := congrArg List.length hnil
    rw [length_decodeTokens_altTokList] at h0
    have h1 := one_le_length_decodeToken u
    have hpos : 0 < 2 * ((decodeToken u).length + (decodeToken v).length) :=
      Nat.mul_pos (by omega) (by omega)
    simp only [List.length_nil] at h0
    omega
  have hfin1 := (hC _ hne1).1
  rw [hparse 1, henn 1] at hfin1
  have htop_uv : negLog2ENNReal (qtilde (fun _ ↦ u) v) ≠ ∞ := by
    have h1 := (ENNReal.add_ne_top.mp hfin1).1
    intro hinf
    apply h1
    rw [hinf]
    simp [ENNReal.mul_top]
  have htop_vu : negLog2ENNReal (qtilde (fun _ ↦ v) u) ≠ ∞ := by
    have h2 := (ENNReal.add_ne_top.mp hfin1).2
    simpa using h2
  have hnz_uv : qtilde (fun _ ↦ u) v ≠ 0 :=
    (negLog2ENNReal_ne_top_iff (PMF.apply_ne_top _ _)).1 htop_uv
  have hnz_vu : qtilde (fun _ ↦ v) u ≠ 0 :=
    (negLog2ENNReal_ne_top_iff (PMF.apply_ne_top _ _)).1 htop_vu
  have hpos_uv : 0 < (qtilde (fun _ ↦ u) v).toReal :=
    ENNReal.toReal_pos hnz_uv (PMF.apply_ne_top _ _)
  have hpos_vu : 0 < (qtilde (fun _ ↦ v) u).toReal :=
    ENNReal.toReal_pos hnz_vu (PMF.apply_ne_top _ _)
  have hbdd : ∀ n : ℕ, 1 ≤ n →
      |(n : ℝ) * (-Real.logb 2 ((qtilde (fun _ ↦ u) v).toReal *
          (qtilde (fun _ ↦ v) u).toReal)) -
        ((n : ℝ) * (((decodeToken u).length + (decodeToken v).length : ℕ) : ℝ) +
          ((((decodeToken u).length + (decodeToken v).length : ℕ) : ℝ) - 1 -
            (-Real.logb 2 (qtilde (fun _ ↦ u) v).toReal)))| ≤ C := by
    intro n hn
    have hne : decodeTokens (altTokList u v (n + 1)) ≠ [] := by
      intro hnil
      have h0 := congrArg List.length hnil
      rw [length_decodeTokens_altTokList] at h0
      have h1 := one_le_length_decodeToken u
      have hpos : 0 < (n + 1) * ((decodeToken u).length + (decodeToken v).length) :=
        Nat.mul_pos (Nat.succ_pos _) (by omega)
      simp only [List.length_nil] at h0
      omega
    have hbd := (hC _ hne).2
    rw [hparse n, empiricalLossReal_def, henn n,
      ENNReal.toReal_add (ENNReal.mul_ne_top (by simp) htop_uv)
        (ENNReal.mul_ne_top (by simp) htop_vu),
      ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_add (by simp) (by simp),
      ENNReal.toReal_natCast, ENNReal.toReal_one,
      toReal_negLog2ENNReal hnz_uv (PMF.coe_le_one _ _),
      toReal_negLog2ENNReal hnz_vu (PMF.coe_le_one _ _),
      empiricalLossReal_unifBoolPredictor, length_decodeTokens_altTokList] at hbd
    have hsum_len : 1 ≤ (n + 1) * ((decodeToken u).length + (decodeToken v).length) := by
      have h1 := one_le_length_decodeToken u
      nlinarith
    have hcast : (((n + 1) * ((decodeToken u).length + (decodeToken v).length) - 1 : ℕ) : ℝ) =
        (n : ℝ) * (((decodeToken u).length + (decodeToken v).length : ℕ) : ℝ) +
          ((((decodeToken u).length + (decodeToken v).length : ℕ) : ℝ) - 1) := by
      rw [Nat.cast_sub hsum_len, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      ring
    rw [hcast] at hbd
    have hlog_mul : -Real.logb 2 ((qtilde (fun _ ↦ u) v).toReal * (qtilde (fun _ ↦ v) u).toReal) =
        (-Real.logb 2 (qtilde (fun _ ↦ u) v).toReal) +
          (-Real.logb 2 (qtilde (fun _ ↦ v) u).toReal) := by
      rw [Real.logb_mul hpos_uv.ne' hpos_vu.ne']; ring
    rw [hlog_mul]
    have hring : (n : ℝ) * (-Real.logb 2 (qtilde (fun _ ↦ u) v).toReal +
          -Real.logb 2 (qtilde (fun _ ↦ v) u).toReal) -
        ((n : ℝ) * ↑((decodeToken u).length + (decodeToken v).length) +
          (↑((decodeToken u).length + (decodeToken v).length) - 1 -
            -Real.logb 2 (qtilde (fun _ ↦ u) v).toReal)) =
        (((n : ℝ) + 1) * -Real.logb 2 (qtilde (fun _ ↦ u) v).toReal +
          (n : ℝ) * -Real.logb 2 (qtilde (fun _ ↦ v) u).toReal) -
        ((n : ℝ) * ↑((decodeToken u).length + (decodeToken v).length) +
          (↑((decodeToken u).length + (decodeToken v).length) - 1)) := by ring
    rwa [hring]
  exact real_eq_rpow_of_neg_logb_eq (mul_pos hpos_uv hpos_vu) (eq_of_nat_mul_sub_bdd hbdd)

private lemma sum_toReal_pmf_boolFullTokenVocab (p : PMF (Token boolFullTokenVocab)) :
    (p boolTok0).toReal + (p boolTok1).toReal + (p boolTok00).toReal +
      (p boolTok01).toReal = 1 := by
  have hts : ∑ z : Token boolFullTokenVocab, p z = 1 :=
    (tsum_fintype p).symm.trans (PMF.tsum_coe p)
  have hsum : ∑ z : Token boolFullTokenVocab, (p z).toReal = 1 := by
    rw [← ENNReal.toReal_sum fun _ _ ↦ PMF.apply_ne_top p _, hts, ENNReal.toReal_one]
  have huniv : (Finset.univ : Finset (Token boolFullTokenVocab)) =
      {boolTok0, boolTok1, boolTok00, boolTok01} := by
    ext z
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    exact token_boolFullTokenVocab_cases z
  rw [huniv] at hsum
  have h01 : boolTok0 ∉ ({boolTok1, boolTok00, boolTok01} : Finset _) := by
    intro h
    simp only [Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with h | h | h <;> exact absurd (congrArg decodeToken h) (by simp)
  have h100 : boolTok1 ∉ ({boolTok00, boolTok01} : Finset _) := by
    intro h
    simp only [Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with h | h <;> exact absurd (congrArg decodeToken h) (by simp)
  have h0001 : boolTok00 ∉ ({boolTok01} : Finset _) := by
    intro h
    rw [Finset.mem_singleton] at h
    exact absurd (congrArg decodeToken h) (by simp)
  rw [Finset.sum_insert h01, Finset.sum_insert h100, Finset.sum_insert h0001,
    Finset.sum_singleton] at hsum
  linarith

/-- **Disproof of the literal `thm:predictor_transfer` (`main.tex:940-969`).**
Without excluding terminal tokens satisfying `extSet 𝒵 z_m = Finset.univ`, there exists no
`1`-token predictor `qtilde` on `boolFullTokenVocab` whose full-sequence empirical log-loss
matches the uniform source predictor `unifBoolPredictor` within an `O(1)` additive constant across
all nonempty `y : List Bool`. -/
theorem literal_predictor_transfer_false :
    ¬ ∃ (qtilde : ContextPredictor 1 (Token boolFullTokenVocab)) (C : ℝ),
      ∀ y : List Bool, y ≠ [] →
        empiricalLossENNReal qtilde (greedyParse boolFullTokenVocab y) ≠ ∞ ∧
          |empiricalLossReal qtilde (greedyParse boolFullTokenVocab y) -
              empiricalLossReal unifBoolPredictor y| ≤ C := by
  rintro ⟨qtilde, C, hC⟩
  have h00_ne : boolTok00 ≠ boolTok0 := fun h ↦ absurd (congrArg decodeToken h) (by simp)
  have h01_ne : boolTok01 ≠ boolTok0 := fun h ↦ absurd (congrArg decodeToken h) (by simp)
  have h1_ne : boolTok1 ≠ boolTok0 := fun h ↦ absurd (congrArg decodeToken h) (by simp)
  have ha0 := empiricalLoss_replicate qtilde hC boolTok00 h00_ne
  have hb0 := empiricalLoss_replicate qtilde hC boolTok01 h01_ne
  have hc0 := empiricalLoss_replicate qtilde hC boolTok1 h1_ne
  have h00_eq : (qtilde (fun _ ↦ boolTok00) boolTok00).toReal = 1 / 4 := by
    rw [ha0, decodeToken_boolTok00]; norm_num
  have h01_eq : (qtilde (fun _ ↦ boolTok01) boolTok01).toReal = 1 / 4 := by
    rw [hb0, decodeToken_boolTok01]; norm_num
  have h1_eq : (qtilde (fun _ ↦ boolTok1) boolTok1).toReal = 1 / 2 := by
    rw [hc0, decodeToken_boolTok1]; norm_num
  have h4 := empiricalLoss_altTokList qtilde hC h00_ne h01_ne
  have h5 := empiricalLoss_altTokList qtilde hC h00_ne h1_ne
  have h6 := empiricalLoss_altTokList qtilde hC h01_ne h1_ne
  have h4' : (qtilde (fun _ ↦ boolTok00) boolTok01).toReal *
      (qtilde (fun _ ↦ boolTok01) boolTok00).toReal = 1 / 16 := by
    rw [h4, decodeToken_boolTok00, decodeToken_boolTok01]; norm_num
  have h5' : (qtilde (fun _ ↦ boolTok00) boolTok1).toReal *
      (qtilde (fun _ ↦ boolTok1) boolTok00).toReal = 1 / 8 := by
    rw [h5, decodeToken_boolTok00, decodeToken_boolTok1]; norm_num
  have h6' : (qtilde (fun _ ↦ boolTok01) boolTok1).toReal *
      (qtilde (fun _ ↦ boolTok1) boolTok01).toReal = 1 / 8 := by
    rw [h6, decodeToken_boolTok01, decodeToken_boolTok1]; norm_num
  set x : ℝ := (qtilde (fun _ ↦ boolTok01) boolTok00).toReal
  set y : ℝ := (qtilde (fun _ ↦ boolTok1) boolTok00).toReal
  set z : ℝ := (qtilde (fun _ ↦ boolTok1) boolTok01).toReal
  have hx : 0 < x := lt_of_le_of_ne ENNReal.toReal_nonneg fun h ↦ by
    rw [← h, mul_zero] at h4'; norm_num at h4'
  have hy : 0 < y := lt_of_le_of_ne ENNReal.toReal_nonneg fun h ↦ by
    rw [← h, mul_zero] at h5'; norm_num at h5'
  have hz : 0 < z := lt_of_le_of_ne ENNReal.toReal_nonneg fun h ↦ by
    rw [← h, mul_zero] at h6'; norm_num at h6'
  have ha1 : (qtilde (fun _ ↦ boolTok00) boolTok01).toReal = 1 / (16 * x) := by
    field_simp [hx.ne']; linarith [h4']
  have ha2 : (qtilde (fun _ ↦ boolTok00) boolTok1).toReal = 1 / (8 * y) := by
    field_simp [hy.ne']; linarith [h5']
  have hb2 : (qtilde (fun _ ↦ boolTok01) boolTok1).toReal = 1 / (8 * z) := by
    field_simp [hz.ne']; linarith [h6']
  have hr0 := sum_toReal_pmf_boolFullTokenVocab (qtilde (fun _ ↦ boolTok00))
  have hr1 := sum_toReal_pmf_boolFullTokenVocab (qtilde (fun _ ↦ boolTok01))
  have hr2 := sum_toReal_pmf_boolFullTokenVocab (qtilde (fun _ ↦ boolTok1))
  rw [h00_eq, ha1, ha2] at hr0
  rw [h01_eq, hb2] at hr1
  rw [h1_eq] at hr2
  have am1 : 1 / 2 ≤ 1 / (16 * x) + x := by
    have hsq : 0 ≤ (4 * x - 1) ^ 2 / (16 * x) := div_nonneg (sq_nonneg _) (by positivity)
    have hid : 1 / (16 * x) + x - 1 / 2 = (4 * x - 1) ^ 2 / (16 * x) := by
      field_simp [hx.ne']; ring
    linarith
  have am2 : 1 ≤ 1 / (8 * y) + 2 * y := by
    have hsq : 0 ≤ (4 * y - 1) ^ 2 / (8 * y) := div_nonneg (sq_nonneg _) (by positivity)
    have hid : 1 / (8 * y) + 2 * y - 1 = (4 * y - 1) ^ 2 / (8 * y) := by
      field_simp [hy.ne']; ring
    linarith
  have am3 : 1 ≤ 1 / (8 * z) + 2 * z := by
    have hsq : 0 ≤ (4 * z - 1) ^ 2 / (8 * z) := div_nonneg (sq_nonneg _) (by positivity)
    have hid : 1 / (8 * z) + 2 * z - 1 = (4 * z - 1) ^ 2 / (8 * z) := by
      field_simp [hz.ne']; ring
    linarith
  set q0 : ℝ := (qtilde (fun _ ↦ boolTok00) boolTok0).toReal
  set q1 : ℝ := (qtilde (fun _ ↦ boolTok01) boolTok0).toReal
  set q2 : ℝ := (qtilde (fun _ ↦ boolTok1) boolTok0).toReal
  have hq0_nn : 0 ≤ q0 := ENNReal.toReal_nonneg
  have hq1_nn : 0 ≤ q1 := ENNReal.toReal_nonneg
  have hq2_nn : 0 ≤ q2 := ENNReal.toReal_nonneg
  have hq0_zero : q0 = 0 := by linarith
  have hqtilde_zero : qtilde (fun _ ↦ boolTok00) boolTok0 = 0 := by
    have h := (ENNReal.toReal_eq_zero_iff (qtilde (fun _ ↦ boolTok00) boolTok0)).mp hq0_zero
    exact h.resolve_right (PMF.apply_ne_top _ _)
  have hbad := (hC [false, false, false] (by decide)).1
  rw [nonvacuous_predictorTransfer_witness.2.2.2.2.2] at hbad
  have hloss_bad : empiricalLossENNReal qtilde [boolTok00, boolTok0] = ∞ := by
    rw [empiricalLossENNReal_def]
    dsimp only [List.length_cons, List.length_nil, Nat.reduceSub]
    rw [Fin.sum_univ_one]
    have hctx : (fun j : Fin 1 ↦ ([boolTok00, boolTok0] : List _)[(0 : Fin 1).1 + j.1]'(by simp)) =
        fun _ ↦ boolTok00 := by
      ext j; simp [Fin.eq_zero j]
    change negLog2ENNReal (qtilde _ _) = ∞
    rw [hctx]
    simp [hqtilde_zero]
  exact hbad hloss_bad

end CounterexampleDisproof

/-! ### 2. Stationary Asymptotic Transfer and Proof of `cor:tok_no_loss` -/

section AsymptoticTransferAndNoLoss

/-- Two past token windows `Z_{-w₁}^{-1}` and `Z_{-w₂}^{-1}` whose decoded source strings both
have length `≥ w_s` induce identical trailing `w_s`-symbol source suffixes. -/
theorem sufWindow_pastWindow_eq {𝒴 : Type*} {𝒵 : GreedyVocab 𝒴} (z : ℤ → Token 𝒵)
    {w₁ w₂ w_s : ℕ}
    (h₁ : w_s ≤ (decodeTokens (List.ofFn (pastWindow (fun j z' ↦ z' j) 0 w₁ z))).length)
    (h₂ : w_s ≤ (decodeTokens (List.ofFn (pastWindow (fun j z' ↦ z' j) 0 w₂ z))).length) :
    sufWindow w_s (decodeTokens (List.ofFn (pastWindow (fun j z' ↦ z' j) 0 w₁ z))) h₁ =
      sufWindow w_s (decodeTokens (List.ofFn (pastWindow (fun j z' ↦ z' j) 0 w₂ z))) h₂ := by
  let Z : ℤ → (ℤ → Token 𝒵) → Token 𝒵 := fun j z' ↦ z' j
  have h_le : ∀ (a b : ℕ) (ha : w_s ≤ (decodeTokens (List.ofFn (pastWindow Z 0 a z))).length)
      (hb : w_s ≤ (decodeTokens (List.ofFn (pastWindow Z 0 b z))).length), a ≤ b →
      sufWindow w_s (decodeTokens (List.ofFn (pastWindow Z 0 a z))) ha =
        sufWindow w_s (decodeTokens (List.ofFn (pastWindow Z 0 b z))) hb := by
    intro a b ha hb hab
    let pref : List (Token 𝒵) := List.ofFn fun i : Fin (b - a) ↦ z (0 - (b : ℤ) + i.1)
    have hsplit : List.ofFn (pastWindow Z 0 b z) = pref ++ List.ofFn (pastWindow Z 0 a z) := by
      refine List.ext_getElem (by simp only [pref, List.length_ofFn, List.length_append]; omega)
        fun i hi1 hi2 ↦ ?_
      by_cases hi : i < b - a
      · rw [List.getElem_append_left (by simp only [pref, List.length_ofFn]; exact hi)]
        simp [pref, pastWindow_apply, Z]
      · have hlen_p : pref.length = b - a := List.length_ofFn
        rw [List.getElem_append_right (by omega), List.getElem_ofFn, List.getElem_ofFn]
        simp only [pastWindow_apply, Z, hlen_p]
        congr 1; omega
    have hcongr : sufWindow w_s (decodeTokens (List.ofFn (pastWindow Z 0 b z))) hb =
        sufWindow w_s (decodeTokens pref ++ decodeTokens (List.ofFn (pastWindow Z 0 a z)))
          (by simp; omega) :=
      sufWindow_congr (by rw [hsplit, decodeTokens_append]) _ _
    exact (hcongr.trans (sufWindow_append_left (decodeTokens pref) _ ha)).symm
  rcases le_total w₁ w₂ with h12 | h21
  · exact h_le w₁ w₂ h₁ h₂ h12
  · exact (h_le w₂ w₁ h₂ h₁ h21).symm

/-- On any trajectory `z` whose windows `Z_{-w₁}^{-1}` and `Z_{-w₂}^{-1}` both span at least
`w_s` source symbols, `transferPredictorBySpan` yields the same distribution over `Z_0`. -/
theorem transferPredictorBySpan_pastWindow_eq {𝒴 : Type*} [Fintype 𝒴] [Nonempty 𝒴]
    (𝒵 : GreedyVocab 𝒴) {w₁ w₂ w_s : ℕ} (hw₁ : 1 ≤ w₁) (hw₂ : 1 ≤ w₂)
    (q : ContextPredictor w_s 𝒴) (z : ℤ → Token 𝒵)
    (h₁ : w_s ≤ sourceSpan (List.ofFn (pastWindow (fun j z' ↦ z' j) 0 w₁ z)))
    (h₂ : w_s ≤ sourceSpan (List.ofFn (pastWindow (fun j z' ↦ z' j) 0 w₂ z))) :
    transferPredictorBySpan 𝒵 hw₁ w_s q (pastWindow (fun j z' ↦ z' j) 0 w₁ z) =
      transferPredictorBySpan 𝒵 hw₂ w_s q (pastWindow (fun j z' ↦ z' j) 0 w₂ z) := by
  refine transferPredictorBySpan_depends_only_on_last_and_suf 𝒵 hw₁ hw₂ q _ _ h₁ h₂ ?_ ?_
  · simp only [pastWindow_apply]
    congr 1; omega
  · exact sufWindow_pastWindow_eq z ((sourceSpan_def _).symm ▸ h₁)
      ((sourceSpan_def _).symm ▸ h₂)

private lemma integrable_of_finset_restrict {α : Type*} [Finite α] [Nonempty α]
    [MeasurableSpace α] [MeasurableSingletonClass α] (ν : Measure (ℤ → α))
    [IsProbabilityMeasure ν] (I : Finset ℤ) (F : (↥I → α) → ℝ) :
    Integrable (fun z : ℤ → α ↦ F (I.restrict z)) ν := by
  classical
  have _ : Fintype α := Fintype.ofFinite α
  let B : ℝ := Finset.univ.sup' Finset.univ_nonempty fun x : (↥I → α) ↦ |F x|
  have hF : Measurable F := fun s _ ↦ (Set.toFinite (F ⁻¹' s)).measurableSet
  refine Integrable.of_bound
    ((hF.comp (Finset.measurable_restrict I)).aestronglyMeasurable) B ?_
  exact ae_of_all ν fun z ↦ by
    simpa only [Real.norm_eq_abs] using
      Finset.le_sup' (f := fun x : (↥I → α) ↦ |F x|) (Finset.mem_univ (I.restrict z))

private lemma tendsto_finset_sum_real {ι α : Type*} (s : Finset ι) {f : ι → α → ℝ}
    {l : Filter α} {a : ι → ℝ} (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (a i))) :
    Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (𝓝 (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma sourceContextAtToken_split {𝒴 : Type*} {𝒵 : GreedyVocab 𝒴}
    (z : ℤ → Token 𝒵) (w_s : ℕ) (r : Fin (decodeToken (z 0)).length) :
    let tokSuf : Fin w_s → 𝒴 :=
      sufWindow w_s (decodeTokens (List.ofFn (pastWindow (fun j z' ↦ z' j) 0 w_s z)))
        (by simpa [← sourceSpan_def] using
          length_le_sourceSpan (List.ofFn (pastWindow (fun j z' ↦ z' j) 0 w_s z)));
    (fun j : Fin w_s ↦ sourceContextAtToken z w_s r j.castSucc) =
        sufWindow w_s (List.ofFn tokSuf ++ (decodeToken (z 0)).take r.1) (by simp) ∧
      sourceContextAtToken z w_s r (Fin.last w_s) = (decodeToken (z 0))[r.1] := by
  intro tokSuf
  let P := decodeTokens (List.ofFn (pastWindow (fun j z' ↦ z' j) 0 w_s z))
  have hP_len : w_s ≤ P.length := by
    simpa [P, ← sourceSpan_def] using
      length_le_sourceSpan (List.ofFn (pastWindow (fun j z' ↦ z' j) 0 w_s z))
  let L₀ := P ++ (decodeToken (z 0)).take r.1
  have hL0_len : w_s ≤ L₀.length := by dsimp [L₀]; rw [List.length_append]; omega
  let L := P ++ (decodeToken (z 0)).take (r.1 + 1)
  have htake : (decodeToken (z 0)).take (r.1 + 1) =
      (decodeToken (z 0)).take r.1 ++ [(decodeToken (z 0))[r.1]] :=
    List.take_succ_eq_append_getElem r.isLt
  have hL_eq : L = L₀ ++ [(decodeToken (z 0))[r.1]] := by
    dsimp [L, L₀]; rw [htake, List.append_assoc]
  have hL_len : L.length = L₀.length + 1 := by rw [hL_eq, List.length_append, List.length_singleton]
  constructor
  · have h1 : (fun j : Fin w_s ↦ sourceContextAtToken z w_s r j.castSucc) =
        sufWindow w_s L₀ hL0_len := by
      ext j
      rw [sourceContextAtToken_apply, sufWindow_apply]
      change L[L.length - (w_s + 1) + j.1]'(by omega) = L₀[L₀.length - w_s + j.1]'(by omega)
      have hidx : L.length - (w_s + 1) + j.1 = L₀.length - w_s + j.1 := by omega
      have hlt : L₀.length - w_s + j.1 < L₀.length := by omega
      simp_rw [hidx, hL_eq]
      exact List.getElem_append_left hlt
    exact h1.trans (sufWindow_append_right_eq P hP_len ((decodeToken (z 0)).take r.1))
  · rw [sourceContextAtToken_apply]
    change L[L.length - (w_s + 1) + w_s]'(by omega) = (decodeToken (z 0))[r.1]
    have hidx : L.length - (w_s + 1) + w_s = L₀.length := by omega
    simp_rw [hidx, hL_eq]
    simp

private lemma tokSuf_append_decodeToken {𝒴 : Type*} {𝒵 : GreedyVocab 𝒴}
    (z : ℤ → Token 𝒵) (w_s : ℕ) :
    let tokSuf : (ℤ → Token 𝒵) → Fin w_s → 𝒴 := fun z' ↦
      sufWindow w_s (decodeTokens (List.ofFn (pastWindow (fun j z'' ↦ z'' j) 0 w_s z')))
        (by simpa [← sourceSpan_def] using
          length_le_sourceSpan (List.ofFn (pastWindow (fun j z'' ↦ z'' j) 0 w_s z')));
    sufWindow w_s (List.ofFn (tokSuf z) ++ decodeToken (z 0)) (by simp) =
      tokSuf (shiftInt (Token 𝒵) 1 z) := by
  intro tokSuf
  let P := decodeTokens (List.ofFn (pastWindow (fun j z' ↦ z' j) 0 w_s z))
  have hP_len : w_s ≤ P.length := by
    simpa [P, ← sourceSpan_def] using
      length_le_sourceSpan (List.ofFn (pastWindow (fun j z' ↦ z' j) 0 w_s z))
  let P1 := decodeTokens (List.ofFn (pastWindow (fun j z' ↦ z' j) 0 w_s (shiftInt (Token 𝒵) 1 z)))
  have hP1_len : w_s ≤ P1.length := by
    simpa [P1, ← sourceSpan_def] using
      length_le_sourceSpan (List.ofFn (pastWindow (fun j z' ↦ z' j) 0 w_s
        (shiftInt (Token 𝒵) 1 z)))
  have hlist : List.ofFn (pastWindow (fun j z' ↦ z' j) 0 w_s z) ++ [z 0] =
      [z (-(w_s : ℤ))] ++
        List.ofFn (pastWindow (fun j z' ↦ z' j) 0 w_s (shiftInt (Token 𝒵) 1 z)) := by
    refine List.ext_getElem (by simp) fun i hi1 hi2 ↦ ?_
    by_cases hiw : i < w_s
    · have hleft :
          (List.ofFn (pastWindow (fun j z' ↦ z' j) 0 w_s z) ++ [z 0])[i]'hi1 =
            pastWindow (fun j z' ↦ z' j) 0 w_s z ⟨i, hiw⟩ := by
        rw [List.getElem_append_left (by simp only [List.length_ofFn]; exact hiw),
          List.getElem_ofFn]
      rw [hleft]
      cases i with
      | zero => simp [pastWindow_apply]
      | succ i =>
        have hright :
            ([z (-(w_s : ℤ))] ++
              List.ofFn (pastWindow (fun j z' ↦ z' j) 0 w_s (shiftInt (Token 𝒵) 1 z)))[i + 1]'hi2 =
              pastWindow (fun j z' ↦ z' j) 0 w_s (shiftInt (Token 𝒵) 1 z) ⟨i, by omega⟩ := by
          have hge : ([z (-(w_s : ℤ))] : List (Token 𝒵)).length ≤ i + 1 := by simp
          rw [List.getElem_append_right hge]
          have hidx : i + 1 - ([z (-(w_s : ℤ))] : List (Token 𝒵)).length = i := by simp
          simp_rw [hidx]
          exact List.getElem_ofFn _
        rw [hright]
        simp only [pastWindow_apply, shiftInt_apply]
        congr 1; omega
    · have hi_eq : i = w_s := by simp at hi1; omega
      have hleft :
          (List.ofFn (pastWindow (fun j z' ↦ z' j) 0 w_s z) ++ [z 0])[i]'hi1 = z 0 := by
        have hge : (List.ofFn (pastWindow (fun j z' ↦ z' j) 0 w_s z)).length ≤ i := by
          simp; omega
        rw [List.getElem_append_right hge]
        have hidx : i - (List.ofFn (pastWindow (fun j z' ↦ z' j) 0 w_s z)).length = 0 := by
          simp; omega
        simp_rw [hidx]
        simp
      rw [hleft]
      cases w_s with
      | zero =>
        have hi0 : i = 0 := by simp at hi1; omega
        simp [hi0]
      | succ m =>
        have hright :
            ([z (-((m + 1 : ℕ) : ℤ))] ++
              List.ofFn (pastWindow (fun j z' ↦ z' j) 0 (m + 1)
                (shiftInt (Token 𝒵) 1 z)))[i]'hi2 =
              pastWindow (fun j z' ↦ z' j) 0 (m + 1) (shiftInt (Token 𝒵) 1 z)
                ⟨m, Nat.lt_succ_self m⟩ := by
          have hge : ([z (-((m + 1 : ℕ) : ℤ))] : List (Token 𝒵)).length ≤ i := by
            simp; omega
          rw [List.getElem_append_right hge]
          have hidx : i - ([z (-((m + 1 : ℕ) : ℤ))] : List (Token 𝒵)).length = m := by
            simp; omega
          simp_rw [hidx]
          exact List.getElem_ofFn _
        rw [hright]
        simp only [pastWindow_apply, shiftInt_apply]
        congr 1; omega
  have hdec : P ++ decodeToken (z 0) = decodeToken (z (-(w_s : ℤ))) ++ P1 := by
    have h := congrArg decodeTokens hlist
    simpa [P, P1, decodeTokens_append] using h
  rw [← sufWindow_append_right_eq P hP_len (decodeToken (z 0))]
  exact (sufWindow_congr hdec _ (by simp; omega)).trans
    (sufWindow_append_left (decodeToken (z (-(w_s : ℤ)))) P1 hP1_len)

private lemma transferPredictor_sourceLossENNReal_ne_top {Ω 𝒴 : Type*}
    [MeasurableSpace Ω] [MeasurableSpace 𝒴] [MeasurableSingletonClass 𝒴]
    [Fintype 𝒴] [Nonempty 𝒴]
    {Y : ℤ → Ω → 𝒴} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hY : IsTwoSidedStationary Y μ) (𝒵 : GreedyVocab 𝒴)
    {w w_s : ℕ} (hw : 1 ≤ w) (hws : w_s ≤ worstCaseSpan 𝒵 w)
    {q : ContextPredictor w_s 𝒴} (hq : ∀ c a, q c a ≠ 0) :
    sourceLossENNReal (fun (j : ℤ) (z : ℤ → Token 𝒵) ↦ z j) (tokenizedLaw Y μ 𝒵) w
        (transferPredictor 𝒵 hw hws q) ≠ ∞ := by
  let Z : ℤ → (ℤ → Token 𝒵) → Token 𝒵 := fun j z ↦ z j
  have hae_meas_Z : ∀ j : ℤ, AEMeasurable (Z j) (tokenizedLaw Y μ 𝒵) :=
    fun j ↦ (measurable_pi_apply j).aemeasurable
  rw [sourceLossENNReal_ne_top_iff_ae hae_meas_Z w (transferPredictor 𝒵 hw hws q)]
  filter_upwards [ae_isValidTokenWindow_tokenizedLaw hY.aemeasurable 𝒵 0 w,
    ae_isGreedyAdjacent_tokenizedLaw hY.aemeasurable 𝒵] with z hval hadj
  have hadj_m1 : IsGreedyAdjacent 𝒵 (z (-1)) (z 0) := hadj (-1)
  have hadj_0 : IsGreedyAdjacent 𝒵 (z 0) (z 1) := hadj 0
  have hext_m1 : extSet 𝒵 (z (-1)) ≠ Finset.univ := fun hu ↦
    (isGreedyAdjacent_iff_notMem_extSet 𝒵 (z (-1)) (z 0)).mp hadj_m1
      (hu ▸ Finset.mem_univ _)
  have hext_0 : extSet 𝒵 (z 0) ≠ Finset.univ := fun hu ↦
    (isGreedyAdjacent_iff_notMem_extSet 𝒵 (z 0) (z 1)).mp hadj_0
      (hu ▸ Finset.mem_univ _)
  have hlast : pastWindow Z 0 w z ⟨w - 1, by omega⟩ = z (-1) := by
    simp only [pastWindow_apply, Z]; congr 1; omega
  have hstop_m1 : ∀ c, stopFactor 𝒵 w_s q c (z (-1)) ≠ 0 :=
    fun c ↦ stopFactor_ne_zero_of_ne_univ 𝒵 hq c hext_m1
  have hstop_0 : ∀ c, stopFactor 𝒵 w_s q c (z 0) ≠ 0 :=
    fun c ↦ stopFactor_ne_zero_of_ne_univ 𝒵 hq c hext_0
  rw [transferPredictor_eq_ofSuffix 𝒵 hw hws q hval, hlast,
    transferPredictorOfSuffix_apply_eq 𝒵 w_s q _ _ (hstop_m1 _) hadj_m1]
  exact ENNReal.div_ne_zero.mpr
    ⟨mul_ne_zero (seqProb_ne_zero hq _ _) (hstop_0 _), stopFactor_ne_top _ _ _ _ _⟩

/-- **Exact stationary population loss transfer (`thm:predictor_transfer`, asymptotic identity).**
For any strictly positive `w_s`-context source predictor `q` (`∀ c a, q c a ≠ 0`) with
`w_s ≤ worstCaseSpan 𝒵 w` and `w ≥ 1`, the transferred predictor `transferPredictor 𝒵 hw hws q`
achieves tokenized population loss identically equal to `sourceLossReal Y μ w_s q`. -/
theorem tokPopulationLossReal_transferPredictor_eq {Ω 𝒴 : Type*}
    [MeasurableSpace Ω] [MeasurableSpace 𝒴] [MeasurableSingletonClass 𝒴]
    [Fintype 𝒴] [Nonempty 𝒴]
    {Y : ℤ → Ω → 𝒴} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hY : IsTwoSidedStationary Y μ) (𝒵 : GreedyVocab 𝒴)
    {w w_s : ℕ} (hw : 1 ≤ w) (hws : w_s ≤ worstCaseSpan 𝒵 w)
    {q : ContextPredictor w_s 𝒴} (hq : ∀ c a, q c a ≠ 0) :
    tokPopulationLossReal Y μ 𝒵 w (transferPredictor 𝒵 hw hws q) =
      sourceLossReal Y μ w_s q := by
  classical
  set ν := tokenizedLaw Y μ 𝒵
  let Z : ℤ → (ℤ → Token 𝒵) → Token 𝒵 := fun j z ↦ z j
  let qtilde := transferPredictor 𝒵 hw hws q
  let tokSuf : (ℤ → Token 𝒵) → Fin w_s → 𝒴 := fun z ↦
    sufWindow w_s (decodeTokens (List.ofFn (pastWindow Z 0 w_s z)))
      (by simpa [← sourceSpan_def] using
        length_le_sourceSpan (List.ofFn (pastWindow Z 0 w_s z)))
  let tokStop : (ℤ → Token 𝒵) → ℝ≥0∞ := fun z ↦
    stopFactor 𝒵 w_s q (tokSuf z) (z (-1))
  have hae_valid := ae_isValidTokenWindow_tokenizedLaw hY.aemeasurable 𝒵 0 w
  have hae_adj := ae_isGreedyAdjacent_tokenizedLaw hY.aemeasurable 𝒵
  have hae_step : ∀ᵐ z ∂ν,
      qtilde (pastWindow Z 0 w z) (z 0) =
        seqProb q (tokSuf z) (decodeToken (z 0)) *
          tokStop (shiftInt (Token 𝒵) 1 z) / tokStop z ∧
      tokStop z ≠ 0 ∧ tokStop (shiftInt (Token 𝒵) 1 z) ≠ 0 ∧
      qtilde (pastWindow Z 0 w z) (z 0) ≠ 0 := by
    filter_upwards [hae_valid, hae_adj] with z hval hadj
    have hadj_m1 : IsGreedyAdjacent 𝒵 (z (-1)) (z 0) := hadj (-1)
    have hadj_0 : IsGreedyAdjacent 𝒵 (z 0) (z 1) := hadj 0
    have hext_m1 : extSet 𝒵 (z (-1)) ≠ Finset.univ := fun hu ↦
      (isGreedyAdjacent_iff_notMem_extSet 𝒵 (z (-1)) (z 0)).mp hadj_m1
        (hu ▸ Finset.mem_univ _)
    have hext_0 : extSet 𝒵 (shiftInt (Token 𝒵) 1 z (-1)) ≠ Finset.univ := by
      rw [shiftInt_apply]
      intro hu
      exact (isGreedyAdjacent_iff_notMem_extSet 𝒵 (z 0) (z 1)).mp hadj_0
        (hu ▸ Finset.mem_univ _)
    have hstop_m1 : tokStop z ≠ 0 :=
      stopFactor_ne_zero_of_ne_univ 𝒵 hq _ hext_m1
    have hstop_0 : tokStop (shiftInt (Token 𝒵) 1 z) ≠ 0 :=
      stopFactor_ne_zero_of_ne_univ 𝒵 hq _ hext_0
    have hlast : pastWindow Z 0 w z ⟨w - 1, by omega⟩ = z (-1) := by
      simp only [pastWindow_apply, Z]; congr 1; omega
    have hsuf_eq : sufWindow w_s (decodeTokens (List.ofFn (pastWindow Z 0 w z)))
        ((sourceSpan_def _).symm ▸ hws.trans (worstCaseSpan_le_sourceSpan hval)) =
        tokSuf z :=
      sufWindow_pastWindow_eq z _ _
    have hsuf_shift : sufWindow w_s (List.ofFn (tokSuf z) ++ decodeToken (z 0)) (by simp) =
        tokSuf (shiftInt (Token 𝒵) 1 z) :=
      tokSuf_append_decodeToken z w_s
    have hshift_m1 : shiftInt (Token 𝒵) 1 z (-1) = z 0 := by simp [shiftInt_apply]
    have hq_eq : qtilde (pastWindow Z 0 w z) (z 0) =
        seqProb q (tokSuf z) (decodeToken (z 0)) *
          tokStop (shiftInt (Token 𝒵) 1 z) / tokStop z := by
      dsimp only [qtilde]
      rw [transferPredictor_eq_ofSuffix 𝒵 hw hws q hval, hlast, hsuf_eq,
        transferPredictorOfSuffix_apply_eq 𝒵 w_s q _ _ hstop_m1 hadj_m1, hsuf_shift]
      dsimp only [tokStop]
      rw [hshift_m1]
    have hne : qtilde (pastWindow Z 0 w z) (z 0) ≠ 0 := by
      rw [hq_eq]
      exact ENNReal.div_ne_zero.mpr
        ⟨mul_ne_zero (seqProb_ne_zero hq _ _) hstop_0, stopFactor_ne_top _ _ _ _ _⟩
    exact ⟨hq_eq, hstop_m1, hstop_0, hne⟩
  have hae_meas_Z : ∀ j : ℤ, AEMeasurable (Z j) ν := fun j ↦ (measurable_pi_apply j).aemeasurable
  have hloss_ne_top : sourceLossENNReal Z ν w qtilde ≠ ∞ :=
    transferPredictor_sourceLossENNReal_ne_top hY 𝒵 hw hws hq
  rw [tokPopulationLossReal_eq_div, sourceLossReal_eq_integral_of_ne_top hae_meas_Z w hloss_ne_top]
  let g : (Fin (w_s + 1) → 𝒴) → ℝ := fun u ↦
    -Real.logb 2 (q (fun j : Fin w_s ↦ u j.castSucc) (u (Fin.last w_s))).toReal
  let f1 : (ℤ → Token 𝒵) → ℝ := fun z ↦
    ∑ r : Fin (decodeToken (z 0)).length, g (sourceContextAtToken z w_s r)
  let f2 : (ℤ → Token 𝒵) → ℝ := fun z ↦ -Real.logb 2 (tokStop z).toReal
  have hf1_eq : ∀ z, f1 z = -Real.logb 2 (seqProb q (tokSuf z) (decodeToken (z 0))).toReal :=
    fun z ↦ by
      rw [seqProb_def, ENNReal.toReal_prod,
        Real.logb_prod _ _ fun r _ ↦ (ENNReal.toReal_pos (hq _ _) (PMF.apply_ne_top _ _)).ne',
        ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      have hsp := sourceContextAtToken_split z w_s r
      dsimp only [g]
      rw [hsp.1, hsp.2]
  have hae_integrand : (fun z ↦ (negLog2ENNReal (qtilde (pastWindow Z 0 w z) (z 0))).toReal) =ᵐ[ν]
      fun z ↦ f1 z + (f2 (shiftInt (Token 𝒵) 1 z) - f2 z) := by
    filter_upwards [hae_step] with z ⟨hq_eq, hsm1, hs0, hne⟩
    rw [toReal_negLog2ENNReal hne (PMF.coe_le_one _ _), hq_eq, ENNReal.toReal_div,
      ENNReal.toReal_mul]
    have hseq_pos : 0 < (seqProb q (tokSuf z) (decodeToken (z 0))).toReal :=
      ENNReal.toReal_pos (seqProb_ne_zero hq _ _) (seqProb_ne_top _ _ _)
    have hsm1_pos : 0 < (tokStop z).toReal :=
      ENNReal.toReal_pos hsm1 (stopFactor_ne_top _ _ _ _ _)
    have hs0_pos : 0 < (tokStop (shiftInt (Token 𝒵) 1 z)).toReal :=
      ENNReal.toReal_pos hs0 (stopFactor_ne_top _ _ _ _ _)
    rw [Real.logb_div (mul_pos hseq_pos hs0_pos).ne' hsm1_pos.ne',
      Real.logb_mul hseq_pos.ne' hs0_pos.ne', hf1_eq z]
    dsimp only [f2]
    ring
  have hf1_int : Integrable f1 ν := by
    let I1 : Finset ℤ := Finset.Icc (-(w_s : ℤ)) 0
    let pad1 : (↥I1 → Token 𝒵) → ℤ → Token 𝒵 :=
      fun x k ↦ if hk : k ∈ I1 then x ⟨k, hk⟩ else singletonToken 𝒵 (Classical.arbitrary 𝒴)
    have hpad1 : ∀ z, f1 z = f1 (pad1 (I1.restrict z)) := fun z ↦ by
      have h0 : pad1 (I1.restrict z) 0 = z 0 := by simp [pad1, I1]
      have hpw : pastWindow Z 0 w_s (pad1 (I1.restrict z)) = pastWindow Z 0 w_s z := by
        ext j
        have hj : -(w_s : ℤ) + j.1 ∈ I1 := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        simp [pastWindow_apply, Z, pad1, hj]
      have hsuf : tokSuf (pad1 (I1.restrict z)) = tokSuf z := by
        dsimp only [tokSuf]
        exact sufWindow_congr (by rw [hpw]) _ _
      rw [hf1_eq, hf1_eq, hsuf, h0]
    rw [show f1 = fun z ↦ f1 (pad1 (I1.restrict z)) from funext hpad1]
    exact integrable_of_finset_restrict ν I1 (fun x ↦ f1 (pad1 x))
  have hf2_int : Integrable f2 ν := by
    let I2 : Finset ℤ := insert (-1 : ℤ) (Finset.Ico (-(w_s : ℤ)) 0)
    let pad2 : (↥I2 → Token 𝒵) → ℤ → Token 𝒵 :=
      fun x k ↦ if hk : k ∈ I2 then x ⟨k, hk⟩ else singletonToken 𝒵 (Classical.arbitrary 𝒴)
    have hpad2 : ∀ z, f2 z = f2 (pad2 (I2.restrict z)) := fun z ↦ by
      have hm1 : pad2 (I2.restrict z) (-1) = z (-1) := by simp [pad2, I2]
      have hpw : pastWindow Z 0 w_s (pad2 (I2.restrict z)) = pastWindow Z 0 w_s z := by
        ext j
        have hj : -(w_s : ℤ) + j.1 ∈ I2 := Finset.mem_insert_of_mem
          (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
        simp [pastWindow_apply, Z, pad2, hj]
      have hsuf : tokSuf (pad2 (I2.restrict z)) = tokSuf z := by
        dsimp only [tokSuf]
        exact sufWindow_congr (by rw [hpw]) _ _
      dsimp only [f2, tokStop]
      rw [hsuf, hm1]
    rw [show f2 = fun z ↦ f2 (pad2 (I2.restrict z)) from funext hpad2]
    exact integrable_of_finset_restrict ν I2 (fun x ↦ f2 (pad2 x))
  have hmp_shift : MeasurePreserving (shiftInt (Token 𝒵) 1) ν ν := by
    have h := (isTwoSidedStationary_iff.mp (isTwoSidedStationary_tokenizedCoord Y μ 𝒵)).2
    have hmap : pathLawZ ν Z = ν := by
      rw [pathLawZ_def]
      exact Measure.map_id
    rwa [hmap] at h
  have hmp : MeasurePreserving (shiftIntMeasurableEquiv (Token 𝒵) 1) ν ν := by
    have heq : (shiftIntMeasurableEquiv (Token 𝒵) 1 : (ℤ → Token 𝒵) → ℤ → Token 𝒵) =
        shiftInt (Token 𝒵) 1 := funext (shiftIntMeasurableEquiv_apply (α := Token 𝒵) 1)
    rwa [heq]
  have hf2_shift_int : Integrable (fun z ↦ f2 (shiftInt (Token 𝒵) 1 z)) ν := by
    have hint :=
      (hmp.integrable_comp_emb (shiftIntMeasurableEquiv (Token 𝒵) 1).measurableEmbedding).mpr
        hf2_int
    dsimp only [Function.comp_def] at hint
    simpa only [shiftIntMeasurableEquiv_apply] using hint
  have hf2_shift_eq : ∫ z, f2 (shiftInt (Token 𝒵) 1 z) ∂ν = ∫ z, f2 z ∂ν := by
    simpa only [shiftIntMeasurableEquiv_apply] using hmp.integral_comp' f2
  have hint_eq : ∫ z, (negLog2ENNReal (qtilde (pastWindow Z 0 w z) (z 0))).toReal ∂ν =
      ∫ z, f1 z ∂ν := by
    rw [integral_congr_ae hae_integrand,
      integral_add (f := f1) (g := fun z ↦ f2 (shiftInt (Token 𝒵) 1 z) - f2 z)
        hf1_int (hf2_shift_int.sub hf2_int),
      integral_sub hf2_shift_int hf2_int, hf2_shift_eq, sub_self, add_zero]
  rw [hint_eq, palmExpectation_tokenizedLaw_eq hY 𝒵 w_s g,
    sourceLossReal_eq_integral_of_ne_top hY.aemeasurable w_s
      (sourceLossENNReal_ne_top_of_pos w_s hq)]
  refine integral_congr_ae (ae_of_all μ fun ω ↦ ?_)
  dsimp only [g]
  rw [toReal_negLog2ENNReal (hq _ _) (PMF.coe_le_one _ _)]
  have h1 : (fun k : Fin w_s ↦ Y ((k.castSucc.1 : ℤ) - w_s) ω) = pastWindow Y 0 w_s ω := by
    ext k; simp only [Fin.val_castSucc, pastWindow_apply]; congr 1; omega
  have h2 : Y (((Fin.last w_s).1 : ℤ) - w_s) ω = Y 0 ω := by simp
  rw [h1, h2]

/-- Uniformly smoothed `w_s`-context source predictor `(1 - t) q(a ∣ c) + t / |𝒴|`, with
`t = max 0 (min 1 η)`. -/
def smoothedPredictor {𝒴 : Type*} [Fintype 𝒴] [Nonempty 𝒴] {w_s : ℕ}
    (q : ContextPredictor w_s 𝒴) (η : ℝ) : ContextPredictor w_s 𝒴 :=
  let t : ℝ := max 0 (min 1 η)
  fun c ↦
    PMF.ofFintype
      (fun a : 𝒴 ↦
        ENNReal.ofReal (1 - t) * q c a + ENNReal.ofReal t * (Fintype.card 𝒴 : ℝ≥0∞)⁻¹)
      (by
        have ht0 : 0 ≤ t := le_max_left 0 _
        have ht1 : t ≤ 1 := max_le (by norm_num) (min_le_left 1 η)
        have hq_sum : ∑ a : 𝒴, q c a = 1 :=
          (tsum_fintype (q c)).symm.trans (PMF.tsum_coe (q c))
        have hu_sum : ∑ _a : 𝒴, (Fintype.card 𝒴 : ℝ≥0∞)⁻¹ = 1 := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
            ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
              (ENNReal.natCast_ne_top _)]
        simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, hq_sum, hu_sum, mul_one,
          ← ENNReal.ofReal_add (sub_nonneg.mpr ht1) ht0]
        simp)

lemma smoothedPredictor_apply_of_mem_Icc {𝒴 : Type*} [Fintype 𝒴] [Nonempty 𝒴] {w_s : ℕ}
    (q : ContextPredictor w_s 𝒴) {η : ℝ} (h0 : 0 ≤ η) (h1 : η ≤ 1)
    (c : Fin w_s → 𝒴) (a : 𝒴) :
    smoothedPredictor q η c a =
      ENNReal.ofReal (1 - η) * q c a + ENNReal.ofReal η * (Fintype.card 𝒴 : ℝ≥0∞)⁻¹ := by
  have ht : max 0 (min 1 η) = η := by
    rw [min_eq_right h1, max_eq_right h0]
  simp [smoothedPredictor, ht]

lemma smoothedPredictor_pos_of_mem_Ioo {𝒴 : Type*} [Fintype 𝒴] [Nonempty 𝒴] {w_s : ℕ}
    (q : ContextPredictor w_s 𝒴) {η : ℝ} (hη : η ∈ Set.Ioo (0 : ℝ) 1)
    (c : Fin w_s → 𝒴) (a : 𝒴) :
    smoothedPredictor q η c a ≠ 0 := by
  rw [smoothedPredictor_apply_of_mem_Icc q hη.1.le hη.2.le c a]
  intro h0
  have h2 := (add_eq_zero.mp h0).2
  rcases mul_eq_zero.mp h2 with hη0 | hc0
  · exact hη.1.not_ge (ENNReal.ofReal_eq_zero.mp hη0)
  · simp [ENNReal.inv_eq_zero, ENNReal.natCast_ne_top] at hc0

/-- Continuity of `sourceLossReal Y μ w_s (smoothedPredictor q η)` as `η → 0+` for any `q`
with finite expected log-loss. -/
theorem tendsto_sourceLossReal_smoothedPredictor {Ω 𝒴 : Type*} [MeasurableSpace Ω]
    [MeasurableSpace 𝒴] [MeasurableSingletonClass 𝒴] [Fintype 𝒴] [Nonempty 𝒴]
    {Y : ℤ → Ω → 𝒴} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hY : ∀ i, AEMeasurable (Y i) μ) (w_s : ℕ) {q : ContextPredictor w_s 𝒴}
    (hq : sourceLossENNReal Y μ w_s q ≠ ∞) :
    Tendsto (fun η : ℝ ↦ sourceLossReal Y μ w_s (smoothedPredictor q η))
      (𝓝[>] 0) (𝓝 (sourceLossReal Y μ w_s q)) := by
  classical
  set P : Measure ((Fin w_s → 𝒴) × 𝒴) :=
    μ.map fun ω ↦ (pastWindow Y 0 w_s ω, Y 0 ω)
  have _ : IsProbabilityMeasure P :=
    (Measure.isProbabilityMeasure_map_iff
      ((aemeasurable_pastWindow hY 0 w_s).prodMk (hY 0))).mpr inferInstance
  have hloss_sum : ∀ q' : ContextPredictor w_s 𝒴,
      sourceLossENNReal Y μ w_s q' =
        ∑ p : (Fin w_s → 𝒴) × 𝒴, P {p} * negLog2ENNReal (q' p.1 p.2) := fun q' ↦ by
    have hmeas_q : Measurable (fun p : (Fin w_s → 𝒴) × 𝒴 ↦ negLog2ENNReal (q' p.1 p.2)) :=
      fun s _ ↦ (Set.toFinite _).measurableSet
    rw [sourceLossENNReal_def,
      ← lintegral_map' hmeas_q.aemeasurable ((aemeasurable_pastWindow hY 0 w_s).prodMk (hY 0)),
      lintegral_fintype]
    exact Finset.sum_congr rfl fun p _ ↦ mul_comm _ _
  have hq_support : ∀ p : (Fin w_s → 𝒴) × 𝒴, P {p} ≠ 0 → q p.1 p.2 ≠ 0 := fun p hP ↦ by
    have hsum_top := hq
    rw [hloss_sum q, ENNReal.sum_ne_top] at hsum_top
    have hterm := hsum_top p (Finset.mem_univ p)
    intro h0
    apply hterm
    rw [h0, negLog2ENNReal_zero, ENNReal.mul_top hP]
  have hq_real : sourceLossReal Y μ w_s q =
      ∑ p : (Fin w_s → 𝒴) × 𝒴,
        P.real {p} * (if h : P {p} ≠ 0 then -Real.logb 2 (q p.1 p.2).toReal else 0) := by
    rw [sourceLossReal_def, hloss_sum q,
      ENNReal.toReal_sum fun p _ ↦ by
        by_cases hP : P {p} = 0
        · simp [hP]
        · exact ENNReal.mul_ne_top (measure_ne_top P {p})
            ((negLog2ENNReal_ne_top_iff (PMF.apply_ne_top _ _)).2 (hq_support p hP))]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    by_cases hP : P {p} = 0
    · simp [Measure.real, hP]
    · simp only [hP, ne_eq, not_false_eq_true, ↓reduceDIte]
      rw [ENNReal.toReal_mul, toReal_negLog2ENNReal (hq_support p hP) (PMF.coe_le_one _ _),
        Measure.real_def]
  have hev_real : ∀ᶠ η : ℝ in 𝓝[>] 0,
      sourceLossReal Y μ w_s (smoothedPredictor q η) =
        ∑ p : (Fin w_s → 𝒴) × 𝒴,
          P.real {p} * (if h : P {p} ≠ 0 then
            -Real.logb 2 (smoothedPredictor q η p.1 p.2).toReal else 0) := by
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with η hη
    have hsm_pos := smoothedPredictor_pos_of_mem_Ioo q hη
    rw [sourceLossReal_def, hloss_sum (smoothedPredictor q η),
      ENNReal.toReal_sum fun p _ ↦ ENNReal.mul_ne_top (measure_ne_top P {p})
        ((negLog2ENNReal_ne_top_iff (PMF.apply_ne_top _ _)).2 (hsm_pos p.1 p.2))]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    by_cases hP : P {p} = 0
    · simp [Measure.real, hP]
    · simp only [hP, ne_eq, not_false_eq_true, ↓reduceDIte]
      rw [ENNReal.toReal_mul,
        toReal_negLog2ENNReal (hsm_pos p.1 p.2) (PMF.coe_le_one _ _), Measure.real_def]
  rw [hq_real]
  refine (tendsto_finset_sum_real Finset.univ fun p _ ↦ ?_).congr'
    (hev_real.mono fun _ h ↦ h.symm)
  by_cases hP : P {p} = 0
  · simp [Measure.real, hP]
  · simp only [hP, ne_eq, not_false_eq_true, ↓reduceDIte]
    refine tendsto_const_nhds.mul ?_
    have hq_pos : 0 < (q p.1 p.2).toReal :=
      ENNReal.toReal_pos (hq_support p hP) (PMF.apply_ne_top _ _)
    have hinner : Tendsto (fun η : ℝ ↦ (smoothedPredictor q η p.1 p.2).toReal)
        (𝓝[>] 0) (𝓝 (q p.1 p.2).toReal) := by
      have hev_val : ∀ᶠ η : ℝ in 𝓝[>] 0,
          (smoothedPredictor q η p.1 p.2).toReal =
            (1 - η) * (q p.1 p.2).toReal + η * (Fintype.card 𝒴 : ℝ)⁻¹ := by
        filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with η hη
        rw [smoothedPredictor_apply_of_mem_Icc q hη.1.le hη.2.le, ENNReal.toReal_add
            (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (PMF.apply_ne_top _ _))
            (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (by simp)),
          ENNReal.toReal_mul, ENNReal.toReal_mul,
          ENNReal.toReal_ofReal (sub_nonneg.mpr hη.2.le), ENNReal.toReal_ofReal hη.1.le,
          ENNReal.toReal_inv, ENNReal.toReal_natCast]
      have hlim : Tendsto
          (fun η : ℝ ↦ (1 - η) * (q p.1 p.2).toReal + η * (Fintype.card 𝒴 : ℝ)⁻¹)
          (𝓝[>] 0) (𝓝 ((1 - 0) * (q p.1 p.2).toReal + 0 * (Fintype.card 𝒴 : ℝ)⁻¹)) :=
        ((tendsto_const_nhds.sub tendsto_id).mono_left nhdsWithin_le_nhds |>.mul
          tendsto_const_nhds).add
          ((tendsto_id.mono_left nhdsWithin_le_nhds).mul tendsto_const_nhds)
      simpa using hlim.congr' (hev_val.mono fun _ h ↦ h.symm)
    have hlog : Tendsto (fun η : ℝ ↦ -Real.logb 2 (smoothedPredictor q η p.1 p.2).toReal)
        (𝓝[>] 0) (𝓝 (-Real.logb 2 (q p.1 p.2).toReal)) :=
      ((Real.continuousAt_log hq_pos.ne').div_const (Real.log 2)).neg.tendsto.comp hinner
    simpa only [Function.comp_apply, Real.logb] using hlog

/-- **Tokenized optimality bound (`cor:tok_no_loss`, general stationary version).**
For any two-sided strictly stationary source `{Y_i}` on a finite alphabet `𝒴` and any
token-window length `w ≥ 1`, the optimal `w`-context tokenized loss satisfies
`ℒ_Z^tok(w) ≤ ℒ_Y(w_s(w))` where `w_s(w) = worstCaseSpan 𝒵 w`. -/
theorem tok_no_loss {Ω 𝒴 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒴]
    [MeasurableSingletonClass 𝒴] [Nonempty 𝒴]
    {Y : ℤ → Ω → 𝒴} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hY : IsTwoSidedStationary Y μ) (𝒵 : GreedyVocab 𝒴) {w : ℕ} (hw : 1 ≤ w) :
    optimalTokLoss Y μ 𝒵 w ≤ optimalSourceLoss Y μ (worstCaseSpan 𝒵 w) := by
  have _ : Finite 𝒴 := finite_of_greedyVocab 𝒵
  classical
  let _ : Fintype 𝒴 := Fintype.ofFinite 𝒴
  set w_s := worstCaseSpan 𝒵 w
  obtain ⟨q_opt, hq_opt⟩ := exists_optimal_sourcePredictor hY.aemeasurable w_s
  have hq_ne_top : sourceLossENNReal Y μ w_s q_opt ≠ ∞ := by
    rw [hq_opt]; exact ENNReal.ofReal_ne_top
  have hq_real : sourceLossReal Y μ w_s q_opt = optimalSourceLoss Y μ w_s := by
    rw [sourceLossReal_def, hq_opt, optimalSourceLoss_def,
      ENNReal.toReal_ofReal ENNReal.toReal_nonneg]
  have hev_le : ∀ᶠ η : ℝ in 𝓝[>] 0,
      optimalTokLoss Y μ 𝒵 w ≤
        sourceLossReal Y μ w_s (smoothedPredictor q_opt η) := by
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with η hη
    have hsm_pos := smoothedPredictor_pos_of_mem_Ioo q_opt hη
    let qtilde := transferPredictor 𝒵 hw (le_refl w_s) (smoothedPredictor q_opt η)
    have hqtilde_fin : tokPopulationLossENNReal Y μ 𝒵 w qtilde ≠ ∞ := by
      rw [tokPopulationLossENNReal_def]
      exact ENNReal.div_ne_top
        (transferPredictor_sourceLossENNReal_ne_top hY 𝒵 hw (le_refl w_s) hsm_pos)
        (ENNReal.ofReal_pos.mpr (expectedTokenLen_pos Y μ 𝒵)).ne'
    exact (optimalTokLoss_le_tokPopulationLossReal Y μ 𝒵 w hqtilde_fin).trans_eq
      (tokPopulationLossReal_transferPredictor_eq hY 𝒵 hw (le_refl w_s) hsm_pos)
  rw [← hq_real]
  exact ge_of_tendsto (tendsto_sourceLossReal_smoothedPredictor hY.aemeasurable w_s hq_ne_top)
    hev_le

/-- **Corollary 4.2 (`cor:tok_no_loss`, ergodic `k`-th order Markov formulation).**
Under `IsTwoSidedErgodic Y μ` and `IsKthOrderMarkov Y μ k`, `optimalTokLoss Y μ 𝒵 w ≤
optimalSourceLoss Y μ (worstCaseSpan 𝒵 w)`, and when `k ≤ worstCaseSpan 𝒵 w`,
`optimalTokLoss Y μ 𝒵 w ≤ optimalSourceLoss Y μ k`. -/
theorem tok_no_loss_of_isKthOrderMarkov {Ω 𝒴 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒴]
    [MeasurableSingletonClass 𝒴] [Nonempty 𝒴]
    {Y : ℤ → Ω → 𝒴} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hY_erg : IsTwoSidedErgodic Y μ) (hYm : ∀ i, Measurable (Y i))
    {k : ℕ} (hM : IsKthOrderMarkov Y μ k)
    (𝒵 : GreedyVocab 𝒴) {w : ℕ} (hw : 1 ≤ w) (hkw : k ≤ worstCaseSpan 𝒵 w) :
    optimalTokLoss Y μ 𝒵 w ≤ optimalSourceLoss Y μ k := by
  have _ : Finite 𝒴 := finite_of_greedyVocab 𝒵
  exact (tok_no_loss hY_erg.isTwoSidedStationary 𝒵 hw).trans_eq
    (optimalSourceLoss_eq_of_isKthOrderMarkov hYm hM hkw)

end AsymptoticTransferAndNoLoss

end Papers.arxiv_2605_13485
