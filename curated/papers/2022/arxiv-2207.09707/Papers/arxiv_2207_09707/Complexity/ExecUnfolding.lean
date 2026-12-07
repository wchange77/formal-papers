module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rodica Condurache, Catalin Dima, Madalina
   Jitaru, Youssouf Oualhadj, Nicolas Troquard, "Careful Autonomous Agents in Environments With
   Multiple Common Resources", arXiv:2207.09707, https://arxiv.org/abs/2207.09707, DOI:
   https://doi.org/10.4204/EPTCS.362.3. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2207_09707.BoundedUnfolding
public import Papers.arxiv_2207_09707.Complexity.Instance

/-!
# Executable Plain-Table Bounded Unfolding Arena

Provides a mixed-radix plain-list construction `buildUnfoldingTable` of the finite unfolded arena
`Ĝ` from Section 4 of `arXiv:2207.09707`, together with:
1. Exact arena isomorphism to `unfoldingArena` (`BoundedUnfolding.lean`), transferring Proposition 4
   (`hasBoundedCarefulSolution_iff_exists_unfolding_nash`) to `tableToArena`,
2. Fresh bottom atomic proposition `botAP inst` avoiding all propositions in `inst`.

The polynomial-time certificates live in `Complexity.ExecUnfoldingPoly`.

## Main definitions

* `Papers.arxiv_2207_09707.TableArena`, `encTableArena`, `tableToArena`: plain-list finite arena.
* `Papers.arxiv_2207_09707.botAP`: fresh atomic proposition encoding `⊥`.
* `Papers.arxiv_2207_09707.buildUnfoldingTable`: executable builder of `Ĝ`.

## Main results

* `Papers.arxiv_2207_09707.hasBoundedCarefulSolution_iff_tableArena_nash`: exact correspondence
  between `HasBoundedCarefulSolution` on `inst.toArena` and Nash equilibrium existence on
  `tableToArena (buildUnfoldingTable inst pad)`.

## References

* R. Condurache, C. Dima, M. Jitaru, Y. Oualhadj, N. Troquard, *Careful Autonomous Agents in
  Environments With Multiple Common Resources*, AREA 2022, EPTCS 362, pp. 17–28,
  `arXiv:2207.09707`, DOI `10.4204/EPTCS.362.3`.
-/

public section

namespace Papers.arxiv_2207_09707

open Turing.MultiTapeTM

/-! ### Mixed-Radix Vector Encoding -/

/-- Capacity radices `min (pad + 1) (B_r + 1)` in unary. -/
@[expose] def capBounds (bounds : List ℕ) (pad : ℕ) : List ℕ :=
  bounds.map fun b => min (pad + 1) (b + 1)

/-- Capped product `∏ m_r`, saturated at `pad + 1`. -/
@[expose] def radixProd (radices : List ℕ) (pad : ℕ) : ℕ :=
  radices.foldl (fun acc m => min (acc * m) (pad + 1)) 1

/-- Decode mixed-radix natural `code` into digit vector along `radices`. -/
@[expose] def decodeVec (radices : List ℕ) (code : ℕ) : List ℕ :=
  (radices.foldl (fun (st : ℕ × List ℕ) m => (st.1 / m, st.2 ++ [st.1 % m])) (code, [])).2

/-- Encode digit vector `vals` along `radices`, capped at `pad + 1`. -/
@[expose] def encodeVecCapped (radices vals : List ℕ) (pad : ℕ) : ℕ :=
  (List.range radices.length).reverse.foldl
    (fun acc r => min (acc * radices.getD r 1 + vals.getD r 0) (pad + 1)) 0

theorem radixProd_fold_le (l : List ℕ) (pad init : ℕ) (hi : init ≤ pad + 1) :
    l.foldl (fun acc m => min (acc * m) (pad + 1)) init ≤ pad + 1 := by
  induction l generalizing init with
  | nil => exact hi
  | cons m l ih => simp only [List.foldl_cons]; exact ih _ (min_le_right _ _)

theorem radixProd_le (radices : List ℕ) (pad : ℕ) : radixProd radices pad ≤ pad + 1 :=
  radixProd_fold_le radices pad 1 (by omega)

theorem radixProd_pos (radices : List ℕ) (pad : ℕ) (hpos : ∀ m ∈ radices, 0 < m) :
    0 < radixProd radices pad := by
  have haux : ∀ (l : List ℕ) (init : ℕ), 0 < init → (∀ m ∈ l, 0 < m) →
      0 < l.foldl (fun acc m => min (acc * m) (pad + 1)) init := by
    intro l
    induction l with
    | nil => intro init hi _; exact hi
    | cons m l ih =>
      intro init hi hl
      simp only [List.foldl_cons]
      have hm := hl m (List.mem_cons_self ..)
      exact ih _ (lt_min (Nat.mul_pos hi hm) (Nat.succ_pos pad))
        fun x hx => hl x (List.mem_cons_of_mem _ hx)
  exact haux radices 1 Nat.one_pos hpos

theorem radixProd_eq {radices : List ℕ} {pad : ℕ}
    (hpos : ∀ m ∈ radices, 0 < m) (hle : radices.prod ≤ pad) :
    radixProd radices pad = radices.prod := by
  have haux : ∀ (l : List ℕ) (init : ℕ), 0 < init → (∀ m ∈ l, 0 < m) → init * l.prod ≤ pad →
      l.foldl (fun acc m => min (acc * m) (pad + 1)) init = init * l.prod := by
    intro l
    induction l with
    | nil => intro init _ _ _; simp
    | cons m l ih =>
      intro init hi hl hbd
      simp only [List.foldl_cons, List.prod_cons] at hbd ⊢
      have hm := hl m (List.mem_cons_self ..)
      have hlp : 0 < l.prod := List.prod_pos fun x hx => hl x (List.mem_cons_of_mem _ hx)
      have hstep : init * m ≤ pad := by
        calc init * m ≤ (init * m) * l.prod := Nat.le_mul_of_pos_right _ hlp
          _ = init * (m * l.prod) := Nat.mul_assoc init m l.prod
          _ ≤ pad := hbd
      rw [min_eq_left (Nat.le_succ_of_le hstep)]
      have hbd' : init * m * l.prod ≤ pad := by rwa [Nat.mul_assoc]
      rw [ih (init * m) (Nat.mul_pos hi hm) (fun x hx => hl x (List.mem_cons_of_mem _ hx)) hbd',
        Nat.mul_assoc]
  have := haux radices 1 Nat.one_pos hpos (by simpa using hle)
  simpa [radixProd] using this

private theorem decodeVec_aux (radices : List ℕ) (code : ℕ) (acc : List ℕ) :
    (radices.foldl (fun (st : ℕ × List ℕ) m => (st.1 / m, st.2 ++ [st.1 % m])) (code, acc)).2 =
      acc ++ decodeVec radices code := by
  induction radices generalizing code acc with
  | nil => simp [decodeVec]
  | cons m ms ih =>
    simp only [decodeVec, List.foldl_cons, List.nil_append]
    rw [ih (code / m) (acc ++ [code % m]), ih (code / m) [code % m]]
    simp [List.append_assoc]

private theorem decodeVec_cons (m : ℕ) (ms : List ℕ) (code : ℕ) :
    decodeVec (m :: ms) code = (code % m) :: decodeVec ms (code / m) := by
  dsimp only [decodeVec]
  simp only [List.foldl_cons, List.nil_append]
  rw [decodeVec_aux ms (code / m) [code % m]]
  rfl

theorem decodeVec_length (radices : List ℕ) (code : ℕ) :
    (decodeVec radices code).length = radices.length := by
  induction radices generalizing code with
  | nil => rfl
  | cons m ms ih => rw [decodeVec_cons, List.length_cons, List.length_cons, ih]

theorem decodeVec_lt {radices : List ℕ} (hpos : ∀ m ∈ radices, 0 < m) (code : ℕ) :
    ∀ r (hr : r < radices.length), (decodeVec radices code).getD r 0 < radices[r] := by
  induction radices generalizing code with
  | nil => intro r hr; simp at hr
  | cons m ms ih =>
    intro r hr
    rw [decodeVec_cons]
    cases r with
    | zero =>
      simp only [List.getD_cons_zero, List.getElem_cons_zero]
      exact Nat.mod_lt code (hpos m (List.mem_cons_self ..))
    | succ r =>
      simp only [List.getD_cons_succ, List.getElem_cons_succ]
      exact ih (fun x hx => hpos x (List.mem_cons_of_mem _ hx)) (code / m) r (by simp at hr; omega)

theorem decodeVec_zero (radices : List ℕ) (r : ℕ) :
    (decodeVec radices 0).getD r 0 = 0 := by
  induction radices generalizing r with
  | nil => simp [decodeVec]
  | cons m ms ih =>
    rw [decodeVec_cons, Nat.zero_mod, Nat.zero_div]
    cases r with
    | zero => rfl
    | succ r => exact ih r

private def encodeVecPure : List ℕ → List ℕ → ℕ
  | [], _ => 0
  | m :: ms, vs => vs.headD 0 + m * encodeVecPure ms vs.tail

private theorem encodeVecPure_lt (radices vals : List ℕ)
    (hpos : ∀ m ∈ radices, 0 < m)
    (hlt : ∀ r (hr : r < radices.length), vals.getD r 0 < radices[r]) :
    encodeVecPure radices vals < radices.prod := by
  induction radices generalizing vals with
  | nil => simp [encodeVecPure]
  | cons m ms ih =>
    simp only [encodeVecPure, List.prod_cons]
    have h0 : vals.headD 0 < m := by
      have := hlt 0 (by simp)
      cases vals <;> simpa using this
    have hrest : encodeVecPure ms vals.tail < ms.prod := by
      refine ih vals.tail (fun x hx => hpos x (List.mem_cons_of_mem _ hx)) fun r hr => ?_
      have := hlt (r + 1) (by simp; omega)
      cases vals with
      | nil => simpa using this
      | cons v vs => simpa using this
    have hmul : m * encodeVecPure ms vals.tail + m ≤ m * ms.prod := by
      calc m * encodeVecPure ms vals.tail + m
          = m * (encodeVecPure ms vals.tail + 1) := by rw [Nat.mul_add, Nat.mul_one]
        _ ≤ m * ms.prod := Nat.mul_le_mul_left m hrest
    omega

private theorem encodeVecPure_decodeVec (radices : List ℕ) (code : ℕ)
    (hpos : ∀ m ∈ radices, 0 < m) (hcode : code < radices.prod) :
    encodeVecPure radices (decodeVec radices code) = code := by
  induction radices generalizing code with
  | nil => simp at hcode; simp [encodeVecPure, hcode]
  | cons m ms ih =>
    rw [decodeVec_cons]
    simp only [encodeVecPure, List.headD_cons, List.tail_cons]
    have hm : 0 < m := hpos m (List.mem_cons_self ..)
    have hdiv : code / m < ms.prod := by
      rw [List.prod_cons] at hcode
      exact Nat.div_lt_of_lt_mul hcode
    rw [ih (code / m) (fun x hx => hpos x (List.mem_cons_of_mem _ hx)) hdiv]
    rw [Nat.add_comm, Nat.div_add_mod]

private theorem decodeVec_encodeVecPure (radices vals : List ℕ)
    (hpos : ∀ m ∈ radices, 0 < m)
    (hlt : ∀ r (hr : r < radices.length), vals.getD r 0 < radices[r]) :
    ∀ r (_ : r < radices.length),
      (decodeVec radices (encodeVecPure radices vals)).getD r 0 = vals.getD r 0 := by
  induction radices generalizing vals with
  | nil => intro r hr; simp at hr
  | cons m ms ih =>
    intro r hr
    rw [decodeVec_cons]
    simp only [encodeVecPure]
    have hm : 0 < m := hpos m (List.mem_cons_self ..)
    have h0 : vals.headD 0 < m := by
      have := hlt 0 (by simp)
      cases vals <;> simpa using this
    have hmod : (vals.headD 0 + m * encodeVecPure ms vals.tail) % m = vals.headD 0 := by
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h0]
    have hdiv : (vals.headD 0 + m * encodeVecPure ms vals.tail) / m =
        encodeVecPure ms vals.tail := by
      rw [Nat.add_mul_div_left _ _ hm, Nat.div_eq_of_lt h0, Nat.zero_add]
    rw [hmod, hdiv]
    cases r with
    | zero => cases vals <;> rfl
    | succ r =>
      have hrest := ih vals.tail (fun x hx => hpos x (List.mem_cons_of_mem _ hx))
        (fun j hj => by
          have := hlt (j + 1) (by simp; omega)
          cases vals <;> simpa using this)
        r (by simp at hr; omega)
      cases vals with
      | nil => simpa using hrest
      | cons v vs => simpa using hrest

private theorem encodeVecCapped_eq_pure {radices vals : List ℕ} {pad : ℕ}
    (hpos : ∀ m ∈ radices, 0 < m)
    (hlt : ∀ r (hr : r < radices.length), vals.getD r 0 < radices[r])
    (hprod : radices.prod ≤ pad) :
    encodeVecCapped radices vals pad = encodeVecPure radices vals := by
  have haux : ∀ (k : ℕ), k ≤ radices.length →
      ((List.range radices.length).reverse.take k).foldl
        (fun acc r => min (acc * radices.getD r 1 + vals.getD r 0) (pad + 1)) 0 =
        encodeVecPure (radices.drop (radices.length - k)) (vals.drop (radices.length - k)) ∧
      encodeVecPure (radices.drop (radices.length - k)) (vals.drop (radices.length - k)) <
        (radices.drop (radices.length - k)).prod := by
    intro k hk
    induction k with
    | zero =>
      simp [encodeVecPure]
    | succ k ih =>
      obtain ⟨hfold, hlt_prev⟩ := ih (by omega)
      have hrev_len : (List.range radices.length).reverse.length = radices.length := by simp
      have hk_lt : k < (List.range radices.length).reverse.length := by omega
      have htake : (List.range radices.length).reverse.take (k + 1) =
          (List.range radices.length).reverse.take k ++
            [(List.range radices.length).reverse[k]'hk_lt] :=
        List.take_succ_eq_append_getElem hk_lt
      have hidx : (List.range radices.length).reverse[k]'hk_lt = radices.length - (k + 1) := by
        rw [List.getElem_reverse]
        simp only [List.length_range, List.getElem_range]
        omega
      set idx := radices.length - (k + 1)
      have hidx_lt : idx < radices.length := by omega
      have hdrop_r : radices.drop idx =
          radices[idx]'hidx_lt :: radices.drop (radices.length - k) := by
        rw [show radices.length - k = idx + 1 by omega]
        exact List.drop_eq_getElem_cons hidx_lt
      have hdrop_v_hd : (vals.drop idx).headD 0 = vals.getD idx 0 := by
        rw [List.getD_eq_getElem?_getD]
        by_cases hv : idx < vals.length
        · rw [List.drop_eq_getElem_cons hv, List.headD_cons, List.getElem?_eq_getElem hv,
            Option.getD_some]
        · rw [List.drop_eq_nil_of_le (by omega), List.getElem?_eq_none (by omega)]
          rfl
      have hdrop_v_tl : (vals.drop idx).tail = vals.drop (radices.length - k) := by
        rw [show radices.length - k = idx + 1 by omega, List.tail_drop]
      have hlt_cur : vals.getD idx 0 < radices[idx]'hidx_lt := hlt idx hidx_lt
      have hprod_drop_le : (radices.drop idx).prod ≤ radices.prod := by
        have hsplit : radices = radices.take idx ++ radices.drop idx :=
          (List.take_append_drop _ _).symm
        conv_rhs => rw [hsplit, List.prod_append]
        have hpos_take : 0 < (radices.take idx).prod :=
          List.prod_pos fun x hx => hpos x (List.mem_of_mem_take hx)
        exact Nat.le_mul_of_pos_left _ hpos_take
      have hnew_lt :
          encodeVecPure (radices.drop idx) (vals.drop idx) < (radices.drop idx).prod := by
        rw [hdrop_r, encodeVecPure, hdrop_v_hd, hdrop_v_tl, List.prod_cons]
        have hmul : radices[idx] * encodeVecPure (radices.drop (radices.length - k))
              (vals.drop (radices.length - k)) + radices[idx] ≤
            radices[idx] * (radices.drop (radices.length - k)).prod := by
          calc _ = radices[idx] * (encodeVecPure (radices.drop (radices.length - k))
                    (vals.drop (radices.length - k)) + 1) := by rw [Nat.mul_add, Nat.mul_one]
            _ ≤ _ := Nat.mul_le_mul_left _ hlt_prev
        omega
      have hget_r : radices.getD idx 1 = radices[idx]'hidx_lt := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx_lt, Option.getD_some]
      rw [htake, List.foldl_append, List.foldl_cons, List.foldl_nil, hfold, hidx, hget_r]
      have heq_step : encodeVecPure (radices.drop (radices.length - k))
            (vals.drop (radices.length - k)) * radices[idx]'hidx_lt + vals.getD idx 0 =
          encodeVecPure (radices.drop idx) (vals.drop idx) := by
        rw [hdrop_r, encodeVecPure, hdrop_v_hd, hdrop_v_tl, Nat.add_comm, Nat.mul_comm]
      rw [heq_step, min_eq_left (by omega)]
      exact ⟨rfl, hnew_lt⟩
  have hfull := (haux radices.length le_rfl).1
  have htake_all : (List.range radices.length).reverse.take radices.length =
      (List.range radices.length).reverse := List.take_of_length_le (by simp)
  simp only [htake_all, Nat.sub_self, List.drop_zero] at hfull
  exact hfull

theorem encodeVecCapped_lt {radices vals : List ℕ} {pad : ℕ}
    (hpos : ∀ m ∈ radices, 0 < m)
    (hlt : ∀ r (hr : r < radices.length), vals.getD r 0 < radices[r])
    (hprod : radices.prod ≤ pad) :
    encodeVecCapped radices vals pad < radices.prod := by
  rw [encodeVecCapped_eq_pure hpos hlt hprod]
  exact encodeVecPure_lt radices vals hpos hlt

theorem encodeVecCapped_decodeVec {radices : List ℕ} {code pad : ℕ}
    (hpos : ∀ m ∈ radices, 0 < m) (hcode : code < radices.prod) (hprod : radices.prod ≤ pad) :
    encodeVecCapped radices (decodeVec radices code) pad = code := by
  rw [encodeVecCapped_eq_pure hpos (decodeVec_lt hpos code) hprod]
  exact encodeVecPure_decodeVec radices code hpos hcode

theorem decodeVec_encodeVecCapped {radices vals : List ℕ} {pad : ℕ}
    (hpos : ∀ m ∈ radices, 0 < m)
    (hlt : ∀ r (hr : r < radices.length), vals.getD r 0 < radices[r])
    (hprod : radices.prod ≤ pad) :
    ∀ r (_ : r < radices.length),
      (decodeVec radices (encodeVecCapped radices vals pad)).getD r 0 = vals.getD r 0 := by
  rw [encodeVecCapped_eq_pure hpos hlt hprod]
  exact decodeVec_encodeVecPure radices vals hpos hlt

private theorem lt_two_pow_bits_length (n : ℕ) : n < 2 ^ n.bits.length := by
  induction n using Nat.strong_induction_on with
  | ind m ih =>
    cases m with
    | zero => simp
    | succ m =>
      rcases Nat.even_or_odd' (m + 1) with ⟨k, hk | hk⟩
      · have hk0 : k ≠ 0 := by omega
        rw [hk, Nat.bit0_bits k hk0, List.length_cons, Nat.pow_succ']
        have := ih k (by omega)
        omega
      · rw [hk, Nat.bit1_bits k, List.length_cons, Nat.pow_succ']
        have := ih k (by omega)
        omega

/-- Product of capacity radices `(B_r + 1)` is bounded by `2 ^ (∑ (B_r.bits.length + 1))`. -/
theorem prod_bounds_le_two_pow (bounds : List ℕ) :
    (bounds.map (· + 1)).prod ≤
      2 ^ (bounds.foldl (fun acc b => acc + b.bits.length + 1) 0) := by
  have haux : ∀ (l : List ℕ) (acc : ℕ),
      2 ^ acc * (l.map (· + 1)).prod ≤
        2 ^ (l.foldl (fun a b => a + b.bits.length + 1) acc) := by
    intro l
    induction l with
    | nil => intro acc; simp
    | cons b l ih =>
      intro acc
      simp only [List.map_cons, List.prod_cons, List.foldl_cons]
      have hb : b + 1 ≤ 2 ^ (b.bits.length + 1) := by
        have hlt := lt_two_pow_bits_length b
        rw [Nat.pow_succ]
        omega
      calc 2 ^ acc * ((b + 1) * (l.map (· + 1)).prod)
          = (2 ^ acc * (b + 1)) * (l.map (· + 1)).prod := (Nat.mul_assoc _ _ _).symm
        _ ≤ (2 ^ acc * 2 ^ (b.bits.length + 1)) * (l.map (· + 1)).prod :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hb)
        _ = 2 ^ (acc + b.bits.length + 1) * (l.map (· + 1)).prod := by
            rw [← Nat.pow_add, Nat.add_assoc]
        _ ≤ 2 ^ (l.foldl (fun a x => a + x.bits.length + 1) (acc + b.bits.length + 1)) :=
            ih (acc + b.bits.length + 1)
  simpa using haux bounds 0

theorem capBounds_eq_map_succ {bounds : List ℕ} {pad : ℕ}
    (hprod : (bounds.map (· + 1)).prod ≤ pad) :
    capBounds bounds pad = bounds.map (· + 1) := by
  dsimp only [capBounds]
  apply List.map_congr_left
  intro b hb
  have hle : b + 1 ≤ (bounds.map (· + 1)).prod := by
    have hmem : b + 1 ∈ bounds.map (· + 1) := List.mem_map_of_mem hb
    have haux : ∀ (l : List ℕ), (∀ x ∈ l, 0 < x) → ∀ x ∈ l, x ≤ l.prod := by
      intro l
      induction l with
      | nil => intro _ _ h; simp at h
      | cons y l ih =>
        intro hp x hx
        simp only [List.prod_cons]
        rcases List.mem_cons.mp hx with rfl | hx
        · exact Nat.le_mul_of_pos_right _
            (List.prod_pos fun z hz => hp z (List.mem_cons_of_mem _ hz))
        · exact le_trans (ih (fun z hz => hp z (List.mem_cons_of_mem _ hz)) x hx)
            (Nat.le_mul_of_pos_left _ (hp y (List.mem_cons_self ..)))
    exact haux _ (fun x hx => by obtain ⟨y, _, rfl⟩ := List.mem_map.mp hx; omega) _ hmem
  exact min_eq_right (by omega)

/-! ### Fresh Bottom Proposition `botAP` -/

/-- Maximum natural number in a list (default `0`). -/
@[expose] def maxNatList (l : List ℕ) : ℕ :=
  l.foldl max 0

theorem maxNatList_eq (l : List ℕ) : maxNatList l = l.foldl max 0 := by rfl

/-- Maximum payload argument in a Polish token list (default `0`). -/
@[expose] def maxTokenAP (toks : List (ℕ × ℕ)) : ℕ :=
  toks.foldl (fun acc t => max acc t.2) 0

theorem maxTokenAP_eq (toks : List (ℕ × ℕ)) :
    maxTokenAP toks = toks.foldl (fun acc t => max acc t.2) 0 := by rfl

/-- Upper bound on all atomic propositions occurring in `inst`. -/
@[expose] def maxAP (inst : BoundedCarefulInstance) : ℕ :=
  let mLbl := inst.labels.foldl (fun acc l => max acc (maxNatList l)) 0
  let mPl := inst.playerObjs.foldl (fun acc φ => max acc (maxTokenAP φ.toTokens)) 0
  let mGl := maxTokenAP inst.globalObj.toTokens
  max mLbl (max mPl mGl)

/-- Fresh atomic proposition strictly larger than every proposition occurring in `inst`, used to
encode the unfolding error sink `⊥`. -/
@[expose] def botAP (inst : BoundedCarefulInstance) : ℕ :=
  maxAP inst + 1

private theorem le_foldl_max {α : Type*} (f : α → ℕ) (l : List α) (init : ℕ) :
    init ≤ l.foldl (fun a x => max a (f x)) init ∧
    ∀ x ∈ l, f x ≤ l.foldl (fun a y => max a (f y)) init := by
  induction l generalizing init with
  | nil => exact ⟨le_rfl, fun _ h => by simp at h⟩
  | cons y l ih =>
    simp only [List.foldl_cons]
    obtain ⟨h1, h2⟩ := ih (max init (f y))
    refine ⟨le_trans (le_max_left _ _) h1, fun x hx => ?_⟩
    rcases List.mem_cons.mp hx with rfl | hx
    · exact le_trans (le_max_right _ _) h1
    · exact h2 x hx

theorem botAP_not_mem_labels (inst : BoundedCarefulInstance) {s : ℕ} (hs : s < inst.labels.length) :
    botAP inst ∉ inst.labels[s] := by
  intro hmem
  have h1 : botAP inst ≤ maxNatList inst.labels[s] :=
    (le_foldl_max id inst.labels[s] 0).2 (botAP inst) hmem
  have h2 : maxNatList inst.labels[s] ≤
      inst.labels.foldl (fun acc l => max acc (maxNatList l)) 0 :=
    (le_foldl_max maxNatList inst.labels 0).2 inst.labels[s] (List.getElem_mem hs)
  have h3 : inst.labels.foldl (fun acc l => max acc (maxNatList l)) 0 ≤ maxAP inst :=
    le_max_left _ _
  dsimp only [botAP] at h1
  omega

/-- Predicate asserting that every atomic proposition appearing in `φ` is strictly below `bound`. -/
def LTLFormula.atomsLt (bound : ℕ) : LTLFormula ℕ → Prop
  | .atom p => p < bound
  | .not φ => φ.atomsLt bound
  | .or φ ψ => φ.atomsLt bound ∧ ψ.atomsLt bound
  | .next φ => φ.atomsLt bound
  | .untl φ ψ => φ.atomsLt bound ∧ ψ.atomsLt bound

private theorem atomsLt_of_maxTokenAP (φ : LTLFormula ℕ) {bound : ℕ}
    (h : maxTokenAP φ.toTokens < bound) : φ.atomsLt bound := by
  have hmem : ∀ p, (0, p) ∈ φ.toTokens → p ≤ maxTokenAP φ.toTokens := fun p hp =>
    (le_foldl_max Prod.snd φ.toTokens 0).2 (0, p) hp
  suffices ∀ ψ : LTLFormula ℕ, (∀ p, (0, p) ∈ ψ.toTokens → p < bound) → ψ.atomsLt bound from
    this φ fun p hp => lt_of_le_of_lt (hmem p hp) h
  intro ψ
  induction ψ with
  | atom p => intro hp; exact hp p (by simp)
  | not ψ ih => intro hp; exact ih fun p h => hp p (by simp [h])
  | next ψ ih => intro hp; exact ih fun p h => hp p (by simp [h])
  | or ψ₁ ψ₂ ih1 ih2 =>
    intro hp
    exact ⟨ih1 fun p h => hp p (by simp [h]), ih2 fun p h => hp p (by simp [h])⟩
  | untl ψ₁ ψ₂ ih1 ih2 =>
    intro hp
    exact ⟨ih1 fun p h => hp p (by simp [h]), ih2 fun p h => hp p (by simp [h])⟩

theorem globalObj_atomsLt_botAP (inst : BoundedCarefulInstance) :
    inst.globalObj.atomsLt (botAP inst) := by
  apply atomsLt_of_maxTokenAP
  have h1 : maxTokenAP inst.globalObj.toTokens ≤ maxAP inst :=
    le_trans (le_max_right _ _) (le_max_right _ _)
  dsimp only [botAP]
  omega

theorem playerObj_atomsLt_botAP (inst : BoundedCarefulInstance) {i : ℕ}
    (hi : i < inst.playerObjs.length) :
    inst.playerObjs[i].atomsLt (botAP inst) := by
  apply atomsLt_of_maxTokenAP
  have h1 : maxTokenAP inst.playerObjs[i].toTokens ≤
      inst.playerObjs.foldl (fun acc φ => max acc (maxTokenAP φ.toTokens)) 0 :=
    (le_foldl_max (fun φ => maxTokenAP φ.toTokens) inst.playerObjs 0).2 _ (List.getElem_mem hi)
  have h2 : inst.playerObjs.foldl (fun acc φ => max acc (maxTokenAP φ.toTokens)) 0 ≤ maxAP inst :=
    le_trans (le_max_left _ _) (le_max_right _ _)
  dsimp only [botAP]
  omega

/-! ### Plain-Table Unfolding Arena `TableArena` -/

/-- Plain-list representation of a finite arena with `uCard` states, initial state `initIdx`,
owner list, adjacency bitmatrix, and proposition label lists. -/
abbrev TableArena : Type :=
  ℕ × ℕ × List ℕ × List (List Bool) × List (List ℕ)

/-- Canonical encoding of `TableArena` (state counts/indices/owners in unary, APs in binary). -/
abbrev encTableArena : TableArena ↪ List Bool :=
  encPair encUnary (encPair encUnary (encPair (encList encUnary)
    (encPair (encList encBits) (encList (encList encNat)))))

/-- Executable edge predicate between states `u, v < uCard` of the unfolded arena `Ĝ`. -/
@[expose] def unfoldEdgeBool (inst : BoundedCarefulInstance) (radices : List ℕ)
    (cCard pad u v : ℕ) : Bool :=
  if u = 0 then v == 0
  else
    let sIdx := (u - 1) / cCard
    let cVec := decodeVec radices ((u - 1) % cCard)
    let edgeRow := inst.edges.getD sIdx []
    let costRow := inst.costs.getD sIdx []
    if v = 0 then
      (List.range inst.edges.length).any fun s' =>
        edgeRow.getD s' false &&
          (List.range inst.bounds.length).any fun r =>
            decide (((cVec.getD r 0 : ℤ) + (costRow.getD s' []).getD r 0) < 0)
    else
      let s' := (v - 1) / cCard
      let c' := (v - 1) % cCard
      edgeRow.getD s' false &&
        ((List.range inst.bounds.length).all fun r =>
          decide (0 ≤ (cVec.getD r 0 : ℤ) + (costRow.getD s' []).getD r 0)) &&
        (c' == encodeVecCapped radices ((List.range inst.bounds.length).map fun r =>
          let nextVal := min ((cVec.getD r 0 : ℤ) + (costRow.getD s' []).getD r 0)
            (inst.bounds.getD r 0 : ℤ)
          min (pad + 1) nextVal.toNat) pad)

theorem unfoldEdgeBool_eq (inst : BoundedCarefulInstance) (radices : List ℕ)
    (cCard pad u v : ℕ) :
    unfoldEdgeBool inst radices cCard pad u v =
      if u = 0 then v == 0
      else
        let sIdx := (u - 1) / cCard
        let cVec := decodeVec radices ((u - 1) % cCard)
        let edgeRow := inst.edges.getD sIdx []
        let costRow := inst.costs.getD sIdx []
        if v = 0 then
          (List.range inst.edges.length).any fun s' =>
            edgeRow.getD s' false &&
              (List.range inst.bounds.length).any fun r =>
                decide (((cVec.getD r 0 : ℤ) + (costRow.getD s' []).getD r 0) < 0)
        else
          let s' := (v - 1) / cCard
          let c' := (v - 1) % cCard
          edgeRow.getD s' false &&
            ((List.range inst.bounds.length).all fun r =>
              decide (0 ≤ (cVec.getD r 0 : ℤ) + (costRow.getD s' []).getD r 0)) &&
            (c' == encodeVecCapped radices ((List.range inst.bounds.length).map fun r =>
              let nextVal := min ((cVec.getD r 0 : ℤ) + (costRow.getD s' []).getD r 0)
                (inst.bounds.getD r 0 : ℤ)
              min (pad + 1) nextVal.toNat) pad) := by rfl

/-- Executable plain-table builder for the finite unfolded arena `Ĝ` guarded by unary `pad`. -/
@[expose] def buildUnfoldingTable (inst : BoundedCarefulInstance) (pad : ℕ) : TableArena :=
  let s := inst.edges.length
  let p := inst.playerObjs.length
  let radices := capBounds inst.bounds pad
  let cCard := radixProd radices pad
  let uCard := if 1 + s * cCard ≤ pad then 1 + s * cCard else 0
  let initIdx := 1 + (min pad inst.initState) * cCard
  let owners := (List.range uCard).map fun u =>
    if u = 0 then 0 else min p (inst.ownerList.getD ((u - 1) / cCard) 0)
  let edges := (List.range uCard).map fun u =>
    (List.range uCard).map fun v => unfoldEdgeBool inst radices cCard pad u v
  let bAP := botAP inst
  let labels := (List.range uCard).map fun u =>
    if u = 0 then [bAP] else inst.labels.getD ((u - 1) / cCard) []
  (uCard, initIdx, owners, edges, labels)

theorem buildUnfoldingTable_eq (inst : BoundedCarefulInstance) (pad : ℕ) :
    buildUnfoldingTable inst pad =
      let s := inst.edges.length
      let p := inst.playerObjs.length
      let radices := capBounds inst.bounds pad
      let cCard := radixProd radices pad
      let uCard := if 1 + s * cCard ≤ pad then 1 + s * cCard else 0
      (uCard, 1 + (min pad inst.initState) * cCard,
        (List.range uCard).map (fun u =>
          if u = 0 then 0 else min p (inst.ownerList.getD ((u - 1) / cCard) 0)),
        (List.range uCard).map (fun u =>
          (List.range uCard).map fun v => unfoldEdgeBool inst radices cCard pad u v),
        (List.range uCard).map (fun u =>
          if u = 0 then [botAP inst] else inst.labels.getD ((u - 1) / cCard) [])) := by rfl

/-- Interpret a `TableArena` as a finite `Arena (Fin U.1) (Fin p) ℕ`. -/
@[expose] def tableToArena (U : TableArena) (p : ℕ) (hinit : U.2.1 < U.1) (hp : 0 < p) :
    Arena (Fin U.1) (Fin p) ℕ where
  owner u :=
    let o := U.2.2.1.getD u.val 0
    if h : o < p then ⟨o, h⟩ else ⟨0, hp⟩
  init := ⟨U.2.1, hinit⟩
  edges u v := (U.2.2.2.1.getD u.val []).getD v.val false = true
  label u := {a | (U.2.2.2.2.getD u.val []).contains a = true}

theorem tableToArena_owner (U : TableArena) (p : ℕ) (hinit : U.2.1 < U.1) (hp : 0 < p)
    (u : Fin U.1) :
    (tableToArena U p hinit hp).owner u =
      if h : U.2.2.1.getD u.val 0 < p then ⟨U.2.2.1.getD u.val 0, h⟩ else ⟨0, hp⟩ := by rfl

theorem tableToArena_edges (U : TableArena) (p : ℕ) (hinit : U.2.1 < U.1) (hp : 0 < p)
    (u v : Fin U.1) :
    (tableToArena U p hinit hp).edges u v ↔
      (U.2.2.2.1.getD u.val []).getD v.val false = true := by rfl

theorem tableToArena_label (U : TableArena) (p : ℕ) (hinit : U.2.1 < U.1) (hp : 0 < p)
    (u : Fin U.1) (a : ℕ) :
    a ∈ (tableToArena U p hinit hp).label u ↔
      (U.2.2.2.2.getD u.val []).contains a = true := by rfl

/-! ### Exact Arena Isomorphism and Nash Equilibrium Transfer -/

/-- Arena isomorphism preserves Nash equilibrium existence with a global objective. -/
theorem exists_nash_congr {S₁ S₂ P AP₁ AP₂ : Type*} [DecidableEq P]
    {G₁ : Arena S₁ P AP₁} {G₂ : Arena S₂ P AP₂}
    (hser₁ : G₁.IsSerial) (hser₂ : G₂.IsSerial)
    (e : S₁ ≃ S₂) (hinit : e G₁.init = G₂.init)
    (hown : ∀ s, G₂.owner (e s) = G₁.owner s)
    (hedge : ∀ s s', G₂.edges (e s) (e s') ↔ G₁.edges s s')
    {obj₁ : P → Arena.Objective S₁} {obj₂ : P → Arena.Objective S₂}
    {glob₁ : Arena.Objective S₁} {glob₂ : Arena.Objective S₂}
    (hobj : ∀ i (π : ℕ → S₁), (fun k => e (π k)) ∈ obj₂ i ↔ π ∈ obj₁ i)
    (hglob : ∀ (π : ℕ → S₁), (fun k => e (π k)) ∈ glob₂ ↔ π ∈ glob₁) :
    (∃ σ : G₁.Profile, G₁.IsNashEquilibrium obj₁ σ ∧ G₁.outcome hser₁ σ ∈ glob₁) ↔
      (∃ σ : G₂.Profile, G₂.IsNashEquilibrium obj₂ σ ∧ G₂.outcome hser₂ σ ∈ glob₂) := by
  have mapPlays : ∀ (π : ℕ → S₁), π ∈ G₁.Plays ↔ (fun k => e (π k)) ∈ G₂.Plays := by
    intro π
    rw [G₁.mem_Plays_iff, G₂.mem_Plays_iff]
    refine and_congr
      ⟨fun h0 => by rw [h0, hinit], fun h0 => e.injective (by rw [h0, ← hinit])⟩ ?_
    exact forall_congr' fun k => (hedge _ _).symm
  have mapHist : ∀ (h : List S₁), h ∈ G₁.Hist ↔ h.map e ∈ G₂.Hist := by
    intro h
    rw [G₁.mem_Hist_iff, G₂.mem_Hist_iff]
    constructor
    · rintro ⟨π, hπ, k, rfl⟩
      refine ⟨fun m => e (π m), (mapPlays π).mp hπ, k, ?_⟩
      apply List.ext_getElem
      · simp
      · intro r _ _; simp [Arena.getElem_prefixOf]
    · rintro ⟨π, hπ, k, hpre⟩
      have hπ1 : (fun m => e.symm (π m)) ∈ G₁.Plays :=
        (mapPlays _).mpr (by simpa [e.apply_symm_apply] using hπ)
      refine ⟨fun m => e.symm (π m), hπ1, k, ?_⟩
      have hmap := congrArg (List.map e.symm) hpre
      simp only [List.map_map, Equiv.symm_comp_self, List.map_id] at hmap
      rw [hmap]
      apply List.ext_getElem
      · simp
      · intro r _ _; simp [Arena.getElem_prefixOf]
  have mapHistOf : ∀ (i : P) (h : List S₁), h ∈ G₁.HistOf i ↔ h.map e ∈ G₂.HistOf i := by
    intro i h
    rw [G₁.mem_HistOf_iff, G₂.mem_HistOf_iff]
    constructor
    · rintro ⟨hh, ho⟩
      refine ⟨(mapHist h).mp hh, ?_⟩
      rw [G₂.histLast_eq_getLast, List.getLast_map, ← G₁.histLast_eq_getLast hh, hown, ho]
    · rintro ⟨hh, ho⟩
      have hh₁ : h ∈ G₁.Hist := (mapHist h).mpr hh
      refine ⟨hh₁, ?_⟩
      rw [G₂.histLast_eq_getLast, List.getLast_map, ← G₁.histLast_eq_getLast hh₁, hown] at ho
      exact ho
  let pushStrat : ∀ {i : P}, G₁.Strategy i → G₂.Strategy i := fun {i} σ =>
    { move := fun h hh =>
        let h1 := h.map e.symm
        have hh1 : h1 ∈ G₁.HistOf i := by
          rw [mapHistOf i h1]
          simpa [h1, List.map_map] using hh
        e (σ.move h1 hh1)
      valid := fun h hh => by
        let h1 := h.map e.symm
        have hh1 : h1 ∈ G₁.HistOf i := by
          rw [mapHistOf i h1]
          simpa [h1, List.map_map] using hh
        have hlast : G₂.histLast (G₂.mem_Hist_of_mem_HistOf hh) =
            e (G₁.histLast (G₁.mem_Hist_of_mem_HistOf hh1)) := by
          rw [G₂.histLast_eq_getLast, G₁.histLast_eq_getLast]
          simp [h1, List.getLast_map]
        rw [hlast, hedge]
        exact σ.valid h1 hh1 }
  let pullStrat : ∀ {i : P}, G₂.Strategy i → G₁.Strategy i := fun {i} σ =>
    { move := fun h hh => e.symm (σ.move (h.map e) ((mapHistOf i h).mp hh))
      valid := fun h hh => by
        have hv := σ.valid (h.map e) ((mapHistOf i h).mp hh)
        rw [G₂.histLast_eq_getLast, List.getLast_map,
          ← G₁.histLast_eq_getLast (G₁.mem_Hist_of_mem_HistOf hh)] at hv
        rw [← hedge, e.apply_symm_apply]
        exact hv }
  have push_out : ∀ (σ : G₁.Profile) (π : ℕ → S₁),
      G₁.IsOutcome σ π → G₂.IsOutcome (fun i => pushStrat (σ i)) (fun k => e (π k)) := by
    intro σ π hπ
    rw [G₂.isOutcome_iff_compatible]
    refine ⟨(mapPlays π).mp hπ.mem_Plays, fun i => (G₂.compatible_iff _ _).mpr
      ⟨(mapPlays π).mp hπ.mem_Plays, fun k hk => ?_⟩⟩
    have hpre : (Arena.prefixOf (fun m => e (π m)) k).map e.symm = Arena.prefixOf π k := by
      apply List.ext_getElem
      · simp
      · intro r _ _; simp [Arena.getElem_prefixOf]
    have hk1 : Arena.prefixOf π k ∈ G₁.HistOf i := by
      rw [mapHistOf i (Arena.prefixOf π k)]
      have : (Arena.prefixOf π k).map e = Arena.prefixOf (fun m => e (π m)) k := by
        apply List.ext_getElem
        · simp
        · intro r _ _; simp [Arena.getElem_prefixOf]
      rwa [this]
    dsimp only [pushStrat]
    have hm : ∀ (a b : List S₁) (_ : a = b) (p1 : a ∈ G₁.HistOf i) (p2 : b ∈ G₁.HistOf i),
        (σ i).move a p1 = (σ i).move b p2 := by rintro _ _ rfl _ _; rfl
    rw [hm _ _ hpre _ hk1, (hπ.compatible i).step k hk1]
  have pull_out : ∀ (σ : G₂.Profile) (π : ℕ → S₂),
      G₂.IsOutcome σ π → G₁.IsOutcome (fun i => pullStrat (σ i)) (fun k => e.symm (π k)) := by
    intro σ π hπ
    have hπ_eq : (fun k => e (e.symm (π k))) = π := funext fun k => e.apply_symm_apply (π k)
    have hpl : (fun k => e.symm (π k)) ∈ G₁.Plays :=
      (mapPlays _).mpr (by rw [hπ_eq]; exact hπ.mem_Plays)
    rw [G₁.isOutcome_iff_compatible]
    refine ⟨hpl, fun i => (G₁.compatible_iff _ _).mpr ⟨hpl, fun k hk => ?_⟩⟩
    have hpre : (Arena.prefixOf (fun m => e.symm (π m)) k).map e = Arena.prefixOf π k := by
      apply List.ext_getElem
      · simp
      · intro r _ _; simp [Arena.getElem_prefixOf]
    have hk2 : Arena.prefixOf π k ∈ G₂.HistOf i := by
      rw [← hpre]; exact (mapHistOf i _).mp hk
    dsimp only [pullStrat]
    have hm : ∀ (a b : List S₂) (_ : a = b) (p1 : a ∈ G₂.HistOf i) (p2 : b ∈ G₂.HistOf i),
        (σ i).move a p1 = (σ i).move b p2 := by rintro _ _ rfl _ _; rfl
    rw [hm _ _ hpre _ hk2, (hπ.compatible i).step k hk2]
  constructor
  · rintro ⟨σ, hne, hglob1⟩
    let σ₂ : G₂.Profile := fun i => pushStrat (σ i)
    have hπ₁ := G₁.isOutcome_outcome hser₁ σ
    have hπ₂ := push_out σ (G₁.outcome hser₁ σ) hπ₁
    have hout₂ : G₂.outcome hser₂ σ₂ = fun k => e (G₁.outcome hser₁ σ k) :=
      (G₂.isOutcome_outcome hser₂ σ₂).unique hπ₂
    refine ⟨σ₂, (G₂.isNashEquilibrium_iff _ _).mpr ⟨_, hπ₂, ?_⟩, ?_⟩
    · intro i τ₂ π₂ hπ₂' hobj₂'
      have hupd : (fun j => pullStrat (G₂.updateProfile σ₂ i τ₂ j)) =
          G₁.updateProfile σ i (pullStrat τ₂) := by
        funext j
        by_cases hji : j = i
        · subst hji; simp
        · simp only [G₂.updateProfile_ne _ hji, G₁.updateProfile_ne _ hji]
          ext h hh
          dsimp only [pullStrat, σ₂, pushStrat]
          have hpre : (h.map e).map e.symm = h := by simp [List.map_map]
          have hm : ∀ (a b : List S₁) (_ : a = b) (p1 : a ∈ G₁.HistOf j) (p2 : b ∈ G₁.HistOf j),
              (σ j).move a p1 = (σ j).move b p2 := by rintro _ _ rfl _ _; rfl
          rw [e.symm_apply_apply, hm _ _ hpre _ hh]
      have hπ₁' : G₁.IsOutcome (G₁.updateProfile σ i (pullStrat τ₂)) (fun k => e.symm (π₂ k)) := by
        rw [← hupd]; exact pull_out _ _ hπ₂'
      have hobj₁' : (fun k => e.symm (π₂ k)) ∈ obj₁ i :=
        (hobj i _).mp (by simpa [e.apply_symm_apply] using hobj₂')
      obtain ⟨π₀, hπ₀_out, hne₀⟩ := (G₁.isNashEquilibrium_iff _ _).mp hne
      have hπ₀_eq : π₀ = G₁.outcome hser₁ σ := hπ₀_out.unique hπ₁
      rw [hobj i, ← hπ₀_eq]
      exact hne₀ i (pullStrat τ₂) _ hπ₁' hobj₁'
    · rw [hout₂, hglob]; exact hglob1
  · rintro ⟨σ, hne, hglob2⟩
    let σ₁ : G₁.Profile := fun i => pullStrat (σ i)
    have hπ₂ := G₂.isOutcome_outcome hser₂ σ
    have hπ₁ := pull_out σ (G₂.outcome hser₂ σ) hπ₂
    have hout₁ : G₁.outcome hser₁ σ₁ = fun k => e.symm (G₂.outcome hser₂ σ k) :=
      (G₁.isOutcome_outcome hser₁ σ₁).unique hπ₁
    refine ⟨σ₁, (G₁.isNashEquilibrium_iff _ _).mpr ⟨_, hπ₁, ?_⟩, ?_⟩
    · intro i τ₁ π₁ hπ₁' hobj₁'
      have hupd : (fun j => pushStrat (G₁.updateProfile σ₁ i τ₁ j)) =
          G₂.updateProfile σ i (pushStrat τ₁) := by
        funext j
        by_cases hji : j = i
        · subst hji; simp
        · simp only [G₁.updateProfile_ne _ hji, G₂.updateProfile_ne _ hji]
          ext h hh
          dsimp only [pushStrat, σ₁, pullStrat]
          have hpre : (h.map e.symm).map e = h := by simp [List.map_map]
          have hm : ∀ (a b : List S₂) (_ : a = b) (p1 : a ∈ G₂.HistOf j) (p2 : b ∈ G₂.HistOf j),
              (σ j).move a p1 = (σ j).move b p2 := by rintro _ _ rfl _ _; rfl
          rw [e.apply_symm_apply, hm _ _ hpre _ hh]
      have hπ₂' : G₂.IsOutcome (G₂.updateProfile σ i (pushStrat τ₁)) (fun k => e (π₁ k)) := by
        rw [← hupd]; exact push_out _ _ hπ₁'
      have hobj₂' : (fun k => e (π₁ k)) ∈ obj₂ i := (hobj i _).mpr hobj₁'
      obtain ⟨π₀, hπ₀_out, hne₀⟩ := (G₂.isNashEquilibrium_iff _ _).mp hne
      have hπ₀_eq : π₀ = G₂.outcome hser₂ σ := hπ₀_out.unique hπ₂
      have hwin₂ : G₂.outcome hser₂ σ ∈ obj₂ i := by rw [← hπ₀_eq]; exact hne₀ i _ _ hπ₂' hobj₂'
      exact (hobj i _).mp (by simpa [e.apply_symm_apply] using hwin₂)
    · rw [hout₁]
      exact (hglob _).mp (by simpa [e.apply_symm_apply] using hglob2)

theorem buildUnfoldingTable_uCard_eq (inst : BoundedCarefulInstance) (hwf : inst.WellFormed)
    (pad : ℕ) (hpad : 1 + inst.numStates * (inst.bounds.map (· + 1)).prod ≤ pad) :
    (buildUnfoldingTable inst pad).1 = 1 + inst.numStates * (inst.bounds.map (· + 1)).prod := by
  have hs : inst.edges.length = inst.numStates := hwf.edges_length
  have hprod_le : (inst.bounds.map (· + 1)).prod ≤ pad := by
    have hns : 0 < inst.numStates := hwf.numStates_pos
    have : (inst.bounds.map (· + 1)).prod ≤ inst.numStates * (inst.bounds.map (· + 1)).prod :=
      Nat.le_mul_of_pos_left _ hns
    omega
  have hcap : capBounds inst.bounds pad = inst.bounds.map (· + 1) := capBounds_eq_map_succ hprod_le
  have hpos : ∀ m ∈ inst.bounds.map (· + 1), 0 < m := fun m hm => by
    obtain ⟨b, _, rfl⟩ := List.mem_map.mp hm; omega
  have hrad : radixProd (capBounds inst.bounds pad) pad = (inst.bounds.map (· + 1)).prod := by
    rw [hcap]; exact radixProd_eq hpos hprod_le
  dsimp only [buildUnfoldingTable]
  rw [hs, hrad]
  simp [hpad]

theorem buildUnfoldingTable_init_lt (inst : BoundedCarefulInstance) (hwf : inst.WellFormed)
    (pad : ℕ) (hpad : 1 + inst.numStates * (inst.bounds.map (· + 1)).prod ≤ pad) :
    (buildUnfoldingTable inst pad).2.1 < (buildUnfoldingTable inst pad).1 := by
  rw [buildUnfoldingTable_uCard_eq inst hwf pad hpad]
  have hns : 0 < inst.numStates := hwf.numStates_pos
  have hprod_pos : 0 < (inst.bounds.map (· + 1)).prod :=
    List.prod_pos fun m hm => by obtain ⟨b, _, rfl⟩ := List.mem_map.mp hm; omega
  have hprod_le : (inst.bounds.map (· + 1)).prod ≤ pad := by
    have := Nat.le_mul_of_pos_left (inst.bounds.map (· + 1)).prod hns; omega
  have hcap : capBounds inst.bounds pad = inst.bounds.map (· + 1) := capBounds_eq_map_succ hprod_le
  have hrad : radixProd (capBounds inst.bounds pad) pad = (inst.bounds.map (· + 1)).prod := by
    rw [hcap]
    exact radixProd_eq (fun m hm => by obtain ⟨b, _, rfl⟩ := List.mem_map.mp hm; omega) hprod_le
  have hinit_lt : inst.initState < inst.numStates := hwf.initState_lt
  have hinit_le_pad : inst.initState ≤ pad := by
    have : inst.numStates ≤ inst.numStates * (inst.bounds.map (· + 1)).prod :=
      Nat.le_mul_of_pos_right _ hprod_pos
    omega
  dsimp only [buildUnfoldingTable]
  rw [hrad, min_eq_right hinit_le_pad]
  have hmul : (inst.initState + 1) * (inst.bounds.map (· + 1)).prod ≤
      inst.numStates * (inst.bounds.map (· + 1)).prod :=
    Nat.mul_le_mul_right _ hinit_lt
  rw [Nat.add_mul, Nat.one_mul] at hmul
  omega

/-- Lift an LTL formula `φ` on `ℕ` to `φ ∧ ¬◇(botAP inst)`. -/
@[expose] def liftBotLTL (inst : BoundedCarefulInstance) (φ : LTLFormula ℕ) : LTLFormula ℕ :=
  φ.and (.not (.eventually (.atom (botAP inst))))

theorem liftBotLTL_eq (inst : BoundedCarefulInstance) (φ : LTLFormula ℕ) :
    liftBotLTL inst φ = φ.and (.not (.eventually (.atom (botAP inst)))) := by rfl

/-- Exact transfer of Proposition 4 (`hasBoundedCarefulSolution_iff_exists_unfolding_nash`) to the
plain-table unfolded arena `tableToArena (buildUnfoldingTable inst pad)`. -/
theorem hasBoundedCarefulSolution_iff_tableArena_nash (inst : BoundedCarefulInstance)
    (hwf : inst.WellFormed) (pad : ℕ)
    (hpad : 1 + inst.numStates * (inst.bounds.map (· + 1)).prod ≤ pad) :
    let U := buildUnfoldingTable inst pad
    let Ua := tableToArena U inst.numPlayers (buildUnfoldingTable_init_lt inst hwf pad hpad)
      hwf.numPlayers_pos
    ∃ hserU : Ua.IsSerial,
      ((inst.toArena hwf).HasBoundedCarefulSolution inst.toCost inst.toBounds
          (inst.toPlayerObj hwf) (inst.toGlobalObj hwf) ↔
        ∃ σ : Ua.Profile,
          Ua.IsNashEquilibrium
            (fun i => (liftBotLTL inst
              (inst.playerObjs[i.val]'(by rw [hwf.playerObjs_length]; exact i.isLt))).objective Ua)
            σ ∧
          Ua.outcome hserU σ ∈ (liftBotLTL inst inst.globalObj).objective Ua) := by
  intro U Ua
  have hns : 0 < inst.numStates := hwf.numStates_pos
  have hp : 0 < inst.numPlayers := hwf.numPlayers_pos
  have hs : inst.edges.length = inst.numStates := hwf.edges_length
  have hpos : ∀ m ∈ inst.bounds.map (· + 1), 0 < m := fun m hm => by
    obtain ⟨b, _, rfl⟩ := List.mem_map.mp hm; omega
  have hprod_pos : 0 < (inst.bounds.map (· + 1)).prod := List.prod_pos hpos
  have hprod_le : (inst.bounds.map (· + 1)).prod ≤ pad := by
    have := Nat.le_mul_of_pos_left (inst.bounds.map (· + 1)).prod hns; omega
  have hcap : capBounds inst.bounds pad = inst.bounds.map (· + 1) := capBounds_eq_map_succ hprod_le
  have hrad_eq : radixProd (capBounds inst.bounds pad) pad = (inst.bounds.map (· + 1)).prod := by
    rw [hcap]; exact radixProd_eq hpos hprod_le
  have huCard : U.1 = 1 + inst.numStates * (inst.bounds.map (· + 1)).prod :=
    buildUnfoldingTable_uCard_eq inst hwf pad hpad
  set cCard := (inst.bounds.map (· + 1)).prod
  let toFun : UnfoldState (Fin inst.numStates) inst.toBounds → Fin U.1 := fun u =>
    match u with
    | Sum.inr () => ⟨0, by omega⟩
    | Sum.inl (s, c) =>
      let cIdx := encodeVecCapped (inst.bounds.map (· + 1))
        ((List.range inst.bounds.length).map fun r =>
          if hr : r < inst.bounds.length then (c ⟨r, hr⟩).val else 0) pad
      ⟨1 + s.val * cCard + cIdx, by
        have hc : cIdx < cCard := encodeVecCapped_lt hpos (fun r hr => by
          have hr' : r < inst.bounds.length := by simpa using hr
          rw [List.getD_eq_getElem?_getD,
            List.getElem?_eq_getElem (by simp only [List.length_map, List.length_range]; exact hr'),
            Option.getD_some, List.getElem_map, List.getElem_range]
          simp only [hr', ↓reduceDIte, List.getElem_map]
          exact lt_of_lt_of_eq (c ⟨r, hr'⟩).isLt
            (congrArg (· + 1) (inst.toBounds_apply ⟨r, hr'⟩))) hprod_le
        have hmul : (s.val + 1) * cCard ≤ inst.numStates * cCard := Nat.mul_le_mul_right _ s.isLt
        rw [Nat.add_mul, Nat.one_mul] at hmul
        omega⟩
  let invFun : Fin U.1 → UnfoldState (Fin inst.numStates) inst.toBounds := fun u =>
    if hu : u.val = 0 then Sum.inr ()
    else
      let sIdx := (u.val - 1) / cCard
      let cIdx := (u.val - 1) % cCard
      let cVec := decodeVec (inst.bounds.map (· + 1)) cIdx
      Sum.inl (⟨sIdx, by
          have hlt : u.val - 1 < inst.numStates * cCard := by have := u.isLt; omega
          exact Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])⟩,
        fun r => ⟨cVec.getD r.val 0, by
          have h := decodeVec_lt hpos cIdx r.val (by simp)
          rw [List.getElem_map] at h
          rwa [inst.toBounds_apply]⟩)
  have hleft : Function.LeftInverse invFun toFun := by
    intro u
    rcases u with ⟨s, c⟩ | ⟨⟩
    · dsimp only [toFun, invFun]
      have hne : 1 + s.val * cCard + encodeVecCapped (inst.bounds.map (· + 1))
          ((List.range inst.bounds.length).map fun r =>
            if hr : r < inst.bounds.length then (c ⟨r, hr⟩).val else 0) pad ≠ 0 := by omega
      simp only [hne, ↓reduceDIte]
      have hvals_lt : ∀ r (hr : r < (inst.bounds.map (· + 1)).length),
          ((List.range inst.bounds.length).map fun r =>
            if hr : r < inst.bounds.length then (c ⟨r, hr⟩).val else 0).getD r 0 <
            (inst.bounds.map (· + 1))[r] := by
        intro r hr
        have hr' : r < inst.bounds.length := by simpa using hr
        rw [List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (by simp only [List.length_map, List.length_range]; exact hr'),
          Option.getD_some, List.getElem_map, List.getElem_range]
        simp only [hr', ↓reduceDIte, List.getElem_map]
        exact lt_of_lt_of_eq (c ⟨r, hr'⟩).isLt (congrArg (· + 1) (inst.toBounds_apply ⟨r, hr'⟩))
      set cCode := encodeVecCapped (inst.bounds.map (· + 1))
        ((List.range inst.bounds.length).map fun r =>
          if hr : r < inst.bounds.length then (c ⟨r, hr⟩).val else 0) pad
      have hc_lt : cCode < cCard := encodeVecCapped_lt hpos hvals_lt hprod_le
      have hsub : 1 + s.val * cCard + cCode - 1 = cCode + cCard * s.val := by
        rw [Nat.mul_comm]; omega
      have hdiv : (1 + s.val * cCard + cCode - 1) / cCard = s.val := by
        rw [hsub, Nat.add_mul_div_left _ _ hprod_pos, Nat.div_eq_of_lt hc_lt, Nat.zero_add]
      have hmod : (1 + s.val * cCard + cCode - 1) % cCard = cCode := by
        rw [hsub, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hc_lt]
      congr 1
      apply Prod.ext
      · exact Fin.ext hdiv
      · funext r
        apply Fin.ext
        dsimp only
        rw [hmod, decodeVec_encodeVecCapped hpos hvals_lt hprod_le r.val (by simp),
          List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp),
          Option.getD_some, List.getElem_map, List.getElem_range]
        simp [r.isLt]
    · simp [toFun, invFun]
  have hright : Function.RightInverse invFun toFun := by
    intro u
    by_cases hu : u.val = 0
    · apply Fin.ext; simp [invFun, toFun, hu]
    · apply Fin.ext
      dsimp only [invFun]
      simp only [hu, ↓reduceDIte, toFun]
      have hvec_eq : ((List.range inst.bounds.length).map fun r =>
          if hr : r < inst.bounds.length then
            (decodeVec (inst.bounds.map (· + 1)) ((u.val - 1) % cCard)).getD r 0
          else 0) = decodeVec (inst.bounds.map (· + 1)) ((u.val - 1) % cCard) := by
        apply List.ext_getElem
        · rw [List.length_map, List.length_range, decodeVec_length, List.length_map]
        · intro r hr1 hr2
          have hr' : r < inst.bounds.length := by simpa using hr1
          rw [List.getElem_map, List.getElem_range]
          simp only [hr', ↓reduceDIte, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hr2,
            Option.getD_some]
      rw [hvec_eq, encodeVecCapped_decodeVec hpos (Nat.mod_lt _ hprod_pos) hprod_le]
      change 1 + ((u.val - 1) / cCard) * cCard + (u.val - 1) % cCard = u.val
      have hdm := Nat.div_add_mod (u.val - 1) cCard
      rw [Nat.mul_comm] at hdm
      omega
  let e : UnfoldState (Fin inst.numStates) inst.toBounds ≃ Fin U.1 :=
    ⟨toFun, invFun, hleft, hright⟩
  let Gu := unfoldingArena (inst.toArena hwf) inst.toCost inst.toBounds ⟨0, hp⟩
  have hinit_e : e Gu.init = Ua.init := by
    apply Fin.ext
    have h0_eq : ((List.range inst.bounds.length).map fun r =>
        if hr : r < inst.bounds.length then (0 : ℕ) else 0) =
        decodeVec (inst.bounds.map (· + 1)) 0 := by
      apply List.ext_getElem
      · rw [List.length_map, List.length_range, decodeVec_length, List.length_map]
      · intro r hr1 hr2
        have hr' : r < inst.bounds.length := by simpa using hr1
        rw [List.getElem_map, List.getElem_range]
        simp only [hr', ↓reduceDIte]
        have hz := decodeVec_zero (inst.bounds.map (· + 1)) r
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hr2, Option.getD_some] at hz
        exact hz.symm
    have hinit_le_pad : inst.initState ≤ pad := by
      have h1 : inst.initState < inst.numStates := hwf.initState_lt
      have h2 : inst.numStates ≤ inst.numStates * cCard := Nat.le_mul_of_pos_right _ hprod_pos
      omega
    have hgu_init : Gu.init = Sum.inl (⟨inst.initState, hwf.initState_lt⟩,
        fun _ => ⟨0, Nat.succ_pos _⟩) := by
      dsimp only [Gu]
      rw [unfoldingArena_init, inst.toArena_init hwf]
    rw [hgu_init]
    have h1 : (e (Sum.inl (⟨inst.initState, hwf.initState_lt⟩,
        fun _ => ⟨0, Nat.succ_pos _⟩))).val =
        1 + inst.initState * cCard + encodeVecCapped (inst.bounds.map (· + 1))
          ((List.range inst.bounds.length).map fun r =>
            if hr : r < inst.bounds.length then (0 : ℕ) else 0) pad := rfl
    have h2 :
        Ua.init.val = 1 + min pad inst.initState * radixProd (capBounds inst.bounds pad) pad := rfl
    rw [h1, h2, h0_eq, encodeVecCapped_decodeVec hpos hprod_pos hprod_le, hrad_eq,
      min_eq_right hinit_le_pad, Nat.add_zero]
  have hget_own_nat : ∀ w : ℕ, w < U.1 → U.2.2.1.getD w 0 =
      if w = 0 then 0 else min inst.numPlayers (inst.ownerList.getD ((w - 1) / cCard) 0) := by
    intro w hw
    have hp_len : inst.playerObjs.length = inst.numPlayers := hwf.playerObjs_length
    dsimp only [U, buildUnfoldingTable] at hw ⊢
    rw [List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by rw [List.length_map, List.length_range]; exact hw),
      Option.getD_some, List.getElem_map, List.getElem_range, hp_len, hrad_eq]
  have hdecode_e : ∀ (s : Fin inst.numStates)
      (c : ∀ r : Fin inst.bounds.length, Fin (inst.toBounds r + 1)),
      (e (Sum.inl (s, c))).val ≠ 0 ∧
      ((e (Sum.inl (s, c))).val - 1) / cCard = s.val ∧
      ∀ r : Fin inst.bounds.length,
        (decodeVec (inst.bounds.map (· + 1)) (((e (Sum.inl (s, c))).val - 1) % cCard)).getD r.val 0
          = (c r).val := by
    intro s c
    have hne : (toFun (Sum.inl (s, c))).val ≠ 0 := by dsimp [toFun]; omega
    have hl := hleft (Sum.inl (s, c))
    dsimp only [invFun] at hl
    simp only [hne, ↓reduceDIte, Sum.inl.injEq, Prod.mk.injEq] at hl
    refine ⟨hne, congrArg Fin.val hl.1, fun r => ?_⟩
    exact congrArg Fin.val (congrFun hl.2 r)
  have hown_e : ∀ u, Ua.owner (e u) = Gu.owner u := by
    intro u
    rcases u with ⟨s, c⟩ | ⟨⟩
    · apply Fin.ext
      obtain ⟨hev, hdiv, _⟩ := hdecode_e s c
      dsimp only [Ua, tableToArena]
      rw [hget_own_nat (e (Sum.inl (s, c))).val (e (Sum.inl (s, c))).isLt]
      simp only [hev, ↓reduceIte, hdiv]
      have hlen := hwf.ownerList_length
      have hown_get : inst.ownerList.getD s.val 0 = inst.ownerList[s.val]'(by omega) := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
      have hown_lt : inst.ownerList.getD s.val 0 < inst.numPlayers := by
        rw [hown_get]; exact hwf.ownerList_lt (List.getElem_mem _)
      simp only [min_eq_right (Nat.le_of_lt hown_lt), hown_lt, ↓reduceDIte]
      dsimp only [Gu]
      rw [unfoldingArena_owner_inl, inst.toArena_owner_val hwf, hown_get]
    · apply Fin.ext
      dsimp only [Ua, tableToArena]
      rw [hget_own_nat (e (Sum.inr ())).val (e (Sum.inr ())).isLt]
      have he0 : (e (Sum.inr ())).val = 0 := rfl
      simp only [he0, ↓reduceIte, hp, ↓reduceDIte]
      dsimp only [Gu]
      rw [unfoldingArena_owner_inr]
  have hget_edge_nat : ∀ a b : ℕ, a < U.1 → b < U.1 →
      ((U.2.2.2.1.getD a []).getD b false = true ↔
        unfoldEdgeBool inst (inst.bounds.map (· + 1)) cCard pad a b = true) := by
    intro a b ha hb
    have hrow : U.2.2.2.1.getD a [] =
        (List.range U.1).map fun v =>
          unfoldEdgeBool inst (capBounds inst.bounds pad)
            (radixProd (capBounds inst.bounds pad) pad) pad a v := by
      dsimp only [U, buildUnfoldingTable] at ha ⊢
      rw [List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by rw [List.length_map, List.length_range]; exact ha),
        Option.getD_some, List.getElem_map, List.getElem_range]
    rw [hrow, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by rw [List.length_map, List.length_range]; exact hb),
      Option.getD_some, List.getElem_map, List.getElem_range, hrad_eq, hcap]
  have hbound_le_cCard : ∀ (r : Fin inst.bounds.length), inst.bounds[r.val] + 1 ≤ cCard := by
    intro r
    have haux : ∀ (l : List ℕ), (∀ x ∈ l, 0 < x) → ∀ x ∈ l, x ≤ l.prod := by
      intro l; induction l with
      | nil => intro _ _ h; simp at h
      | cons y l ih =>
        intro hp' x hx; simp only [List.prod_cons]
        rcases List.mem_cons.mp hx with rfl | hx
        · exact Nat.le_mul_of_pos_right _
            (List.prod_pos fun z hz => hp' z (List.mem_cons_of_mem _ hz))
        · exact le_trans (ih (fun z hz => hp' z (List.mem_cons_of_mem _ hz)) x hx)
            (Nat.le_mul_of_pos_left _ (hp' y (List.mem_cons_self ..)))
    exact haux _ hpos _ (List.mem_map_of_mem (List.getElem_mem r.isLt))
  have hedge_e : ∀ u v, Ua.edges (e u) (e v) ↔ Gu.edges u v := by
    intro u v
    change (U.2.2.2.1.getD (e u).val []).getD (e v).val false = true ↔ Gu.edges u v
    rw [hget_edge_nat (e u).val (e v).val (e u).isLt (e v).isLt]
    dsimp only [Gu]
    rw [unfoldingArena_edges]
    rcases u with ⟨s, c⟩ | ⟨⟩ <;> rcases v with ⟨s', c'⟩ | ⟨⟩
    · obtain ⟨hne_u, hdiv_u, hdec_u⟩ := hdecode_e s c
      obtain ⟨hne_v, hdiv_v, hdec_v⟩ := hdecode_e s' c'
      rw [unfoldingEdges_inl_inl, inst.toArena_edges hwf]
      dsimp only [unfoldEdgeBool]
      simp only [hne_u, hne_v, ↓reduceIte, hdiv_u, hdiv_v, Bool.and_eq_true, List.all_eq_true,
        List.mem_range, decide_eq_true_eq, beq_iff_eq]
      constructor
      · rintro ⟨⟨hedge, hall⟩, hceq⟩
        refine ⟨hedge, fun r => ?_⟩
        rw [inst.toCost_apply]
        have htb : inst.toBounds r = inst.bounds[r.val] := inst.toBounds_apply r
        have hnn := hall r.val r.isLt
        rw [hdec_u r] at hnn
        refine ⟨hnn, ?_⟩
        have hnext_lt : ∀ j (hj : j < (inst.bounds.map (· + 1)).length),
            ((List.range inst.bounds.length).map fun r =>
              min (pad + 1) (min (((decodeVec (inst.bounds.map (· + 1))
                (((e (Sum.inl (s, c))).val - 1) % cCard)).getD r 0 : ℤ) +
                ((inst.costs.getD s.val []).getD s'.val []).getD r 0)
                (inst.bounds.getD r 0 : ℤ)).toNat).getD j 0 < (inst.bounds.map (· + 1))[j] := by
          intro j hj
          have hj' : j < inst.bounds.length := by simpa using hj
          rw [List.getD_eq_getElem?_getD,
            List.getElem?_eq_getElem (by simp only [List.length_map, List.length_range]; exact hj'),
            Option.getD_some, List.getElem_map, List.getElem_range, List.getElem_map]
          have hgetb : inst.bounds.getD j 0 = inst.bounds[j]'hj' := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj', Option.getD_some]
          rw [hgetb]
          have hle_b : (min (((decodeVec (inst.bounds.map (· + 1))
              (((e (Sum.inl (s, c))).val - 1) % cCard)).getD j 0 : ℤ) +
              ((inst.costs.getD s.val []).getD s'.val []).getD j 0)
              (inst.bounds[j]'hj' : ℤ)).toNat ≤ inst.bounds[j]'hj' := by
            have := min_le_right (((decodeVec (inst.bounds.map (· + 1))
              (((e (Sum.inl (s, c))).val - 1) % cCard)).getD j 0 : ℤ) +
              ((inst.costs.getD s.val []).getD s'.val []).getD j 0) (inst.bounds[j]'hj' : ℤ)
            omega
          exact lt_of_le_of_lt (min_le_right _ _) (Nat.lt_succ_of_le hle_b)
        have hdec := decodeVec_encodeVecCapped hpos hnext_lt hprod_le r.val (by simp)
        rw [← hceq, hdec_v r] at hdec
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp),
          Option.getD_some, List.getElem_map, List.getElem_range, hdec_u r] at hdec
        have hgetb : inst.bounds.getD r.val 0 = inst.bounds[r.val] := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem r.isLt, Option.getD_some]
        rw [hgetb] at hdec
        have hbr_le_pad : inst.bounds[r.val] + 1 ≤ pad + 1 := by
          have := hbound_le_cCard r; omega
        have hmin_nn : 0 ≤ min (((c r).val : ℤ) +
            ((inst.costs.getD s.val []).getD s'.val []).getD r.val 0)
            (inst.bounds[r.val] : ℤ) := le_min hnn (Int.natCast_nonneg _)
        have hmin_le : (min (((c r).val : ℤ) +
            ((inst.costs.getD s.val []).getD s'.val []).getD r.val 0)
            (inst.bounds[r.val] : ℤ)).toNat ≤ pad + 1 := by
          have := min_le_right (((c r).val : ℤ) +
            ((inst.costs.getD s.val []).getD s'.val []).getD r.val 0) (inst.bounds[r.val] : ℤ)
          omega
        rw [min_eq_right hmin_le] at hdec
        have hres : ((c' r).val : ℤ) = min (((c r).val : ℤ) +
            ((inst.costs.getD s.val []).getD s'.val []).getD r.val 0)
            (inst.bounds[r.val] : ℤ) := by
          rw [hdec]; exact Int.toNat_of_nonneg hmin_nn
        have htbZ : (inst.toBounds r : ℤ) = (inst.bounds[r.val] : ℤ) := congrArg Nat.cast htb
        omega
      · rintro ⟨hedge, hall⟩
        refine ⟨⟨hedge, fun r hr => ?_⟩, ?_⟩
        · rw [hdec_u ⟨r, hr⟩]
          have h1 := (hall ⟨r, hr⟩).1
          rwa [inst.toCost_apply] at h1
        · have hv_code : ((e (Sum.inl (s', c'))).val - 1) % cCard =
              encodeVecCapped (inst.bounds.map (· + 1))
                ((List.range inst.bounds.length).map fun r =>
                  if hr : r < inst.bounds.length then (c' ⟨r, hr⟩).val else 0) pad := by
            set cCode' := encodeVecCapped (inst.bounds.map (· + 1))
              ((List.range inst.bounds.length).map fun r =>
                if hr : r < inst.bounds.length then (c' ⟨r, hr⟩).val else 0) pad
            have hlt' : cCode' < cCard := encodeVecCapped_lt
              (vals := (List.range inst.bounds.length).map fun r =>
                if hr : r < inst.bounds.length then (c' ⟨r, hr⟩).val else 0)
              hpos (fun r hr => by
              have hr' : r < inst.bounds.length := by simpa using hr
              rw [List.getD_eq_getElem?_getD,
                List.getElem?_eq_getElem (by rw [List.length_map, List.length_range]; exact hr'),
                Option.getD_some, List.getElem_map, List.getElem_range]
              simp only [hr', ↓reduceDIte, List.getElem_map]
              exact lt_of_lt_of_eq (c' ⟨r, hr'⟩).isLt
                (congrArg (· + 1) (inst.toBounds_apply ⟨r, hr'⟩))) hprod_le
            have heval : (e (Sum.inl (s', c'))).val = 1 + s'.val * cCard + cCode' := rfl
            rw [heval]
            have hsub : 1 + s'.val * cCard + cCode' - 1 = cCode' + cCard * s'.val := by
              rw [Nat.mul_comm]; omega
            rw [hsub, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt']
          rw [hv_code]
          congr 1
          apply List.map_congr_left
          intro r hr
          have hr' : r < inst.bounds.length := List.mem_range.mp hr
          simp only [hr', ↓reduceDIte, hdec_u ⟨r, hr'⟩]
          have hgetb : inst.bounds.getD r 0 = inst.bounds[r]'hr' := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hr', Option.getD_some]
          rw [hgetb]
          have hcr := (hall ⟨r, hr'⟩).2
          rw [inst.toCost_apply] at hcr
          have htb : inst.toBounds ⟨r, hr'⟩ = inst.bounds[r]'hr' :=
            inst.toBounds_apply ⟨r, hr'⟩
          have htbZ : (inst.toBounds ⟨r, hr'⟩ : ℤ) = (inst.bounds[r]'hr' : ℤ) :=
            congrArg Nat.cast htb
          have hcr' : ((c' ⟨r, hr'⟩).val : ℤ) =
              min (((c ⟨r, hr'⟩).val : ℤ) +
                ((inst.costs.getD s.val []).getD s'.val []).getD r 0)
                (inst.bounds[r]'hr' : ℤ) := by
            simpa only [htbZ] using hcr
          have hle_pad : (c' ⟨r, hr'⟩).val ≤ pad + 1 := by
            have h1 := lt_of_lt_of_eq (c' ⟨r, hr'⟩).isLt (congrArg (· + 1) htb)
            have h2 : inst.bounds[r]'hr' + 1 ≤ pad := le_trans (hbound_le_cCard ⟨r, hr'⟩) hprod_le
            omega
          rw [← hcr', Int.toNat_natCast, min_eq_right hle_pad]
    · obtain ⟨hne_u, hdiv_u, hdec_u⟩ := hdecode_e s c
      have he0 : (e (Sum.inr ())).val = 0 := rfl
      rw [unfoldingEdges_inl_inr]
      dsimp only [unfoldEdgeBool]
      simp only [hne_u, he0, ↓reduceIte, hdiv_u, hs, List.any_eq_true, List.mem_range,
        Bool.and_eq_true, decide_eq_true_eq]
      constructor
      · rintro ⟨s', hs', hedge, r, hr, hneg⟩
        rw [hdec_u ⟨r, hr⟩] at hneg
        refine ⟨⟨s', hs'⟩, (inst.toArena_edges hwf _ _).mpr hedge, ⟨r, hr⟩, ?_⟩
        rwa [inst.toCost_apply]
      · rintro ⟨s', hedge, r, hneg⟩
        refine ⟨s'.val, s'.isLt, (inst.toArena_edges hwf _ _).mp hedge, r.val, r.isLt, ?_⟩
        rw [hdec_u r]
        rwa [inst.toCost_apply] at hneg
    · obtain ⟨hne_v, _, _⟩ := hdecode_e s' c'
      have he0 : (e (Sum.inr ())).val = 0 := rfl
      dsimp only [unfoldEdgeBool]
      simp only [he0, hne_v, ↓reduceIte, beq_iff_eq, false_iff]
      exact not_unfoldingEdges_inr_inl _ _ _ _ _
    · have he0 : (e (Sum.inr ())).val = 0 := rfl
      dsimp only [unfoldEdgeBool]
      simp only [he0, ↓reduceIte, beq_self_eq_true, true_iff]
      exact unfoldingEdges_inr_inr _ _ _
  have hserG : (inst.toArena hwf).IsSerial := inst.toArena_isSerial hwf
  have hserGu : Gu.IsSerial := unfoldingArena_isSerial _ _ _ _ hserG
  have hserU : Ua.IsSerial := by
    rw [Arena.isSerial_iff]
    intro v
    obtain ⟨w, hw⟩ := hserGu.exists_edge (e.symm v)
    have hev := (hedge_e (e.symm v) w).mpr hw
    rw [e.apply_symm_apply] at hev
    exact ⟨e w, hev⟩
  refine ⟨hserU, ?_⟩
  rw [hasBoundedCarefulSolution_iff_exists_unfolding_nash (inst.toArena hwf) inst.toCost
    inst.toBounds ⟨0, hp⟩ hserG]
  have hlab_nat : ∀ w : ℕ, w < U.1 → U.2.2.2.2.getD w [] =
      if w = 0 then [botAP inst] else inst.labels.getD ((w - 1) / cCard) [] := by
    intro w hw
    dsimp only [U, buildUnfoldingTable] at hw ⊢
    rw [List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by rw [List.length_map, List.length_range]; exact hw),
      Option.getD_some, List.getElem_map, List.getElem_range, hrad_eq]
  have hobj_eq : ∀ (φ : LTLFormula ℕ), φ.atomsLt (botAP inst) →
      ∀ (π : ℕ → UnfoldState (Fin inst.numStates) inst.toBounds),
        (fun k => e (π k)) ∈ (liftBotLTL inst φ).objective Ua ↔
          π ∈ unfoldObj (inst.toArena hwf) (φ.objective (inst.toArena hwf)) := by
    intro φ hφ π
    have hbot_mem : ∀ k, botAP inst ∈ Ua.label (e (π k)) ↔ π k = Sum.inr () := by
      intro k
      dsimp only [Ua, tableToArena, Set.mem_ofPred_eq]
      rw [hlab_nat (e (π k)).val (e (π k)).isLt]
      cases hpk : π k with
      | inr u =>
        have he0 : (e (Sum.inr ())).val = 0 := rfl
        simp [he0]
      | inl p =>
        rcases p with ⟨s, c⟩
        obtain ⟨hne, hdiv, _⟩ := hdecode_e s c
        simp only [hne, ↓reduceIte, hdiv, List.contains_iff_mem, reduceCtorEq, iff_false]
        have hlen := hwf.labels_length
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
        exact botAP_not_mem_labels inst (s := s.val) (by omega)
    have hbot_ev :
        ¬ LTLFormula.eval Ua.label (fun k => e (π k)) (.eventually (.atom (botAP inst))) ↔
        avoidBot π := by
      rw [LTLFormula.eval_eventually, avoidBot_iff]
      simp only [LTLFormula.eval_atom, LTLFormula.shift_apply, Nat.add_zero, hbot_mem, not_exists]
    rw [LTLFormula.mem_objective_iff, mem_unfoldObj_iff]
    simp only [liftBotLTL, LTLFormula.eval_and, LTLFormula.eval_not, hbot_ev,
      LTLFormula.mem_objective_iff, and_comm]
    refine and_congr_right fun havoid => ?_
    have hlab_agree : ∀ (a : ℕ), a < botAP inst → ∀ k,
        (a ∈ Ua.label (e (π k))) ↔
          (a ∈ (inst.toArena hwf).label (unfoldProjState (inst.toArena hwf).init (π k))) := by
      intro a _ k
      cases hpk : π k with
      | inr u => exact ((avoidBot_iff π).mp havoid k hpk).elim
      | inl p =>
        rcases p with ⟨s, c⟩
        obtain ⟨hne, hdiv, _⟩ := hdecode_e s c
        rw [unfoldProjState_inl, inst.toArena_label hwf]
        dsimp only [Ua, tableToArena, Set.mem_ofPred_eq]
        rw [hlab_nat (e (Sum.inl (s, c))).val (e (Sum.inl (s, c))).isLt]
        simp only [hne, ↓reduceIte, hdiv, List.contains_iff_mem]
    suffices ∀ (ψ : LTLFormula ℕ), ψ.atomsLt (botAP inst) → ∀ i,
        LTLFormula.eval Ua.label (LTLFormula.shift (fun k => e (π k)) i) ψ ↔
        LTLFormula.eval (inst.toArena hwf).label
          (LTLFormula.shift (fun k => unfoldProjState (inst.toArena hwf).init (π k)) i) ψ by
      simpa using this φ hφ 0
    intro ψ
    induction ψ with
    | atom a =>
      intro ha i; simp only [LTLFormula.eval_atom, LTLFormula.shift_apply]; exact hlab_agree a ha i
    | not ψ ih => intro h i; simp only [LTLFormula.eval_not]; exact not_congr (ih h i)
    | next ψ ih =>
      intro h i; simp only [LTLFormula.eval_next, LTLFormula.shift_shift]; exact ih h (i + 1)
    | or ψ₁ ψ₂ ih1 ih2 =>
      intro h i; simp only [LTLFormula.eval_or]; exact or_congr (ih1 h.1 i) (ih2 h.2 i)
    | untl ψ₁ ψ₂ ih1 ih2 =>
      intro h i
      simp only [LTLFormula.eval_untl, LTLFormula.shift_shift]
      exact exists_congr fun j =>
        and_congr (ih2 h.2 (i + j)) (forall₂_congr fun m _ => ih1 h.1 (i + m))
  exact exists_nash_congr hserGu hserU e hinit_e hown_e hedge_e
    (fun i π => by
      rw [inst.toPlayerObj_eq hwf i]
      exact hobj_eq _
        (playerObj_atomsLt_botAP inst (by rw [hwf.playerObjs_length]; exact i.isLt)) π)
    (fun π => by
      rw [inst.toGlobalObj_eq hwf]
      exact hobj_eq _ (globalObj_atomsLt_botAP inst) π)

end Papers.arxiv_2207_09707
