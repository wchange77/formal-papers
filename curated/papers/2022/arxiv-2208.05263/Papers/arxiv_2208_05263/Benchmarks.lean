module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shidong Zhang, Zhengchun Zhou, Guolong Cui,
   Xiaohu Tang, Pingzhi Fan, "Enhanced Low-Redundancy Restricted Array for Direction of Arrival
   Estimation", arXiv:2208.05263 (v1), https://arxiv.org/abs/2208.05263. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_05263.SignalModel
public import Papers.arxiv_2208_05263.Comparisons

import Mathlib.Tactic

/-!
# Numerical Benchmark Verification (Section IV Tables III and IV)

Formalizes the deterministic Section IV benchmark positions, co-array weight triples, strict
mutual-coupling leakage orderings, Table III numerical bounds, and sensor-count monotonicity
properties under `simCouplingProfile` (`B = 100`, `c_1 = 0.3 e^{j\pi/3}`) from Shidong Zhang,
Zhengchun Zhou, Guolong Cui, Xiaohu Tang, and Pingzhi Fan, "Enhanced Low-Redundancy Restricted
Array for Direction of Arrival Estimation" (`arXiv:2208.05263v1`).

## Main declarations

- `Papers.arxiv_2208_05263.modZero_and_prior4r_18`, `modZero_and_prior4r_23`,
  `modZero_and_prior4r_36`: `(r, k)` parameter specializations at `N = 18, 23, 36`.
- `Papers.arxiv_2208_05263.positionsOfSpacings_*` and `*SensorMap{18,23,36}`: explicit sensor
  location lists (including all six 23-sensor arrays in Table IV) and injective `Fin N → ℤ` maps.
- `Papers.arxiv_2208_05263.weights_benchmark_18`, `weights_benchmark_23`,
  `weights_benchmark_36`: exact `(\omega(1), \omega(2), \omega(3))` weight triples matching
  Table III at `N = 18, 23, 36`.
- `Papers.arxiv_2208_05263.couplingLeakage_strict_chain_18`, `couplingLeakage_strict_chain_23`,
  `couplingLeakage_strict_chain_36`, `couplingLeakage_new4rType1_lt_competitors_18`,
  `couplingLeakage_new4rType1_lt_competitors_23`, `couplingLeakage_new4rType1_lt_competitors_36`,
  `couplingLeakage_4r_decreases_with_sensors`, and `couplingLeakage_table3_bounds`: strict
  `couplingLeakage` orderings across the benchmark arrays at `N = 18, 23, 36`, strict decrease of
  `couplingLeakage` across `N = 18, 23, 36` for `(4r)`-Type-93, `(4r)`-Type-10, and New
  `(4r)`-Type 1, and numerical error bounds matching all 17 Table III `L_c` entries.

## Source correspondence

- Section IV-A, lines 1158–1200 and Table III (`\label{table:weightandcoupling}`, `N = 18, 23, 36`):
  `weights_benchmark_18`, `weights_benchmark_23`, `weights_benchmark_36`,
  `couplingLeakage_strict_chain_18`, `couplingLeakage_strict_chain_23`,
  `couplingLeakage_strict_chain_36`, `couplingLeakage_new4rType1_lt_competitors_18`,
  `couplingLeakage_new4rType1_lt_competitors_23`, `couplingLeakage_new4rType1_lt_competitors_36`,
  `couplingLeakage_4r_decreases_with_sensors`, `couplingLeakage_table3_bounds`.
- Section IV-B, lines 1528–1560 and Table IV (`\label{table:sensor position}`, `N = 23`):
  `positionsOfSpacings_sna_23`, `positionsOfSpacings_misc_23`,
  `positionsOfSpacings_linebarger4r3_3_5`, `positionsOfSpacings_linebarger4r_4_neg1`,
  `positionsOfSpacings_dong4r_4_neg1`, `positionsOfSpacings_new4rType1_4_neg1`,
  `sna23SensorMap`, `misc23SensorMap`, `linebarger4r3SensorMap23`, `linebarger4rSensorMap23`,
  `dong4rSensorMap23`, `new4rType1SensorMap23`.

## Formalization Notes

None (note that compiled Table I defines `SNA` only when `\lfloor N / 2 \rfloor` is odd, covering
`N = 18` and `N = 23`, while the 36-sensor SNA column in Table III uses an external even-`m` rule).
-/

public section
namespace Papers.arxiv_2208_05263

/-! ### Parameter Specializations and Indexed Sensor Map Helpers -/
private lemma modZero_and_prior4r_of (N r : ℕ) (k : ℤ) (hk1 : -2 ≤ k := by decide)
    (hk2 : k ≤ 2 := by decide) (heq : 6 * (r : ℤ) + k = (N : ℤ) := by decide) :
    modZeroR N = r ∧ modZeroK N = k ∧ prior4rR N = r ∧ prior4rK N = k := by
  have h1 := six_mul_modZeroR_add_modZeroK N; have h2 := six_mul_prior4rR_add_prior4rK N
  obtain ⟨_, _⟩ := modZeroK_bounds N; obtain ⟨_, _⟩ := prior4rK_bounds N
  exact ⟨by omega, by omega, by omega, by omega⟩
/-- At `N = 18`, `(modZeroR 18, modZeroK 18) = (prior4rR 18, prior4rK 18) = (3, 0)`. -/
theorem modZero_and_prior4r_18 :
    modZeroR 18 = 3 ∧ modZeroK 18 = 0 ∧ prior4rR 18 = 3 ∧ prior4rK 18 = 0 :=
  modZero_and_prior4r_of 18 3 0
/-- At `N = 23`, `(modZeroR 23, modZeroK 23) = (prior4rR 23, prior4rK 23) = (4, -1)`. -/
theorem modZero_and_prior4r_23 :
    modZeroR 23 = 4 ∧ modZeroK 23 = -1 ∧ prior4rR 23 = 4 ∧ prior4rK 23 = -1 :=
  modZero_and_prior4r_of 23 4 (-1)
/-- At `N = 36`, `(modZeroR 36, modZeroK 36) = (prior4rR 36, prior4rK 36) = (6, 0)`. -/
theorem modZero_and_prior4r_36 :
    modZeroR 36 = 6 ∧ modZeroK 36 = 0 ∧ prior4rR 36 = 6 ∧ prior4rK 36 = 0 :=
  modZero_and_prior4r_of 36 6 0

private def isSortedNat : List ℕ → Bool
  | [] => true
  | [_] => true
  | x :: y :: ys => decide (x < y) && isSortedNat (y :: ys)
private lemma pairwise_lt_of_isSortedNat : ∀ {L : List ℕ}, isSortedNat L = true → L.Pairwise (· < ·)
  | [], _ => List.Pairwise.nil
  | [_], _ => List.pairwise_singleton _ _
  | x :: y :: ys, h => by
    simp only [isSortedNat, Bool.and_eq_true, decide_eq_true_eq] at h
    have hrec := pairwise_lt_of_isSortedNat h.2
    refine List.pairwise_cons.mpr ⟨fun z hz ↦ ?_, hrec⟩
    rcases List.mem_cons.mp hz with rfl | hmem
    · exact h.1
    · exact lt_trans h.1 ((List.pairwise_cons.mp hrec).1 z hmem)

private lemma injective_and_image_getD {N : ℕ} {D : List ℤ} (L : List ℕ)
    (h : positionsOfSpacings D = L.map Int.ofNat) (hL : L.length = N := by rfl)
    (hsort : isSortedNat L = true := by rfl) :
    Function.Injective (fun i : Fin N ↦ (positionsOfSpacings D)[i.1]?.getD 0) ∧
      Finset.image (fun i : Fin N ↦ (positionsOfSpacings D)[i.1]?.getD 0) Finset.univ =
        sensorFinset D := by
  have hlen : (positionsOfSpacings D).length = N := by rw [h, List.length_map, hL]
  have heq : ∀ i : Fin N,
      (positionsOfSpacings D)[i.1]?.getD 0 = (positionsOfSpacings D)[i.1]'(hlen ▸ i.2) :=
    fun i ↦ by rw [List.getElem?_eq_getElem (hlen ▸ i.2)]; rfl
  have hnodup : (positionsOfSpacings D).Nodup := by
    rw [h]
    exact List.Nodup.map Int.ofNat_injective ((pairwise_lt_of_isSortedNat hsort).imp ne_of_lt)
  refine ⟨fun i j hij ↦ Fin.ext (hnodup.getElem_inj_iff.mp (by rwa [← heq i, ← heq j])), ?_⟩
  ext x; rw [sensorFinset_def, List.mem_toFinset, Finset.mem_image]
  simp only [Finset.mem_univ, true_and, List.mem_iff_getElem]
  exact ⟨fun ⟨i, hx⟩ ↦ ⟨i.1, hlen ▸ i.2, by rwa [← heq i]⟩,
    fun ⟨k, hk, hx⟩ ↦ ⟨⟨k, hlen ▸ hk⟩, by rw [heq ⟨k, hlen ▸ hk⟩]; exact hx⟩⟩

/-! ### 18-Sensor Benchmark Positions and Sensor Maps -/
private def sna18Nat := [(0 : ℕ), 2, 4, 6, 8, 11, 13, 15, 17, 19, 29, 39, 49, 59, 69, 79, 88, 89]
private def misc18Nat := [(0 : ℕ), 1, 8, 18, 28, 38, 48, 58, 68, 78, 88, 90, 92, 94, 97, 99, 101,
  103]
private def lb4r3Nat18 := [(0 : ℕ), 1, 2, 8, 14, 20, 31, 42, 53, 64, 75, 86, 97, 102, 107, 110,
  111, 112]
private def lb4rNat18 := [(0 : ℕ), 1, 3, 5, 7, 14, 21, 33, 45, 57, 69, 81, 93, 98, 103, 104, 106,
  108]
private def dong4rNat18 := [(0 : ℕ), 1, 2, 4, 5, 10, 15, 27, 39, 51, 63, 75, 87, 94, 96, 103, 105,
  107]
private def new4r1Nat18 := [(0 : ℕ), 1, 3, 6, 11, 16, 21, 33, 45, 57, 69, 81, 88, 95, 97, 102, 104,
  106]

/-- Exact 18-element sensor position list of `snaSpacings 18`. -/
theorem positionsOfSpacings_sna_18 : positionsOfSpacings (snaSpacings 18) = [0, 2, 4, 6, 8, 11,
    13, 15, 17, 19, 29, 39, 49, 59, 69, 79, 88, 89] := by
  simp [positionsOfSpacings_def, snaSpacings_def]
/-- Exact 18-element sensor position list of `miscSpacings 18`. -/
theorem positionsOfSpacings_misc_18 : positionsOfSpacings (miscSpacings 18) = [0, 1, 8, 18, 28,
    38, 48, 58, 68, 78, 88, 90, 92, 94, 97, 99, 101, 103] := by
  simp [positionsOfSpacings_def, miscSpacings_def]
/-- Exact 18-element sensor position list of `linebarger4r3Spacings 2 6`. -/
theorem positionsOfSpacings_linebarger4r3_2_6 : positionsOfSpacings (linebarger4r3Spacings 2 6) =
    [0, 1, 2, 8, 14, 20, 31, 42, 53, 64, 75, 86, 97, 102, 107, 110, 111, 112] := by
  simp [positionsOfSpacings_def, linebarger4r3Spacings_def]
/-- Exact 18-element sensor position list of `linebarger4rSpacings 3 0`. -/
theorem positionsOfSpacings_linebarger4r_3_0 : positionsOfSpacings (linebarger4rSpacings 3 0) =
    [0, 1, 3, 5, 7, 14, 21, 33, 45, 57, 69, 81, 93, 98, 103, 104, 106, 108] := by
  simp [positionsOfSpacings_def, linebarger4rSpacings_def]
/-- Exact 18-element sensor position list of `dong4rSpacings 3 0`. -/
theorem positionsOfSpacings_dong4r_3_0 : positionsOfSpacings (dong4rSpacings 3 0) =
    [0, 1, 2, 4, 5, 10, 15, 27, 39, 51, 63, 75, 87, 94, 96, 103, 105, 107] := by
  simp [positionsOfSpacings_def, dong4rSpacings_def]

/-- Indexed sensor position map `Fin 18 → ℤ` for the 18-sensor SNA benchmark array. -/
def sna18SensorMap (i : Fin 18) : ℤ := (positionsOfSpacings (snaSpacings 18))[i.1]?.getD 0
@[simp, grind =] theorem sna18SensorMap_apply (i : Fin 18) :
    sna18SensorMap i = (positionsOfSpacings (snaSpacings 18))[i.1]?.getD 0 := by rfl
/-- `sna18SensorMap` enumerates `sensorFinset (snaSpacings 18)` injectively. -/
theorem injective_and_image_sna18SensorMap : Function.Injective sna18SensorMap ∧
    Finset.image sna18SensorMap Finset.univ = sensorFinset (snaSpacings 18) :=
  injective_and_image_getD sna18Nat positionsOfSpacings_sna_18
/-- Indexed sensor position map `Fin 18 → ℤ` for the 18-sensor MISC benchmark array. -/
def misc18SensorMap (i : Fin 18) : ℤ := (positionsOfSpacings (miscSpacings 18))[i.1]?.getD 0
@[simp, grind =] theorem misc18SensorMap_apply (i : Fin 18) :
    misc18SensorMap i = (positionsOfSpacings (miscSpacings 18))[i.1]?.getD 0 := by rfl
/-- `misc18SensorMap` enumerates `sensorFinset (miscSpacings 18)` injectively. -/
theorem injective_and_image_misc18SensorMap : Function.Injective misc18SensorMap ∧
    Finset.image misc18SensorMap Finset.univ = sensorFinset (miscSpacings 18) :=
  injective_and_image_getD misc18Nat positionsOfSpacings_misc_18
/-- Indexed sensor position map `Fin 18 → ℤ` for 18-sensor `(4r+3)`-Type-93 (`r = 2, k = 6`). -/
def linebarger4r3SensorMap18 (i : Fin 18) : ℤ :=
  (positionsOfSpacings (linebarger4r3Spacings 2 6))[i.1]?.getD 0
@[simp, grind =] theorem linebarger4r3SensorMap18_apply (i : Fin 18) :
    linebarger4r3SensorMap18 i =
      (positionsOfSpacings (linebarger4r3Spacings 2 6))[i.1]?.getD 0 := by rfl
/-- `linebarger4r3SensorMap18` enumerates `sensorFinset (linebarger4r3Spacings 2 6)` injectively. -/
theorem injective_and_image_linebarger4r3SensorMap18 :
    Function.Injective linebarger4r3SensorMap18 ∧ Finset.image linebarger4r3SensorMap18 Finset.univ
      = sensorFinset (linebarger4r3Spacings 2 6) :=
  injective_and_image_getD lb4r3Nat18 positionsOfSpacings_linebarger4r3_2_6
/-- Indexed sensor position map `Fin 18 → ℤ` for 18-sensor `(4r)`-Type-93 (`r = 3, k = 0`). -/
def linebarger4rSensorMap18 (i : Fin 18) : ℤ :=
  (positionsOfSpacings (linebarger4rSpacings 3 0))[i.1]?.getD 0
@[simp, grind =] theorem linebarger4rSensorMap18_apply (i : Fin 18) :
    linebarger4rSensorMap18 i =
      (positionsOfSpacings (linebarger4rSpacings 3 0))[i.1]?.getD 0 := by rfl
/-- `linebarger4rSensorMap18` enumerates `sensorFinset (linebarger4rSpacings 3 0)` injectively. -/
theorem injective_and_image_linebarger4rSensorMap18 : Function.Injective linebarger4rSensorMap18 ∧
    Finset.image linebarger4rSensorMap18 Finset.univ = sensorFinset (linebarger4rSpacings 3 0) :=
  injective_and_image_getD lb4rNat18 positionsOfSpacings_linebarger4r_3_0
/-- Indexed sensor position map `Fin 18 → ℤ` for 18-sensor `(4r)`-Type-10 (`r = 3, k = 0`). -/
def dong4rSensorMap18 (i : Fin 18) : ℤ :=
  (positionsOfSpacings (dong4rSpacings 3 0))[i.1]?.getD 0
@[simp, grind =] theorem dong4rSensorMap18_apply (i : Fin 18) :
    dong4rSensorMap18 i = (positionsOfSpacings (dong4rSpacings 3 0))[i.1]?.getD 0 := by rfl
/-- `dong4rSensorMap18` enumerates `sensorFinset (dong4rSpacings 3 0)` injectively. -/
theorem injective_and_image_dong4rSensorMap18 : Function.Injective dong4rSensorMap18 ∧
    Finset.image dong4rSensorMap18 Finset.univ = sensorFinset (dong4rSpacings 3 0) :=
  injective_and_image_getD dong4rNat18 positionsOfSpacings_dong4r_3_0
/-- Indexed sensor position map `Fin 18 → ℤ` for 18-sensor New `(4r)`-Type 1 (`r = 3, k = 0`). -/
def new4rType1SensorMap18 (i : Fin 18) : ℤ :=
  (positionsOfSpacings (new4rType1Spacings 3 0))[i.1]?.getD 0
@[simp, grind =] theorem new4rType1SensorMap18_apply (i : Fin 18) :
    new4rType1SensorMap18 i =
      (positionsOfSpacings (new4rType1Spacings 3 0))[i.1]?.getD 0 := by rfl
/-- `new4rType1SensorMap18` enumerates `sensorFinset (new4rType1Spacings 3 0)` injectively. -/
theorem injective_and_image_new4rType1SensorMap18 : Function.Injective new4rType1SensorMap18 ∧
    Finset.image new4rType1SensorMap18 Finset.univ = sensorFinset (new4rType1Spacings 3 0) :=
  injective_and_image_getD new4r1Nat18 positionsOfSpacings_new4rType1_three_zero

/-! ### 23-Sensor Benchmark Positions (Table IV) and Sensor Maps -/
private def sna23Nat := [(0 : ℕ), 2, 4, 6, 8, 10, 13, 15, 17, 19, 21, 23, 35, 47, 59, 71, 83, 95,
  107, 119, 131, 142, 143]
private def misc23Nat := [(0 : ℕ), 1, 10, 22, 34, 46, 58, 70, 82, 94, 106, 118, 130, 142, 144, 146,
  148, 150, 153, 155, 157, 159, 161]
private def lb4r3Nat23 := [(0 : ℕ), 1, 2, 3, 11, 19, 27, 35, 50, 65, 80, 95, 110, 125, 140, 155,
  162, 169, 176, 180, 181, 182, 183]
private def lb4rNat23 := [(0 : ℕ), 1, 3, 5, 7, 9, 18, 27, 36, 52, 68, 84, 100, 116, 132, 148, 155,
  162, 169, 170, 172, 174, 176]
private def dong4rNat23 := [(0 : ℕ), 1, 2, 4, 6, 7, 14, 21, 28, 44, 60, 76, 92, 108, 124, 140, 149,
  158, 160, 169, 171, 173, 175]
private def new4r1Nat23 := [(0 : ℕ), 1, 3, 5, 8, 15, 22, 29, 36, 52, 68, 84, 100, 116, 132, 141,
  150, 159, 161, 168, 170, 172, 174]

/-- Exact 23-element sensor position list of `snaSpacings 23` (Table IV, row 1). -/
theorem positionsOfSpacings_sna_23 : positionsOfSpacings (snaSpacings 23) = [0, 2, 4, 6, 8, 10,
    13, 15, 17, 19, 21, 23, 35, 47, 59, 71, 83, 95, 107, 119, 131, 142, 143] := by
  simp [positionsOfSpacings_def, snaSpacings_def]
/-- Exact 23-element sensor position list of `miscSpacings 23` (Table IV, row 2). -/
theorem positionsOfSpacings_misc_23 : positionsOfSpacings (miscSpacings 23) = [0, 1, 10, 22, 34,
    46, 58, 70, 82, 94, 106, 118, 130, 142, 144, 146, 148, 150, 153, 155, 157, 159, 161] := by
  simp [positionsOfSpacings_def, miscSpacings_def]
/-- Exact 23-element sensor position list of `linebarger4r3Spacings 3 5` (Table IV, row 3). -/
theorem positionsOfSpacings_linebarger4r3_3_5 : positionsOfSpacings (linebarger4r3Spacings 3 5) =
    [0, 1, 2, 3, 11, 19, 27, 35, 50, 65, 80, 95, 110, 125, 140, 155, 162, 169, 176, 180, 181, 182,
      183] := by simp [positionsOfSpacings_def, linebarger4r3Spacings_def]
/-- Exact 23-element sensor position list of `linebarger4rSpacings 4 (-1)` (Table IV, row 4). -/
theorem positionsOfSpacings_linebarger4r_4_neg1 :
    positionsOfSpacings (linebarger4rSpacings 4 (-1)) = [0, 1, 3, 5, 7, 9, 18, 27, 36, 52, 68, 84,
      100, 116, 132, 148, 155, 162, 169, 170, 172, 174, 176] := by
  simp [positionsOfSpacings_def, linebarger4rSpacings_def]
/-- Exact 23-element sensor position list of `dong4rSpacings 4 (-1)` (Table IV, row 5). -/
theorem positionsOfSpacings_dong4r_4_neg1 : positionsOfSpacings (dong4rSpacings 4 (-1)) = [0, 1,
    2, 4, 6, 7, 14, 21, 28, 44, 60, 76, 92, 108, 124, 140, 149, 158, 160, 169, 171, 173, 175] := by
  simp [positionsOfSpacings_def, dong4rSpacings_def]
/-- Exact 23-element sensor position list of `new4rType1Spacings 4 (-1)` (Table IV, row 6). -/
theorem positionsOfSpacings_new4rType1_4_neg1 : positionsOfSpacings (new4rType1Spacings 4 (-1)) =
    [0, 1, 3, 5, 8, 15, 22, 29, 36, 52, 68, 84, 100, 116, 132, 141, 150, 159, 161, 168, 170, 172,
      174] := by simp [positionsOfSpacings_def, new4rType1Spacings_def]

/-- Indexed sensor position map `Fin 23 → ℤ` for the 23-sensor SNA benchmark array. -/
def sna23SensorMap (i : Fin 23) : ℤ := (positionsOfSpacings (snaSpacings 23))[i.1]?.getD 0
@[simp, grind =] theorem sna23SensorMap_apply (i : Fin 23) :
    sna23SensorMap i = (positionsOfSpacings (snaSpacings 23))[i.1]?.getD 0 := by rfl
/-- `sna23SensorMap` enumerates `sensorFinset (snaSpacings 23)` injectively. -/
theorem injective_and_image_sna23SensorMap : Function.Injective sna23SensorMap ∧
    Finset.image sna23SensorMap Finset.univ = sensorFinset (snaSpacings 23) :=
  injective_and_image_getD sna23Nat positionsOfSpacings_sna_23
/-- Indexed sensor position map `Fin 23 → ℤ` for the 23-sensor MISC benchmark array. -/
def misc23SensorMap (i : Fin 23) : ℤ := (positionsOfSpacings (miscSpacings 23))[i.1]?.getD 0
@[simp, grind =] theorem misc23SensorMap_apply (i : Fin 23) :
    misc23SensorMap i = (positionsOfSpacings (miscSpacings 23))[i.1]?.getD 0 := by rfl
/-- `misc23SensorMap` enumerates `sensorFinset (miscSpacings 23)` injectively. -/
theorem injective_and_image_misc23SensorMap : Function.Injective misc23SensorMap ∧
    Finset.image misc23SensorMap Finset.univ = sensorFinset (miscSpacings 23) :=
  injective_and_image_getD misc23Nat positionsOfSpacings_misc_23
/-- Indexed sensor position map `Fin 23 → ℤ` for 23-sensor `(4r+3)`-Type-93 (`r = 3, k = 5`). -/
def linebarger4r3SensorMap23 (i : Fin 23) : ℤ :=
  (positionsOfSpacings (linebarger4r3Spacings 3 5))[i.1]?.getD 0
@[simp, grind =] theorem linebarger4r3SensorMap23_apply (i : Fin 23) :
    linebarger4r3SensorMap23 i =
      (positionsOfSpacings (linebarger4r3Spacings 3 5))[i.1]?.getD 0 := by rfl
/-- `linebarger4r3SensorMap23` enumerates `sensorFinset (linebarger4r3Spacings 3 5)` injectively. -/
theorem injective_and_image_linebarger4r3SensorMap23 :
    Function.Injective linebarger4r3SensorMap23 ∧ Finset.image linebarger4r3SensorMap23 Finset.univ
      = sensorFinset (linebarger4r3Spacings 3 5) :=
  injective_and_image_getD lb4r3Nat23 positionsOfSpacings_linebarger4r3_3_5
/-- Indexed sensor position map `Fin 23 → ℤ` for 23-sensor `(4r)`-Type-93 (`r = 4, k = -1`). -/
def linebarger4rSensorMap23 (i : Fin 23) : ℤ :=
  (positionsOfSpacings (linebarger4rSpacings 4 (-1)))[i.1]?.getD 0
@[simp, grind =] theorem linebarger4rSensorMap23_apply (i : Fin 23) :
    linebarger4rSensorMap23 i =
      (positionsOfSpacings (linebarger4rSpacings 4 (-1)))[i.1]?.getD 0 := by rfl
/-- `linebarger4rSensorMap23` enumerates `sensorFinset` of `linebarger4rSpacings 4 (-1)`
injectively. -/
theorem injective_and_image_linebarger4rSensorMap23 : Function.Injective linebarger4rSensorMap23 ∧
    Finset.image linebarger4rSensorMap23 Finset.univ =
      sensorFinset (linebarger4rSpacings 4 (-1)) :=
  injective_and_image_getD lb4rNat23 positionsOfSpacings_linebarger4r_4_neg1
/-- Indexed sensor position map `Fin 23 → ℤ` for 23-sensor `(4r)`-Type-10 (`r = 4, k = -1`). -/
def dong4rSensorMap23 (i : Fin 23) : ℤ :=
  (positionsOfSpacings (dong4rSpacings 4 (-1)))[i.1]?.getD 0
@[simp, grind =] theorem dong4rSensorMap23_apply (i : Fin 23) :
    dong4rSensorMap23 i = (positionsOfSpacings (dong4rSpacings 4 (-1)))[i.1]?.getD 0 := by rfl
/-- `dong4rSensorMap23` enumerates `sensorFinset (dong4rSpacings 4 (-1))` injectively. -/
theorem injective_and_image_dong4rSensorMap23 : Function.Injective dong4rSensorMap23 ∧
    Finset.image dong4rSensorMap23 Finset.univ = sensorFinset (dong4rSpacings 4 (-1)) :=
  injective_and_image_getD dong4rNat23 positionsOfSpacings_dong4r_4_neg1
/-- Indexed sensor position map `Fin 23 → ℤ` for 23-sensor New `(4r)`-Type 1 (`r = 4, k = -1`). -/
def new4rType1SensorMap23 (i : Fin 23) : ℤ :=
  (positionsOfSpacings (new4rType1Spacings 4 (-1)))[i.1]?.getD 0
@[simp, grind =] theorem new4rType1SensorMap23_apply (i : Fin 23) :
    new4rType1SensorMap23 i =
      (positionsOfSpacings (new4rType1Spacings 4 (-1)))[i.1]?.getD 0 := by rfl
/-- `new4rType1SensorMap23` enumerates `sensorFinset (new4rType1Spacings 4 (-1))` injectively. -/
theorem injective_and_image_new4rType1SensorMap23 : Function.Injective new4rType1SensorMap23 ∧
    Finset.image new4rType1SensorMap23 Finset.univ = sensorFinset (new4rType1Spacings 4 (-1)) :=
  injective_and_image_getD new4r1Nat23 positionsOfSpacings_new4rType1_4_neg1

/-! ### 36-Sensor Benchmark Positions and Sensor Maps -/
private def misc36Nat := [(0 : ℕ), 1, 18, 38, 58, 78, 98, 118, 138, 158, 178, 198, 218, 238, 258,
  278, 298, 318, 338, 340, 342, 344, 346, 348, 350, 352, 354, 357, 359, 361, 363, 365, 367, 369,
  371, 373]
private def lb4r3Nat36 := [(0 : ℕ), 1, 2, 3, 4, 5, 17, 29, 41, 53, 65, 77, 100, 123, 146, 169, 192,
  215, 238, 261, 284, 307, 330, 353, 376, 387, 398, 409, 420, 431, 437, 438, 439, 440, 441, 442]
private def lb4rNat36 := [(0 : ℕ), 1, 3, 5, 7, 9, 11, 13, 26, 39, 52, 65, 78, 102, 126, 150, 174,
  198, 222, 246, 270, 294, 318, 342, 366, 377, 388, 399, 410, 421, 422, 424, 426, 428, 430, 432]
private def dong4rNat36 := [(0 : ℕ), 1, 2, 4, 6, 8, 10, 11, 22, 33, 44, 55, 66, 90, 114, 138, 162,
  186, 210, 234, 258, 282, 306, 330, 354, 367, 380, 393, 406, 408, 421, 423, 425, 427, 429, 431]
private def new4r1Nat36 := [(0 : ℕ), 1, 3, 5, 7, 9, 12, 23, 34, 45, 56, 67, 78, 102, 126, 150, 174,
  198, 222, 246, 270, 294, 318, 342, 355, 368, 381, 394, 407, 409, 420, 422, 424, 426, 428, 430]

/-- Exact 36-element sensor position list of `miscSpacings 36`. -/
theorem positionsOfSpacings_misc_36 : positionsOfSpacings (miscSpacings 36) = [0, 1, 18, 38, 58,
    78, 98, 118, 138, 158, 178, 198, 218, 238, 258, 278, 298, 318, 338, 340, 342, 344, 346, 348,
    350, 352, 354, 357, 359, 361, 363, 365, 367, 369, 371, 373] := by
  simp [positionsOfSpacings_def, miscSpacings_def]
/-- Exact 36-element sensor position list of `linebarger4r3Spacings 5 6`. -/
theorem positionsOfSpacings_linebarger4r3_5_6 :
    positionsOfSpacings (linebarger4r3Spacings 5 6) = [0, 1, 2, 3, 4, 5, 17, 29, 41, 53, 65, 77,
      100, 123, 146, 169, 192, 215, 238, 261, 284, 307, 330, 353, 376, 387, 398, 409, 420, 431,
      437, 438, 439, 440, 441, 442] := by simp [positionsOfSpacings_def, linebarger4r3Spacings_def]
/-- Exact 36-element sensor position list of `linebarger4rSpacings 6 0`. -/
theorem positionsOfSpacings_linebarger4r_6_0 : positionsOfSpacings (linebarger4rSpacings 6 0) =
    [0, 1, 3, 5, 7, 9, 11, 13, 26, 39, 52, 65, 78, 102, 126, 150, 174, 198, 222, 246, 270, 294,
      318, 342, 366, 377, 388, 399, 410, 421, 422, 424, 426, 428, 430, 432] := by
  simp [positionsOfSpacings_def, linebarger4rSpacings_def]
/-- Exact 36-element sensor position list of `dong4rSpacings 6 0`. -/
theorem positionsOfSpacings_dong4r_6_0 : positionsOfSpacings (dong4rSpacings 6 0) = [0, 1, 2, 4,
    6, 8, 10, 11, 22, 33, 44, 55, 66, 90, 114, 138, 162, 186, 210, 234, 258, 282, 306, 330, 354,
    367, 380, 393, 406, 408, 421, 423, 425, 427, 429, 431] := by
  simp [positionsOfSpacings_def, dong4rSpacings_def]
/-- Exact 36-element sensor position list of `new4rType1Spacings 6 0`. -/
theorem positionsOfSpacings_new4rType1_6_0 :
    positionsOfSpacings (new4rType1Spacings 6 0) = [0, 1, 3, 5, 7, 9, 12, 23, 34, 45, 56, 67, 78,
      102, 126, 150, 174, 198, 222, 246, 270, 294, 318, 342, 355, 368, 381, 394, 407, 409, 420,
      422, 424, 426, 428, 430] := by simp [positionsOfSpacings_def, new4rType1Spacings_def]

/-- Indexed sensor position map `Fin 36 → ℤ` for the 36-sensor MISC benchmark array. -/
def misc36SensorMap (i : Fin 36) : ℤ := (positionsOfSpacings (miscSpacings 36))[i.1]?.getD 0
@[simp, grind =] theorem misc36SensorMap_apply (i : Fin 36) :
    misc36SensorMap i = (positionsOfSpacings (miscSpacings 36))[i.1]?.getD 0 := by rfl
/-- `misc36SensorMap` enumerates `sensorFinset (miscSpacings 36)` injectively. -/
theorem injective_and_image_misc36SensorMap : Function.Injective misc36SensorMap ∧
    Finset.image misc36SensorMap Finset.univ = sensorFinset (miscSpacings 36) :=
  injective_and_image_getD misc36Nat positionsOfSpacings_misc_36
/-- Indexed sensor position map `Fin 36 → ℤ` for 36-sensor `(4r+3)`-Type-93 (`r = 5, k = 6`). -/
def linebarger4r3SensorMap36 (i : Fin 36) : ℤ :=
  (positionsOfSpacings (linebarger4r3Spacings 5 6))[i.1]?.getD 0
@[simp, grind =] theorem linebarger4r3SensorMap36_apply (i : Fin 36) :
    linebarger4r3SensorMap36 i =
      (positionsOfSpacings (linebarger4r3Spacings 5 6))[i.1]?.getD 0 := by rfl
/-- `linebarger4r3SensorMap36` enumerates `sensorFinset (linebarger4r3Spacings 5 6)` injectively. -/
theorem injective_and_image_linebarger4r3SensorMap36 :
    Function.Injective linebarger4r3SensorMap36 ∧ Finset.image linebarger4r3SensorMap36 Finset.univ
      = sensorFinset (linebarger4r3Spacings 5 6) :=
  injective_and_image_getD lb4r3Nat36 positionsOfSpacings_linebarger4r3_5_6
/-- Indexed sensor position map `Fin 36 → ℤ` for 36-sensor `(4r)`-Type-93 (`r = 6, k = 0`). -/
def linebarger4rSensorMap36 (i : Fin 36) : ℤ :=
  (positionsOfSpacings (linebarger4rSpacings 6 0))[i.1]?.getD 0
@[simp, grind =] theorem linebarger4rSensorMap36_apply (i : Fin 36) :
    linebarger4rSensorMap36 i =
      (positionsOfSpacings (linebarger4rSpacings 6 0))[i.1]?.getD 0 := by rfl
/-- `linebarger4rSensorMap36` enumerates `sensorFinset (linebarger4rSpacings 6 0)` injectively. -/
theorem injective_and_image_linebarger4rSensorMap36 : Function.Injective linebarger4rSensorMap36 ∧
    Finset.image linebarger4rSensorMap36 Finset.univ = sensorFinset (linebarger4rSpacings 6 0) :=
  injective_and_image_getD lb4rNat36 positionsOfSpacings_linebarger4r_6_0
/-- Indexed sensor position map `Fin 36 → ℤ` for 36-sensor `(4r)`-Type-10 (`r = 6, k = 0`). -/
def dong4rSensorMap36 (i : Fin 36) : ℤ :=
  (positionsOfSpacings (dong4rSpacings 6 0))[i.1]?.getD 0
@[simp, grind =] theorem dong4rSensorMap36_apply (i : Fin 36) :
    dong4rSensorMap36 i = (positionsOfSpacings (dong4rSpacings 6 0))[i.1]?.getD 0 := by rfl
/-- `dong4rSensorMap36` enumerates `sensorFinset (dong4rSpacings 6 0)` injectively. -/
theorem injective_and_image_dong4rSensorMap36 : Function.Injective dong4rSensorMap36 ∧
    Finset.image dong4rSensorMap36 Finset.univ = sensorFinset (dong4rSpacings 6 0) :=
  injective_and_image_getD dong4rNat36 positionsOfSpacings_dong4r_6_0
/-- Indexed sensor position map `Fin 36 → ℤ` for 36-sensor New `(4r)`-Type 1 (`r = 6, k = 0`). -/
def new4rType1SensorMap36 (i : Fin 36) : ℤ :=
  (positionsOfSpacings (new4rType1Spacings 6 0))[i.1]?.getD 0
@[simp, grind =] theorem new4rType1SensorMap36_apply (i : Fin 36) :
    new4rType1SensorMap36 i =
      (positionsOfSpacings (new4rType1Spacings 6 0))[i.1]?.getD 0 := by rfl
/-- `new4rType1SensorMap36` enumerates `sensorFinset (new4rType1Spacings 6 0)` injectively. -/
theorem injective_and_image_new4rType1SensorMap36 : Function.Injective new4rType1SensorMap36 ∧
    Finset.image new4rType1SensorMap36 Finset.univ = sensorFinset (new4rType1Spacings 6 0) :=
  injective_and_image_getD new4r1Nat36 positionsOfSpacings_new4rType1_6_0

/-! ### Table III Co-Array Weight Triples (`N = 18, 23, 36`) -/
private lemma triple_of_conj {S : Finset ℤ} {a b c : ℕ}
    (h : weight S 1 = a ∧ weight S 2 = b ∧ weight S 3 = c) :
    (weight S 1, weight S 2, weight S 3) = (a, b, c) := by rw [h.1, h.2.1, h.2.2]

/-- Exact Table III co-array weight triples `(\omega(1), \omega(2), \omega(3))` for all six
18-sensor benchmark arrays. -/
theorem weights_benchmark_18 :
    let w (D : List ℤ) :=
      (weight (sensorFinset D) 1, weight (sensorFinset D) 2, weight (sensorFinset D) 3)
    w (linebarger4r3Spacings 2 6) = (4, 2, 1) ∧ w (linebarger4rSpacings 3 0) = (2, 5, 2) ∧
      w (dong4rSpacings 3 0) = (3, 5, 2) ∧ w (snaSpacings 18) = (1, 8, 1) ∧
      w (miscSpacings 18) = (1, 6, 1) ∧ w (new4rType1Spacings 3 0) = (1, 4, 2) := by
  refine ⟨?_, triple_of_conj (weight_linebarger4r (r := 3) (by decide) 0),
    triple_of_conj (weight_dong4r (r := 3) (by decide) 0),
    triple_of_conj (weight_sna (N := 18) (by decide) (by decide)),
    triple_of_conj (weight_misc (N := 18) (by decide)),
    triple_of_conj (weight_new4rType1 (r := 3) (k := 0) (by decide))⟩
  have hpos : ∀ x ∈ linebarger4r3Spacings 2 6, 1 ≤ x :=
    fun _ ↦ one_le_of_mem_linebarger4r3Spacings
  dsimp only
  rw [weight_sensorFinset_one hpos, weight_sensorFinset_two hpos, weight_sensorFinset_three hpos]
  simp [linebarger4r3Spacings_def]
/-- Exact Table III co-array weight triples `(\omega(1), \omega(2), \omega(3))` for all six
23-sensor benchmark arrays. -/
theorem weights_benchmark_23 :
    let w (D : List ℤ) :=
      (weight (sensorFinset D) 1, weight (sensorFinset D) 2, weight (sensorFinset D) 3)
    w (linebarger4r3Spacings 3 5) = (6, 4, 2) ∧ w (linebarger4rSpacings 4 (-1)) = (2, 7, 2) ∧
      w (dong4rSpacings 4 (-1)) = (3, 7, 2) ∧ w (snaSpacings 23) = (1, 10, 1) ∧
      w (miscSpacings 23) = (1, 8, 1) ∧ w (new4rType1Spacings 4 (-1)) = (1, 6, 2) :=
  ⟨triple_of_conj (weight_linebarger4r3 (r := 3) (by decide) 5),
    triple_of_conj (weight_linebarger4r (r := 4) (by decide) (-1)),
    triple_of_conj (weight_dong4r (r := 4) (by decide) (-1)),
    triple_of_conj (weight_sna (N := 23) (by decide) (by decide)),
    triple_of_conj (weight_misc (N := 23) (by decide)),
    triple_of_conj (weight_new4rType1 (r := 4) (k := -1) (by decide))⟩
/-- Exact Table III co-array weight triples `(\omega(1), \omega(2), \omega(3))` for all five
compiled-formula 36-sensor benchmark arrays. -/
theorem weights_benchmark_36 :
    let w (D : List ℤ) :=
      (weight (sensorFinset D) 1, weight (sensorFinset D) 2, weight (sensorFinset D) 3)
    w (linebarger4r3Spacings 5 6) = (10, 8, 6) ∧ w (linebarger4rSpacings 6 0) = (2, 11, 2) ∧
      w (dong4rSpacings 6 0) = (3, 11, 2) ∧ w (miscSpacings 36) = (1, 16, 1) ∧
      w (new4rType1Spacings 6 0) = (1, 10, 2) :=
  ⟨triple_of_conj (weight_linebarger4r3 (r := 5) (by decide) 6),
    triple_of_conj (weight_linebarger4r (r := 6) (by decide) 0),
    triple_of_conj (weight_dong4r (r := 6) (by decide) 0),
    triple_of_conj (weight_misc (N := 36) (by decide)),
    triple_of_conj (weight_new4rType1 (r := 6) (k := 0) (by decide))⟩

/-! ### Mutual Coupling Leakage Bounds and Strict Orderings (Table III) -/

private noncomputable def rowInvSq (x : ℕ) : List ℕ → ℝ
  | [] => 0
  | y :: ys => (if y - x ≤ 100 then (1 : ℝ) / ((y - x : ℕ) : ℝ) ^ 2 else 0) + rowInvSq x ys
private noncomputable def listPairInvSq : List ℕ → ℝ
  | [] => 0
  | x :: xs => rowInvSq x xs + listPairInvSq xs
private def rowLo (M x : ℕ) : List ℕ → ℕ
  | [] => 0
  | y :: ys => (if y - x ≤ 100 then M / ((y - x) * (y - x)) else 0) + rowLo M x ys
private def listPairLo (M : ℕ) : List ℕ → ℕ
  | [] => 0
  | x :: xs => rowLo M x xs + listPairLo M xs
private def rowHi (M x : ℕ) : List ℕ → ℕ
  | [] => 0
  | y :: ys =>
    (if y - x ≤ 100 then (M + (y - x) * (y - x) - 1) / ((y - x) * (y - x)) else 0) + rowHi M x ys
private def listPairHi (M : ℕ) : List ℕ → ℕ
  | [] => 0
  | x :: xs => rowHi M x xs + listPairHi M xs

private lemma sum_row_simCouplingProfile_eq {x : ℕ} :
    ∀ {xs : List ℕ}, (∀ y ∈ xs, x < y) → xs.Pairwise (· < ·) →
      ∑ d ∈ Finset.Icc (1 : ℕ) 100,
        (if (x : ℤ) + (d : ℤ) ∈ (xs.map Int.ofNat).toFinset then ‖simCouplingProfile d‖ ^ 2
          else 0) = (9 / 100 : ℝ) * rowInvSq x xs
  | [], _, _ => by simp [rowInvSq]
  | y :: ys, hx, hxs => by
    obtain ⟨hy_ys, hys⟩ := List.pairwise_cons.mp hxs
    have hxy : x < y := hx y List.mem_cons_self
    have hx_ys : ∀ z ∈ ys, x < z := fun z hz ↦ hx z (List.mem_cons_of_mem y hz)
    have hsplit : ∀ d ∈ Finset.Icc (1 : ℕ) 100,
        (if (x : ℤ) + (d : ℤ) ∈ ((y :: ys).map Int.ofNat).toFinset then ‖simCouplingProfile d‖ ^ 2
          else 0) = (if d = y - x then ‖simCouplingProfile d‖ ^ 2 else 0) +
          (if (x : ℤ) + (d : ℤ) ∈ (ys.map Int.ofNat).toFinset then ‖simCouplingProfile d‖ ^ 2
            else 0) := fun d _ ↦ by
      simp only [List.map_cons, Int.ofNat_eq_natCast, List.toFinset_cons, Finset.mem_insert,
        List.mem_toFinset, List.mem_map]
      have heq_iff : (x : ℤ) + (d : ℤ) = (y : ℤ) ↔ d = y - x := by omega
      by_cases hd : d = y - x
      · have hnot : ¬ ∃ z ∈ ys, (z : ℤ) = (x : ℤ) + (d : ℤ) := by
          rintro ⟨z, hz, _⟩; have := hy_ys z hz; omega
        rw [ite_eq_left_iff.mpr fun h ↦ absurd (Or.inl (heq_iff.mpr hd)) h,
          ite_eq_left_iff.mpr fun h ↦ absurd hd h,
          ite_eq_right_iff.mpr fun h ↦ absurd h hnot, add_zero]
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hd, zero_add]
        congr 1; exact propext ⟨fun h ↦ h.resolve_left (mt heq_iff.mp hd), Or.inr⟩
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib,
      Finset.sum_ite_eq' (Finset.Icc (1 : ℕ) 100) (y - x),
      sum_row_simCouplingProfile_eq hx_ys hys, rowInvSq, mul_add]
    congr 1; have hpos : 1 ≤ y - x := by omega
    by_cases hle : y - x ≤ 100
    · simp only [Finset.mem_Icc, hpos, hle, and_self, ↓reduceIte,
        norm_sq_simCouplingProfile hpos hle]; ring
    · simp [Finset.mem_Icc, hle]

private lemma sum_weight_simCouplingProfile_eq :
    ∀ {L : List ℕ}, L.Pairwise (· < ·) →
      ∑ d ∈ Finset.Icc (1 : ℕ) 100,
        (weight (L.map Int.ofNat).toFinset (d : ℤ) : ℝ) * ‖simCouplingProfile d‖ ^ 2 =
          (9 / 100 : ℝ) * listPairInvSq L
  | [], _ => by simp [listPairInvSq, weight_def]
  | x :: xs, hL => by
    obtain ⟨hx, hxs⟩ := List.pairwise_cons.mp hL
    have hlt : ∀ z ∈ (xs.map Int.ofNat).toFinset, (x : ℤ) < z := by
      intro z hz; rw [List.mem_toFinset, List.mem_map] at hz
      obtain ⟨y, hy, rfl⟩ := hz; exact Int.ofNat_lt.mpr (hx y hy)
    have hcongr : ∀ d ∈ Finset.Icc (1 : ℕ) 100,
        (weight ((x :: xs).map Int.ofNat).toFinset (d : ℤ) : ℝ) * ‖simCouplingProfile d‖ ^ 2 =
          (if (x : ℤ) + (d : ℤ) ∈ (xs.map Int.ofNat).toFinset then ‖simCouplingProfile d‖ ^ 2
            else 0) +
          (weight (xs.map Int.ofNat).toFinset (d : ℤ) : ℝ) * ‖simCouplingProfile d‖ ^ 2 := by
      intro d hd; have hd1 : (0 : ℤ) < (d : ℤ) := Nat.cast_pos.mpr (Finset.mem_Icc.mp hd).1
      simp only [List.map_cons, Int.ofNat_eq_natCast, List.toFinset_cons,
        weight_insert_of_lt hd1 hlt, Nat.cast_add, add_mul]; congr 1; split_ifs <;> simp
    rw [Finset.sum_congr rfl hcongr, Finset.sum_add_distrib, sum_row_simCouplingProfile_eq hx hxs,
      sum_weight_simCouplingProfile_eq hxs, listPairInvSq, mul_add]

private lemma rowLo_le_and_le_rowHi {M x : ℕ} (hM : 0 < M) :
    ∀ {xs : List ℕ}, (∀ y ∈ xs, x < y) →
      (rowLo M x xs : ℝ) / (M : ℝ) ≤ rowInvSq x xs ∧ rowInvSq x xs ≤ (rowHi M x xs : ℝ) / (M : ℝ)
  | [], _ => by simp [rowLo, rowHi, rowInvSq]
  | y :: ys, hx => by
    have hxy : x < y := hx y List.mem_cons_self
    obtain ⟨ih1, ih2⟩ := rowLo_le_and_le_rowHi hM (fun z hz ↦ hx z (List.mem_cons_of_mem y hz))
    simp only [rowLo, rowHi, rowInvSq, Nat.cast_add, add_div]
    have hMR : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
    set q : ℕ := (y - x) * (y - x)
    have hq : 0 < q := Nat.mul_pos (by omega) (by omega)
    have hqR : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
    have hq_sq : (q : ℝ) = ((y - x : ℕ) : ℝ) ^ 2 := by simp [q, sq]
    by_cases hle : y - x ≤ 100
    · simp only [hle, ↓reduceIte, ← hq_sq]
      have hdiv := Nat.div_add_mod (M + q - 1) q; have hmod := Nat.mod_lt (M + q - 1) hq
      have hhi_nat : M ≤ q * ((M + q - 1) / q) := by omega
      have hloR : ((M / q : ℕ) : ℝ) / (M : ℝ) ≤ 1 / (q : ℝ) := by
        rw [div_le_div_iff₀ hMR hqR, one_mul]; exact_mod_cast Nat.div_mul_le_self M q
      have hhiR : 1 / (q : ℝ) ≤ (((M + q - 1) / q : ℕ) : ℝ) / (M : ℝ) := by
        rw [div_le_div_iff₀ hqR hMR, one_mul]
        exact_mod_cast (by simpa [mul_comm] using hhi_nat : M ≤ ((M + q - 1) / q) * q)
      exact ⟨by linarith, by linarith⟩
    · simp only [hle, ↓reduceIte, Nat.cast_zero, zero_div, zero_add]; exact ⟨ih1, ih2⟩

private lemma listPairLo_le_and_le_listPairHi {M : ℕ} (hM : 0 < M) :
    ∀ {L : List ℕ}, L.Pairwise (· < ·) →
      (listPairLo M L : ℝ) / (M : ℝ) ≤ listPairInvSq L ∧
        listPairInvSq L ≤ (listPairHi M L : ℝ) / (M : ℝ)
  | [], _ => by simp [listPairLo, listPairHi, listPairInvSq]
  | x :: xs, hL => by
    obtain ⟨hx, hxs⟩ := List.pairwise_cons.mp hL
    obtain ⟨_, _⟩ := rowLo_le_and_le_rowHi hM hx
    obtain ⟨_, _⟩ := listPairLo_le_and_le_listPairHi hM hxs
    simp only [listPairLo, listPairHi, listPairInvSq, Nat.cast_add, add_div]
    exact ⟨by linarith, by linarith⟩
private lemma rowInvSq_nonneg (x : ℕ) : ∀ xs : List ℕ, 0 ≤ rowInvSq x xs
  | [] => by simp [rowInvSq]
  | _ :: ys => by
    simp only [rowInvSq]; refine add_nonneg ?_ (rowInvSq_nonneg x ys); split_ifs <;> positivity
private lemma listPairInvSq_nonneg : ∀ L : List ℕ, 0 ≤ listPairInvSq L
  | [] => by simp [listPairInvSq]
  | x :: xs => add_nonneg (rowInvSq_nonneg x xs) (listPairInvSq_nonneg xs)
private noncomputable abbrev simLC {N : ℕ} (s : Fin N → ℤ) : ℝ :=
  couplingLeakage (couplingMatrix s 100 simCouplingProfile)
private noncomputable def seqLeakage (N : ℕ) (L : List ℕ) : ℝ :=
  Real.sqrt ((9 / 50 : ℝ) * listPairInvSq L) /
    Real.sqrt ((N : ℝ) + (9 / 50 : ℝ) * listPairInvSq L)
private noncomputable abbrev eqLC {N : ℕ} (s : Fin N → ℤ) (L : List ℕ) : Prop :=
  simLC s = seqLeakage N L
private lemma mkLC {N : ℕ} {s : Fin N → ℤ} {D : List ℤ} {L : List ℕ}
    (hs : Function.Injective s ∧ Finset.image s Finset.univ = sensorFinset D)
    (hpos : positionsOfSpacings D = L.map Int.ofNat := by
      simp [positionsOfSpacings_def, snaSpacings_def, miscSpacings_def, linebarger4r3Spacings_def,
        linebarger4rSpacings_def, dong4rSpacings_def, new4rType1Spacings_def]; rfl)
    (hsort : isSortedNat L = true := by rfl) : eqLC s L := by
  have himg : Finset.image s Finset.univ = (L.map Int.ofNat).toFinset := by
    rw [hs.2, sensorFinset_def, hpos]
  rw [eqLC, simLC, seqLeakage,
    couplingLeakage_couplingMatrix_eq hs.1 100 isCouplingProfile_simCouplingProfile.norm_zero,
    himg, sum_weight_simCouplingProfile_eq (pairwise_lt_of_isSortedNat hsort)]; ring_nf
private lemma sqrt_div_sqrt_add_le {a x y : ℝ} (ha : 0 < a) (hx : 0 ≤ x) (hxy : x ≤ y) :
    Real.sqrt x / Real.sqrt (a + x) ≤ Real.sqrt y / Real.sqrt (a + y) := by
  have hy : 0 ≤ y := le_trans hx hxy
  rw [div_le_div_iff₀ (Real.sqrt_pos.mpr (by linarith)) (Real.sqrt_pos.mpr (by linarith)),
    ← Real.sqrt_mul hx, ← Real.sqrt_mul hy]; exact Real.sqrt_le_sqrt (by nlinarith)
private lemma lc_lt {N₁ N₂ : ℕ} {a₁ a₂ : ℝ} {L₁ L₂ : List ℕ}
    (h₁ : a₁ = seqLeakage N₁ L₁) (h₂ : a₂ = seqLeakage N₂ L₂)
    (hN₁ : 0 < N₁ := by decide) (hN₂ : 0 < N₂ := by decide)
    (hsort₁ : isSortedNat L₁ = true := by rfl) (hsort₂ : isSortedNat L₂ = true := by rfl)
    (hlt : N₂ * listPairHi 1000000 L₁ < N₁ * listPairLo 1000000 L₂ := by decide) : a₁ < a₂ := by
  rw [h₁, h₂, seqLeakage, seqLeakage]
  have hx₁ : 0 ≤ (9 / 50 : ℝ) * listPairInvSq L₁ := by positivity [listPairInvSq_nonneg L₁]
  have hx₂ : 0 ≤ (9 / 50 : ℝ) * listPairInvSq L₂ := by positivity [listPairInvSq_nonneg L₂]
  have ha₁ : (0 : ℝ) < (N₁ : ℝ) := Nat.cast_pos.mpr hN₁
  have ha₂ : (0 : ℝ) < (N₂ : ℝ) := Nat.cast_pos.mpr hN₂
  have hb₁ := (listPairLo_le_and_le_listPairHi (M := 1000000) (by decide)
    (pairwise_lt_of_isSortedNat hsort₁)).2
  have hb₂ := (listPairLo_le_and_le_listPairHi (M := 1000000) (by decide)
    (pairwise_lt_of_isSortedNat hsort₂)).1
  have hltR : (N₂ : ℝ) * (listPairHi 1000000 L₁ : ℝ) <
      (N₁ : ℝ) * (listPairLo 1000000 L₂ : ℝ) := by exact_mod_cast hlt
  norm_num at hb₁ hb₂
  rw [div_lt_div_iff₀ (Real.sqrt_pos.mpr (by linarith)) (Real.sqrt_pos.mpr (by linarith)),
    ← Real.sqrt_mul hx₁, ← Real.sqrt_mul hx₂]
  exact Real.sqrt_lt_sqrt (by positivity) (by nlinarith)
private lemma abs_lc_lt {N : ℕ} {a : ℝ} {L : List ℕ} (h : a = seqLeakage N L) (v ε : ℝ) (p q : ℕ)
    (hN : 0 < N := by decide) (hsort : isSortedNat L = true := by rfl)
    (hlo_eq : v - ε = (p : ℝ) / 100000 := by norm_num)
    (hhi_eq : v + ε = (q : ℝ) / 100000 := by norm_num)
    (hlo_nat : p ^ 2 * (50000000 * N + 9 * listPairLo 1000000 L) <
      100000 ^ 2 * (9 * listPairLo 1000000 L) := by decide)
    (hhi_nat : 100000 ^ 2 * (9 * listPairHi 1000000 L) <
      q ^ 2 * (50000000 * N + 9 * listPairHi 1000000 L) := by decide) : |a - v| < ε := by
  rw [h, seqLeakage, abs_sub_lt_iff]; have ha : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  obtain ⟨hb_lo, hb_hi⟩ := listPairLo_le_and_le_listPairHi (M := 1000000) (by decide)
    (pairwise_lt_of_isSortedNat hsort)
  norm_num at hb_lo hb_hi; set x := (9 / 50 : ℝ) * listPairInvSq L
  set xlo := (9 : ℝ) * (listPairLo 1000000 L : ℝ) / 50000000
  set xhi := (9 : ℝ) * (listPairHi 1000000 L : ℝ) / 50000000
  have hxlo_nn : 0 ≤ xlo := by positivity
  have ⟨hx_lo, hx_hi⟩ : xlo ≤ x ∧ x ≤ xhi :=
    ⟨by simp only [x, xlo]; linarith, by simp only [x, xhi]; linarith⟩
  have h1 : (p : ℝ) / 100000 < Real.sqrt xlo / Real.sqrt ((N : ℝ) + xlo) := by
    have hp0 : (0 : ℝ) ≤ (p : ℝ) / 100000 := by positivity
    have hloR : (p : ℝ) ^ 2 * (50000000 * (N : ℝ) + 9 * (listPairLo 1000000 L : ℝ)) <
        (100000 : ℝ) ^ 2 * (9 * (listPairLo 1000000 L : ℝ)) := by exact_mod_cast hlo_nat
    rw [lt_div_iff₀ (Real.sqrt_pos.mpr (by linarith)), ← Real.sqrt_sq hp0,
      ← Real.sqrt_mul (sq_nonneg _)]
    exact Real.sqrt_lt_sqrt (by positivity) (by simp only [xlo]; linarith)
  have h2 : Real.sqrt xhi / Real.sqrt ((N : ℝ) + xhi) < (q : ℝ) / 100000 := by
    have hq0 : (0 : ℝ) ≤ (q : ℝ) / 100000 := by positivity
    have hhiR : (100000 : ℝ) ^ 2 * (9 * (listPairHi 1000000 L : ℝ)) <
        (q : ℝ) ^ 2 * (50000000 * (N : ℝ) + 9 * (listPairHi 1000000 L : ℝ)) := by
      exact_mod_cast hhi_nat
    rw [div_lt_iff₀ (Real.sqrt_pos.mpr (by linarith)), ← Real.sqrt_sq hq0,
      ← Real.sqrt_mul (sq_nonneg _)]
    exact Real.sqrt_lt_sqrt (le_trans (le_trans hxlo_nn hx_lo) hx_hi) (by simp only [xhi]; linarith)
  have := sqrt_div_sqrt_add_le ha hxlo_nn hx_lo
  have := sqrt_div_sqrt_add_le ha (le_trans hxlo_nn hx_lo) hx_hi; exact ⟨by linarith, by linarith⟩
private lemma lc_sna18 : eqLC sna18SensorMap sna18Nat := mkLC injective_and_image_sna18SensorMap
private lemma lc_m18 : eqLC misc18SensorMap misc18Nat := mkLC injective_and_image_misc18SensorMap
private lemma lc_lb4r3_18 : eqLC linebarger4r3SensorMap18 lb4r3Nat18 :=
  mkLC injective_and_image_linebarger4r3SensorMap18
private lemma lc_lb4r_18 : eqLC linebarger4rSensorMap18 lb4rNat18 :=
  mkLC injective_and_image_linebarger4rSensorMap18
private lemma lc_dong4r_18 : eqLC dong4rSensorMap18 dong4rNat18 :=
  mkLC injective_and_image_dong4rSensorMap18
private lemma lc_new4r1_18 : eqLC new4rType1SensorMap18 new4r1Nat18 :=
  mkLC injective_and_image_new4rType1SensorMap18
private lemma lc_sna23 : eqLC sna23SensorMap sna23Nat := mkLC injective_and_image_sna23SensorMap
private lemma lc_m23 : eqLC misc23SensorMap misc23Nat := mkLC injective_and_image_misc23SensorMap
private lemma lc_lb4r3_23 : eqLC linebarger4r3SensorMap23 lb4r3Nat23 :=
  mkLC injective_and_image_linebarger4r3SensorMap23
private lemma lc_lb4r_23 : eqLC linebarger4rSensorMap23 lb4rNat23 :=
  mkLC injective_and_image_linebarger4rSensorMap23
private lemma lc_dong4r_23 : eqLC dong4rSensorMap23 dong4rNat23 :=
  mkLC injective_and_image_dong4rSensorMap23
private lemma lc_new4r1_23 : eqLC new4rType1SensorMap23 new4r1Nat23 :=
  mkLC injective_and_image_new4rType1SensorMap23
private lemma lc_m36 : eqLC misc36SensorMap misc36Nat := mkLC injective_and_image_misc36SensorMap
private lemma lc_lb4r3_36 : eqLC linebarger4r3SensorMap36 lb4r3Nat36 :=
  mkLC injective_and_image_linebarger4r3SensorMap36
private lemma lc_lb4r_36 : eqLC linebarger4rSensorMap36 lb4rNat36 :=
  mkLC injective_and_image_linebarger4rSensorMap36
private lemma lc_dong4r_36 : eqLC dong4rSensorMap36 dong4rNat36 :=
  mkLC injective_and_image_dong4rSensorMap36
private lemma lc_new4r1_36 : eqLC new4rType1SensorMap36 new4r1Nat36 :=
  mkLC injective_and_image_new4rType1SensorMap36

/-- Strict `couplingLeakage` ordering `New < MISC < SNA < (4r)-93 < (4r)-10 < (4r+3)-93` across all
six 18-sensor benchmark arrays in Table III. -/
theorem couplingLeakage_strict_chain_18 :
    let lc (s : Fin 18 → ℤ) := couplingLeakage (couplingMatrix s 100 simCouplingProfile)
    lc new4rType1SensorMap18 < lc misc18SensorMap ∧ lc misc18SensorMap < lc sna18SensorMap ∧
      lc sna18SensorMap < lc linebarger4rSensorMap18 ∧
      lc linebarger4rSensorMap18 < lc dong4rSensorMap18 ∧
      lc dong4rSensorMap18 < lc linebarger4r3SensorMap18 :=
  ⟨lc_lt lc_new4r1_18 lc_m18, lc_lt lc_m18 lc_sna18, lc_lt lc_sna18 lc_lb4r_18,
    lc_lt lc_lb4r_18 lc_dong4r_18, lc_lt lc_dong4r_18 lc_lb4r3_18⟩
/-- Strict `couplingLeakage` ordering `New < MISC < (4r)-93 < SNA < (4r)-10 < (4r+3)-93` across all
six 23-sensor benchmark arrays in Tables III and IV. -/
theorem couplingLeakage_strict_chain_23 :
    let lc (s : Fin 23 → ℤ) := couplingLeakage (couplingMatrix s 100 simCouplingProfile)
    lc new4rType1SensorMap23 < lc misc23SensorMap ∧
      lc misc23SensorMap < lc linebarger4rSensorMap23 ∧
      lc linebarger4rSensorMap23 < lc sna23SensorMap ∧
      lc sna23SensorMap < lc dong4rSensorMap23 ∧
      lc dong4rSensorMap23 < lc linebarger4r3SensorMap23 :=
  ⟨lc_lt lc_new4r1_23 lc_m23, lc_lt lc_m23 lc_lb4r_23, lc_lt lc_lb4r_23 lc_sna23,
    lc_lt lc_sna23 lc_dong4r_23, lc_lt lc_dong4r_23 lc_lb4r3_23⟩
/-- Strict `couplingLeakage` ordering `New < (4r)-93 < (4r)-10 < MISC < (4r+3)-93` across all five
compiled-formula 36-sensor benchmark arrays in Table III (showing in particular that all three
`(4r)`-Type arrays outperform MISC at `N = 36`). -/
theorem couplingLeakage_strict_chain_36 :
    let lc (s : Fin 36 → ℤ) := couplingLeakage (couplingMatrix s 100 simCouplingProfile)
    lc new4rType1SensorMap36 < lc linebarger4rSensorMap36 ∧
      lc linebarger4rSensorMap36 < lc dong4rSensorMap36 ∧
      lc dong4rSensorMap36 < lc misc36SensorMap ∧
      lc misc36SensorMap < lc linebarger4r3SensorMap36 :=
  ⟨lc_lt lc_new4r1_36 lc_lb4r_36, lc_lt lc_lb4r_36 lc_dong4r_36, lc_lt lc_dong4r_36 lc_m36,
    lc_lt lc_m36 lc_lb4r3_36⟩

/-- At `N = 18`, New `(4r)`-Type 1 achieves strictly smaller `couplingLeakage` than every benchmark
competitor. -/
theorem couplingLeakage_new4rType1_lt_competitors_18 :
    ∀ s ∈ [misc18SensorMap, sna18SensorMap, linebarger4rSensorMap18, dong4rSensorMap18,
        linebarger4r3SensorMap18],
      couplingLeakage (couplingMatrix new4rType1SensorMap18 100 simCouplingProfile) <
        couplingLeakage (couplingMatrix s 100 simCouplingProfile) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := couplingLeakage_strict_chain_18; dsimp only at h1 h2 h3 h4 h5
  simp only [List.mem_cons, List.mem_nil_iff, or_false]; rintro s (rfl | rfl | rfl | rfl | rfl) <;>
    linarith
/-- At `N = 23`, New `(4r)`-Type 1 achieves strictly smaller `couplingLeakage` than every benchmark
competitor. -/
theorem couplingLeakage_new4rType1_lt_competitors_23 :
    ∀ s ∈ [misc23SensorMap, linebarger4rSensorMap23, sna23SensorMap, dong4rSensorMap23,
        linebarger4r3SensorMap23],
      couplingLeakage (couplingMatrix new4rType1SensorMap23 100 simCouplingProfile) <
        couplingLeakage (couplingMatrix s 100 simCouplingProfile) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := couplingLeakage_strict_chain_23; dsimp only at h1 h2 h3 h4 h5
  simp only [List.mem_cons, List.mem_nil_iff, or_false]; rintro s (rfl | rfl | rfl | rfl | rfl) <;>
    linarith
/-- At `N = 36`, New `(4r)`-Type 1 achieves strictly smaller `couplingLeakage` than every
compiled-formula benchmark competitor. -/
theorem couplingLeakage_new4rType1_lt_competitors_36 :
    ∀ s ∈ [linebarger4rSensorMap36, dong4rSensorMap36, misc36SensorMap, linebarger4r3SensorMap36],
      couplingLeakage (couplingMatrix new4rType1SensorMap36 100 simCouplingProfile) <
        couplingLeakage (couplingMatrix s 100 simCouplingProfile) := by
  obtain ⟨h1, h2, h3, h4⟩ := couplingLeakage_strict_chain_36; dsimp only at h1 h2 h3 h4
  simp only [List.mem_cons, List.mem_nil_iff, or_false]; rintro s (rfl | rfl | rfl | rfl) <;>
    linarith

/-- For all three `(4r)`-Type families (`(4r)`-Type-93, `(4r)`-Type-10, and New `(4r)`-Type 1),
`couplingLeakage` strictly decreases across `N = 18, 23, 36` (`L_c(36) < L_c(23) < L_c(18)`). -/
theorem couplingLeakage_4r_decreases_with_sensors :
    let lc {N : ℕ} (s : Fin N → ℤ) := couplingLeakage (couplingMatrix s 100 simCouplingProfile)
    (lc linebarger4rSensorMap36 < lc linebarger4rSensorMap23 ∧
        lc linebarger4rSensorMap23 < lc linebarger4rSensorMap18) ∧
      (lc dong4rSensorMap36 < lc dong4rSensorMap23 ∧
        lc dong4rSensorMap23 < lc dong4rSensorMap18) ∧
      (lc new4rType1SensorMap36 < lc new4rType1SensorMap23 ∧
        lc new4rType1SensorMap23 < lc new4rType1SensorMap18) :=
  ⟨⟨lc_lt lc_lb4r_36 lc_lb4r_23, lc_lt lc_lb4r_23 lc_lb4r_18⟩,
   ⟨lc_lt lc_dong4r_36 lc_dong4r_23, lc_lt lc_dong4r_23 lc_dong4r_18⟩,
   ⟨lc_lt lc_new4r1_36 lc_new4r1_23, lc_lt lc_new4r1_23 lc_new4r1_18⟩⟩

/-- Tight numerical bounds verifying all 17 compiled-formula `L_c` decimal values in Table III
(`|L_c - v| < 5 / 100000` at `N = 18` and `|L_c - v| < 2 / 10000` at `N = 23, 36`). -/
theorem couplingLeakage_table3_bounds :
    let lc {N : ℕ} (s : Fin N → ℤ) := couplingLeakage (couplingMatrix s 100 simCouplingProfile)
    (|lc linebarger4r3SensorMap18 - 2209 / 10000| < 5 / 100000 ∧
      |lc linebarger4rSensorMap18 - 1993 / 10000| < 5 / 100000 ∧
      |lc dong4rSensorMap18 - 2200 / 10000| < 5 / 100000 ∧
      |lc sna18SensorMap - 1979 / 10000| < 5 / 100000 ∧
      |lc misc18SensorMap - 1802 / 10000| < 5 / 100000 ∧
      |lc new4rType1SensorMap18 - 1659 / 10000| < 5 / 100000) ∧
    (|lc linebarger4r3SensorMap23 - 2383 / 10000| < 2 / 10000 ∧
      |lc linebarger4rSensorMap23 - 1902 / 10000| < 2 / 10000 ∧
      |lc dong4rSensorMap23 - 2068 / 10000| < 2 / 10000 ∧
      |lc sna23SensorMap - 1910 / 10000| < 2 / 10000 ∧
      |lc misc23SensorMap - 1762 / 10000| < 2 / 10000 ∧
      |lc new4rType1SensorMap23 - 1612 / 10000| < 2 / 10000) ∧
    (|lc linebarger4r3SensorMap36 - 2499 / 10000| < 2 / 10000 ∧
      |lc linebarger4rSensorMap36 - 1737 / 10000| < 2 / 10000 ∧
      |lc dong4rSensorMap36 - 1852 / 10000| < 2 / 10000 ∧
      |lc misc36SensorMap - 1856 / 10000| < 2 / 10000 ∧
      |lc new4rType1SensorMap36 - 1524 / 10000| < 2 / 10000) :=
  ⟨⟨abs_lc_lt lc_lb4r3_18 (2209 / 10000) (5 / 100000) 22085 22095,
    abs_lc_lt lc_lb4r_18 (1993 / 10000) (5 / 100000) 19925 19935,
    abs_lc_lt lc_dong4r_18 (2200 / 10000) (5 / 100000) 21995 22005,
    abs_lc_lt lc_sna18 (1979 / 10000) (5 / 100000) 19785 19795,
    abs_lc_lt lc_m18 (1802 / 10000) (5 / 100000) 18015 18025,
    abs_lc_lt lc_new4r1_18 (1659 / 10000) (5 / 100000) 16585 16595⟩,
   ⟨abs_lc_lt lc_lb4r3_23 (2383 / 10000) (2 / 10000) 23810 23850,
    abs_lc_lt lc_lb4r_23 (1902 / 10000) (2 / 10000) 19000 19040,
    abs_lc_lt lc_dong4r_23 (2068 / 10000) (2 / 10000) 20660 20700,
    abs_lc_lt lc_sna23 (1910 / 10000) (2 / 10000) 19080 19120,
    abs_lc_lt lc_m23 (1762 / 10000) (2 / 10000) 17600 17640,
    abs_lc_lt lc_new4r1_23 (1612 / 10000) (2 / 10000) 16100 16140⟩,
   ⟨abs_lc_lt lc_lb4r3_36 (2499 / 10000) (2 / 10000) 24970 25010,
    abs_lc_lt lc_lb4r_36 (1737 / 10000) (2 / 10000) 17350 17390,
    abs_lc_lt lc_dong4r_36 (1852 / 10000) (2 / 10000) 18500 18540,
    abs_lc_lt lc_m36 (1856 / 10000) (2 / 10000) 18540 18580,
    abs_lc_lt lc_new4r1_36 (1524 / 10000) (2 / 10000) 15220 15260⟩⟩

end Papers.arxiv_2208_05263
