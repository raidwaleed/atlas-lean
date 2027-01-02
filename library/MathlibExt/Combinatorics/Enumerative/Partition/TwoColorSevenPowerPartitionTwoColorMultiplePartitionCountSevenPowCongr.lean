/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.Padics.PadicVal.Defs
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.RingTheory.PowerSeries.PiTopology
public import Mathlib.Topology.Instances.Rat
public import MathlibExt.Combinatorics.Enumerative.Partition.TwoColorSevenPowerPartition
public import
  MathlibExt.Combinatorics.Enumerative.Partition.TwoColorSevenPowerPartitionSevenPowDvdGarvanYEven
import MathlibExt.Combinatorics.Enumerative.Partition.RamanujanPartitionCongruence
import MathlibExt.LinearAlgebra.TraceNewton
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.FieldTheory.KummerExtension
import Mathlib.Tactic.ComputeDegree
import Mathlib.RingTheory.Localization.FractionRing
import MathlibExt.Combinatorics.Enumerative.PentagonalNumber
import MathlibExt.Combinatorics.Enumerative.Partition.QEulerProduct

/-!
# Two-color partition counts modulo powers of seven

The theorem `MetaMathlibExt.twoColorMultiplePartitionCount_seven_pow_congr` gives
four divisibility results for two-color partition counts on arithmetic progressions.
Newton's identities relate the seven rotations of an Euler quotient to Garvan's matrix.
Iterating the resulting coefficient extraction gives the powers of seven on each progression.
-/

open PowerSeries

namespace MetaMathlibExt

-- After splitting the Euler product modulo seven, the three nonconstant pieces
-- of the normalized product satisfy these relations from its Jacobi cube.
private theorem septic_equation {K : Type*} [Field K] [CharZero K]
    (a b c : K) (hprod : a * b * c = -1)
    (ha : a - b ^ 2 + b * c ^ 2 = 0) (hb : b - c ^ 2 + c * a ^ 2 = 0)
    (hc : c - a ^ 2 + a * b ^ 2 = 0) :
    let x := -1 + a + b + c
    let t := -8 - (a ^ 3 * b + b ^ 3 * c + c ^ 3 * a)
    x ^ 7 + 7 * x ^ 6 + 21 * x ^ 5 + 49 * x ^ 4 + 147 * x ^ 3 + 343 * x ^ 2 +
      343 * x + t * (7 * x ^ 3 + 35 * x ^ 2 + 49 * x) = t ^ 2 := by
  dsimp
  grobner

private noncomputable abbrev partitions : ℤ⟦X⟧ :=
  mk fun n => (partitionFunction n : ℤ)

private noncomputable def etaTerm (a b i : ℕ) : ℤ⟦X⟧ :=
  X ^ (i - 1) * qEulerProduct 7 ^ (4 * i - b) * partitions ^ (4 * i + a)

private theorem coeff_etaTerm_one (n r : ℕ) (hr : r ∈ ({3, 4, 6} : Finset ℕ)) :
    (7 : ℤ) ∣ coeff (7 * n + r) (etaTerm 2 0 1) := by
  let instLocalAuto1 : Fact (Nat.Prime 7) := ⟨by decide⟩
  let φ := PowerSeries.map (Int.castRingHom (ZMod 7))
  let E := φ (qEulerProduct 1)
  let P := φ partitions
  let V := expand (R := ZMod 7) 7 (by decide)
  have hEP : E * P = 1 := by
    dsimp [E, P, φ]
    rw [← map_mul, mul_comm, qEulerProduct_one, mk_partitionFunction_mul_pentagonalSeries, map_one]
  have hf : V E = E ^ 7 := by
    have h : PowerSeries.map (frobenius (ZMod 7) 7) (V E) = E ^ 7 :=
      PowerSeries.map_frobenius_expand _ _
    rwa [ZMod.frobenius_zmod, PowerSeries.map_id] at h
  have h7 : φ (qEulerProduct 7) = V E := by
    rw [qEulerProduct_eq_expand 7 (by decide)]
    simp only [V, E, φ, qEulerProduct_one, PowerSeries.map_expand]
  have hterm : φ (etaTerm 2 0 1) = E * V (E ^ 3) := by
    change φ (X ^ 0 * qEulerProduct 7 ^ 4 * partitions ^ 6) = _
    simp only [pow_zero, one_mul, map_mul, map_pow, h7]
    change (V E) ^ 4 * P ^ 6 = E * (V E) ^ 3
    calc
      _ = (V E) ^ 3 * ((V E) * P ^ 6) := by ring
      _ = (V E) ^ 3 * (E * (E * P) ^ 6) := by rw [hf]; ring
      _ = _ := by rw [hEP]; ring
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 7).mp
  change coeff (7 * n + r) (φ (etaTerm 2 0 1)) = 0
  rw [hterm, coeff_mul]
  apply Finset.sum_eq_zero
  rintro ⟨u, v⟩ huv
  have huv' : u + v = 7 * n + r := Finset.mem_antidiagonal.mp huv
  by_cases hv : 7 ∣ v
  · have hu : u ∉ Set.range pentagonal := by
      rintro ⟨j, rfl⟩
      have h := two_mul_natCast_pentagonal j
      have he : 2 * (pentagonal j : ZMod 7) = (j : ZMod 7) * (3 * j - 1) := by
        exact_mod_cast congrArg (Int.castRingHom (ZMod 7)) h
      obtain ⟨w, rfl⟩ := hv
      have hu₇ : (pentagonal j : ZMod 7) = (r : ZMod 7) := by
        simpa [show (7 : ZMod 7) = 0 by decide] using
          congrArg (Nat.castRingHom (ZMod 7)) huv'
      rw [hu₇] at he
      have hbad : ∀ x : ZMod 7, ∀ y ∈ ({3, 4, 6} : Finset (ZMod 7)), 2 * y ≠ x * (3 * x - 1) :=
        by decide
      simp only [Finset.mem_insert, Finset.mem_singleton] at hr
      rcases hr with rfl | rfl | rfl <;> exact hbad _ _ (by decide) he
    simp [E, φ, qEulerProduct_one, coeff_map, coeff_pentagonalSeries_eq_zero ℤ hu]
  · exact mul_eq_zero_of_right _ (coeff_expand_of_not_dvd 7 (by decide) _ hv)

private def shiftedIndex (s ℓ c n : ℕ) := s * n + (c * s + ℓ + 1) / 24

private noncomputable def progression (s ℓ c : ℕ) : ℤ⟦X⟧ :=
  mk fun n => (twoColorMultiplePartitionCount ℓ (shiftedIndex s ℓ c n) : ℤ)

private noncomputable def selectCoeffs (d r : ℕ) : ℤ⟦X⟧ →ₗ[ℤ] ℤ⟦X⟧ where
  toFun f := mk fun n => coeff (d * n + r) f
  map_add' f g := by ext n; simp
  map_smul' c f := by ext n; simp

private theorem coeff_select (d r n : ℕ) (f : ℤ⟦X⟧) :
    coeff n (selectCoeffs d r f) = coeff (d * n + r) f := by
  simp [selectCoeffs]

private theorem coeff_mul_substitution (d N : ℕ) (hd : 0 < d) (f g : ℤ⟦X⟧) :
    coeff N (f * expand d hd.ne' g) =
      ∑ j ∈ Finset.range (N / d + 1), coeff (N - d * j) f * coeff j g := by
  classical
  let pair (j : ℕ) := (N - d * j, d * j)
  let J := Finset.range (N / d + 1)
  have le_of_mem {j} (hj : j ∈ J) : d * j ≤ N := by
    rw [Nat.mul_comm, ← Nat.le_div_iff_mul_le hd]
    exact Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  have hsub : J.image pair ⊆ Finset.antidiagonal N := by
    intro ij hij
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hij
    exact Finset.mem_antidiagonal.mpr (Nat.sub_add_cancel (le_of_mem hj))
  rw [coeff_mul, ← Finset.sum_subset hsub, Finset.sum_image]
  · simp only [J, pair, coeff_expand_mul]
  · intro u _ v _ huv
    exact Nat.eq_of_mul_eq_mul_left hd (congrArg Prod.snd huv)
  · rintro ⟨a, b⟩ hab hnin
    have hn : a + b = N := Finset.mem_antidiagonal.mp hab
    have hbd : ¬ d ∣ b := by
      rintro ⟨j, rfl⟩
      apply hnin
      refine Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr (Nat.lt_succ_of_le ?_), ?_⟩
      · rw [Nat.le_div_iff_mul_le hd, Nat.mul_comm]
        omega
      · dsimp [pair]; congr 1; omega
    simp only [coeff_expand_of_not_dvd d hd.ne' _ hbd, mul_zero]

private theorem select_mul_expanded {d r : ℕ} (hr : r < d) (f g : ℤ⟦X⟧) :
    selectCoeffs d r (f * expand d (by omega) g) = selectCoeffs d r f * g := by
  ext n
  rw [coeff_select]
  rw [coeff_mul_substitution d _ (by omega), coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  have hq : (d * n + r) / d = n := by
    rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt hr, Nat.add_zero]
  rw [hq, ← Finset.sum_range_reflect (fun j => _) (n + 1)]
  apply Finset.sum_congr rfl
  intro j hj
  have hle : j ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  simp only [Nat.add_sub_cancel, coeff_select, Nat.mul_sub]
  have h := Nat.mul_le_mul_left d hle
  rw [show d * n + r - (d * n - d * j) = d * j + r by omega]

private theorem count_generation (ℓ : ℕ) (hℓ : 0 < ℓ) :
    (mk fun n => (twoColorMultiplePartitionCount ℓ n : ℤ)) =
      partitions * expand ℓ hℓ.ne' partitions := by
  ext n
  simp only [coeff_mk, twoColorMultiplePartitionCount, Nat.cast_sum, Nat.cast_mul,
    coeff_mul_substitution ℓ n hℓ, partitions, partitionFunction]

private theorem select_composition (d r D s : ℕ) (f : ℤ⟦X⟧) :
    selectCoeffs D s (selectCoeffs d r f) = selectCoeffs (d * D) (d * s + r) f := by
  ext n
  simp only [coeff_select]
  ring_nf

private theorem select_shift {d r : ℕ} (hr : r < d) (i : ℕ) (f : ℤ⟦X⟧) :
    selectCoeffs d 0 (X ^ (d * (i + 1) - r) * f) = X ^ (i + 1) * selectCoeffs d r f := by
  ext n
  rw [coeff_select]
  simp only [Nat.add_zero, coeff_X_pow_mul']
  have hle : r ≤ d * (i + 1) := by rw [Nat.mul_succ]; omega
  by_cases hn : i + 1 ≤ n
  · have hd : d * (i + 1) ≤ d * n := Nat.mul_le_mul_left d hn
    simp only [ite_eq_left hn, ite_eq_left (show d * (i + 1) - r ≤ d * n by omega)]
    rw [coeff_select]
    rw [Nat.mul_sub, show d * n - (d * (i + 1) - r) = d * n - d * (i + 1) + r by omega]
  · have hd : d * n ≤ d * i := Nat.mul_le_mul_left d (by omega)
    rw [Nat.mul_succ] at *
    rw [ite_eq_right (by omega), ite_eq_right hn]

private noncomputable abbrev modularParameter : ℤ⟦X⟧ :=
  X * qEulerProduct 7 ^ 4 * partitions ^ 4

private noncomputable abbrev etaRatio : ℤ⟦X⟧ := X ^ 2 * qEulerProduct 49 * partitions

private noncomputable def slice (r : ℕ) (f : ℤ⟦X⟧) : ℤ⟦X⟧ :=
  mk fun n => if n % 7 = r then coeff n f else 0

private theorem exceptional_slice {ι : Type*} (f : ℤ⟦X⟧) (r : ℕ) (hr : r < 7) (c : ℤ)
    (idx : ι → ℕ) (w : ι → ℤ) (z : ι → ι)
    (hit : ∀ j, coeff (idx j) f = w j) (miss : ∀ n ∉ Set.range idx, coeff n f = 0)
    (shift : ∀ j, idx (z j) = 49 * idx j + r) (sign : ∀ j, w (z j) = c * w j)
    (cover : ∀ j, idx j % 7 = r → j ∈ Set.range z) :
    slice r f = C c * (X ^ r * expand 49 (by decide) f) := by
  ext n
  simp only [slice, coeff_mk, coeff_C_mul, coeff_X_pow_mul', coeff_expand]
  by_cases hn : r ≤ n ∧ 49 ∣ n - r
  · obtain ⟨m, hm⟩ := hn.2
    have hnm : n = 49 * m + r := by omega
    simp only [ite_eq_left (show n % 7 = r by omega), ite_eq_left hn.1, hm,
      dvd_mul_right, ↓reduceIte,
      Nat.mul_div_cancel_left _ (by decide : 0 < 49)]
    by_cases h : m ∈ Set.range idx
    · obtain ⟨j, rfl⟩ := h
      rw [hnm, ← shift j, hit, hit, sign]
    · rw [miss m h, mul_zero]
      apply miss
      rintro ⟨j, hj⟩
      obtain ⟨k, rfl⟩ := cover j (by omega)
      exact h ⟨k, by rw [shift] at hj; omega⟩
  · have hright : (if r ≤ n then
        if 49 ∣ n - r then coeff ((n - r) / 49) f else 0 else 0) = 0 := by
      split_ifs <;> tauto
    rw [hright, mul_zero]
    split_ifs with hnr
    · apply miss
      rintro ⟨j, rfl⟩
      obtain ⟨k, rfl⟩ := cover j hnr
      rw [shift] at *
      omega
    · rfl

private theorem cast_two_pentagonal (j : ℤ) : 2 * (pentagonal j : ZMod 7) =
    (j : ZMod 7) * (3 * j - 1) := by
  exact_mod_cast congrArg (Int.castRingHom (ZMod 7)) (two_mul_natCast_pentagonal j)

private theorem euler_slice_two : slice 2 (qEulerProduct 1) =
    -(X ^ 2 * qEulerProduct 49) := by
  rw [qEulerProduct_one, qEulerProduct_eq_expand 49 (by decide)]
  convert exceptional_slice (pentagonalSeries ℤ) 2 (by decide) (-1) pentagonal
    (fun j => (j.negOnePow : ℤ)) (fun j => 7 * j - 1) ?_ ?_ ?_ ?_ ?_ using 1
  · simp
  · exact fun j => coeff_pentagonalSeries_pentagonal ℤ j
  · exact fun n hn => coeff_pentagonalSeries_eq_zero ℤ hn
  · intro j
    have h₁ := two_mul_natCast_pentagonal (7 * j - 1)
    have h₂ := two_mul_natCast_pentagonal j
    exact_mod_cast (show (pentagonal (7 * j - 1) : ℤ) = 49 * pentagonal j + 2 by
      linarith only [h₁, h₂])
  · intro j
    rw [show 7 * j - 1 = 2 * (3 * j - 1) + (j + 1) by ring, Int.negOnePow_add,
      Int.negOnePow_two_mul, Int.negOnePow_add]
    simp
  · intro j hj
    have h₂ : (pentagonal j : ZMod 7) = 2 := by
      apply (ZMod.natCast_eq_natCast_iff ..).mpr
      exact hj
    have he := cast_two_pentagonal j
    rw [h₂] at he
    have table : ∀ u : ZMod 7, 2 * 2 = u * (3 * u - 1) → u + 1 = 0 := by decide
    have hd : (7 : ℤ) ∣ j + 1 := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp (by
      push_cast
      exact table _ he)
    obtain ⟨m, hm⟩ := hd
    exact ⟨m, by dsimp; omega⟩

private theorem jacobi_slice_six : slice 6 (qEulerProduct 1 ^ 3) =
    C (-7 : ℤ) * (X ^ 6 * qEulerProduct 49 ^ 3) := by
  rw [qEulerProduct_one, qEulerProduct_eq_expand 49 (by decide), ← map_pow,
    pentagonalSeries_pow_three]
  apply exceptional_slice jacobiCubeSeries 6 (by decide) (-7) (fun t : ℕ => (t + 1).choose 2)
    (fun t => (-1 : ℤ) ^ t * (2 * t + 1)) (fun t => 7 * t + 3)
  · exact coeff_jacobiCubeSeries_triangle
  · exact fun n hn => coeff_jacobiCubeSeries_eq_zero (fun j hj => hn ⟨j, hj⟩)
  · intro t
    have h₁ := two_mul_choose_two_succ (7 * t + 3)
    have h₂ := two_mul_choose_two_succ t
    nlinarith only [h₁, h₂]
  · intro t
    rw [show 7 * t + 3 = (2 * (3 * t + 1)) + t + 1 by omega, pow_succ, pow_add, pow_mul]
    norm_num
    ring
  · intro t ht
    have h₆ : (((t + 1).choose 2 : ℕ) : ZMod 7) = 6 :=
      (ZMod.natCast_eq_natCast_iff ..).mpr ht
    have h := congrArg (Nat.castRingHom (ZMod 7)) (two_mul_choose_two_succ t)
    have he : 2 * (((t + 1).choose 2 : ℕ) : ZMod 7) = (t : ZMod 7) * (t + 1) := by
      exact_mod_cast h
    rw [h₆] at he
    have table : ∀ u : ZMod 7, 2 * 6 = u * (u + 1) → u = 3 := by decide
    have ht' : t % 7 = 3 := (ZMod.natCast_eq_natCast_iff t 3 7).mp (table _ he)
    exact ⟨t / 7, by dsimp; omega⟩

private noncomputable abbrev eulerA := slice 5 (qEulerProduct 1)
private noncomputable abbrev eulerB := slice 0 (qEulerProduct 1)
private noncomputable abbrev eulerC := slice 1 (qEulerProduct 1)
private noncomputable def eulerD : ℤ⟦X⟧ := X ^ 2 * qEulerProduct 49

private theorem euler_four_classes :
    qEulerProduct 1 = eulerA + eulerB + eulerC - eulerD := by
  rw [sub_eq_add_neg, eulerD, ← euler_slice_two]
  ext n
  simp only [map_add, eulerA, eulerB, eulerC, slice, coeff_mk]
  by_cases hn : n ∈ Set.range pentagonal
  · obtain ⟨j, rfl⟩ := hn
    have tab : ∀ u v : ZMod 7, 2 * v = u * (3 * u - 1) →
        v = 5 ∨ v = 0 ∨ v = 1 ∨ v = 2 := by decide
    have h := tab _ _ (cast_two_pentagonal j)
    have residue (r : ℕ) (hr : r < 7) (h : (pentagonal j : ZMod 7) = r) :
        pentagonal j % 7 = r := by
      simpa [Nat.ModEq, Nat.mod_eq_of_lt hr] using (ZMod.natCast_eq_natCast_iff ..).mp h
    rcases h with h | h | h | h
    · simp [residue 5 (by decide) h]
    · simp [residue 0 (by decide) h]
    · simp [residue 1 (by decide) h]
    · simp [residue 2 (by decide) h]
  · simp [qEulerProduct_one, coeff_pentagonalSeries_eq_zero ℤ hn]

private theorem jacobi_missing (r : ℕ) (hr : r ∈ ({2, 4, 5} : Finset ℕ)) :
    slice r (qEulerProduct 1 ^ 3) = 0 := by
  rw [qEulerProduct_one, pentagonalSeries_pow_three]
  ext n
  simp only [slice, coeff_mk, map_zero]
  split_ifs with h
  · apply coeff_jacobiCubeSeries_eq_zero
    intro t ht
    have ht' : (((t + 1).choose 2 : ℕ) : ZMod 7) = r := by
      apply (ZMod.natCast_eq_natCast_iff ..).mpr
      rw [ht, Nat.ModEq, h, Nat.mod_eq_of_lt (show r < 7 by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hr; omega)]
    have he : 2 * (((t + 1).choose 2 : ℕ) : ZMod 7) = (t : ZMod 7) * (t + 1) := by
      exact_mod_cast congrArg (Nat.castRingHom (ZMod 7)) (two_mul_choose_two_succ t)
    rw [ht'] at he
    have table : ∀ u : ZMod 7, ∀ v ∈ ({2, 4, 5} : Finset (ZMod 7)), 2 * v ≠ u * (u + 1) :=
      by decide
    simp only [Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl <;> exact table _ _ (by decide) he
  · rfl

private def InResidue (r : ℕ) (f : ℤ⟦X⟧) := ∀ n, coeff n f ≠ 0 → n % 7 = r % 7

private theorem slice_supported (r : ℕ) (hr : r < 7) (f : ℤ⟦X⟧) : InResidue r (slice r f) := by
  intro n hn
  simp only [slice, coeff_mk] at hn
  split_ifs at hn with h
  · rwa [Nat.mod_eq_of_lt hr]
  · contradiction

private theorem mul_supported {r s : ℕ} {f g : ℤ⟦X⟧} (hf : InResidue r f) (hg : InResidue s g) :
    InResidue (r + s) (f * g) := by
  intro n hn
  rw [coeff_mul] at hn
  obtain ⟨⟨i,j⟩, hij, hp⟩ := Finset.exists_ne_zero_of_sum_ne_zero hn
  have hm := Finset.mem_antidiagonal.mp hij
  change i + j = n at hm
  rw [← hm, Nat.add_mod, hf i (left_ne_zero_of_mul hp), hg j (right_ne_zero_of_mul hp),
    ← Nat.add_mod]

private theorem slice_of_supported {s : ℕ} {f : ℤ⟦X⟧} (h : InResidue s f) (r : ℕ) :
    slice r f = if s % 7 = r then f else 0 := by
  ext n
  by_cases hn : coeff n f = 0
  · simp [slice, hn, apply_ite (coeff n)]
  · simp [slice, h n hn, apply_ite (coeff n)]

private theorem slice_sum {ι : Type*} (r : ℕ) (S : Finset ι) (f : ι → ℤ⟦X⟧) :
    slice r (∑ i ∈ S, f i) = ∑ i ∈ S, slice r (f i) := by
  ext n
  simp only [slice, coeff_mk, map_sum]
  split_ifs <;> simp_all

private theorem cube_components (F : Fin 4 → ℤ⟦X⟧) (g : Fin 4 → ℕ)
    (h : ∀ i, InResidue (g i) (F i)) (r : ℕ) :
    slice r ((∑ i, F i) ^ 3) =
      ∑ i, ∑ j, ∑ k, if (g i + g j + g k) % 7 = r then F i * F j * F k else 0 := by
  simp only [pow_succ, pow_zero, one_mul, Finset.sum_mul, Finset.mul_sum, slice_sum,
    slice_of_supported (mul_supported (mul_supported (h _) (h _)) (h _))]
  simp only [add_comm, add_left_comm, mul_comm, mul_left_comm]

private theorem euler_component_relations :
    eulerA * eulerB * eulerC = -eulerD ^ 3 ∧
      eulerA * eulerD ^ 2 - eulerB ^ 2 * eulerD + eulerB * eulerC ^ 2 = 0 ∧
      eulerB * eulerD ^ 2 - eulerC ^ 2 * eulerD + eulerC * eulerA ^ 2 = 0 ∧
      eulerC * eulerD ^ 2 - eulerA ^ 2 * eulerD + eulerA * eulerB ^ 2 = 0 := by
  let instLocalAuto2 : CharZero ℤ⟦X⟧ := (constantCoeff : ℤ⟦X⟧ →+* ℤ).charZero
  let F : Fin 4 → ℤ⟦X⟧ := ![eulerA, eulerB, eulerC, -eulerD]
  let g : Fin 4 → ℕ := ![5, 0, 1, 2]
  have hs (i : Fin 4) : InResidue (g i) (F i) := by
    fin_cases i
    · exact slice_supported 5 (by decide) _
    · exact slice_supported 0 (by decide) _
    · exact slice_supported 1 (by decide) _
    · change InResidue 2 (-eulerD)
      rw [eulerD, ← euler_slice_two]
      exact slice_supported 2 (by decide) _
  have ht : (∑ i, F i) = qEulerProduct 1 := by
    simpa [F, Fin.sum_univ_succ, sub_eq_add_neg, add_assoc] using euler_four_classes.symm
  have h6 := cube_components F g hs 6
  have h2 := cube_components F g hs 2
  have h4 := cube_components F g hs 4
  have h5 := cube_components F g hs 5
  rw [ht, jacobi_slice_six] at h6
  rw [ht, jacobi_missing _ (by decide)] at h2 h4 h5
  norm_num [F, g, Fin.sum_univ_succ] at h6 h2 h4 h5
  have hD : eulerD ^ 3 = X ^ 6 * qEulerProduct 49 ^ 3 := by
    rw [eulerD, mul_pow, ← pow_mul]
  rw [← hD] at h6
  constructor
  · apply mul_left_cancel₀ (a := (6 : ℤ⟦X⟧)) (by norm_num)
    linear_combination -h6
  refine ⟨?_, ?_, ?_⟩
  · apply mul_left_cancel₀ (a := (3 : ℤ⟦X⟧)) (by norm_num)
    linear_combination -h2
  · apply mul_left_cancel₀ (a := (3 : ℤ⟦X⟧)) (by norm_num)
    linear_combination -h4
  · apply mul_left_cancel₀ (a := (3 : ℤ⟦X⟧)) (by norm_num)
    linear_combination -h5

-- Over the complex coefficients, rescaling by a seventh root of unity separates residues.
local notation "ιℂ" => PowerSeries.map (Int.castRingHom ℂ)
private noncomputable abbrev rotate (z : ℂ) := (rescale z).comp ιℂ

open scoped PowerSeries.WithPiTopology in
private theorem rotation_continuous (z : ℂ) : Continuous (rotate z) := by
  apply continuous_iff_continuousAt.mpr
  intro f
  apply (WithPiTopology.tendsto_iff_coeff_tendsto ..).mpr
  intro n
  simp only [rotate, RingHom.comp_apply, coeff_rescale, coeff_map]
  exact tendsto_const_nhds.mul
    ((continuous_of_discreteTopology (f := (Int.castRingHom ℂ : ℤ → ℂ))).continuousAt.comp
      (WithPiTopology.continuous_coeff ℤ n).continuousAt)

private theorem rotate_X_pow (z : ℂ) (m : ℕ) :
    rotate z ((X : ℤ⟦X⟧) ^ m) = C (z ^ m) * X ^ m := by
  simp [rotate, rescale_X, mul_pow]

private theorem prod_rotation_factor (z : ℂ) (hz : IsPrimitiveRoot z 7) (m : ℕ) :
    (∏ i ∈ Finset.range 7, rotate (z ^ i) (1 - (X : ℤ⟦X⟧) ^ m)) =
      if 7 ∣ m then (1 - X ^ m) ^ 7 else 1 - X ^ (7 * m) := by
  have ht (i : ℕ) : rotate (z ^ i) (1 - (X : ℤ⟦X⟧) ^ m) =
      1 - (C (z ^ m) : ℂ⟦X⟧) ^ i * X ^ m := by
    rw [map_sub, map_one, rotate_X_pow, ← map_pow, pow_right_comm]
  simp only [ht]
  split_ifs with hm
  · simp [(hz.pow_eq_one_iff_dvd m).mpr hm]
  · have hzm := hz.pow_of_coprime m ((Nat.prime_seven.coprime_iff_not_dvd.mpr hm).symm)
    have hp := X_pow_sub_C_eq_prod (hzm.map_of_injective (f := C) (C_injective (R := ℂ)))
      (by decide) (rfl : (X ^ m : ℂ⟦X⟧) ^ 7 = _)
    simpa [Polynomial.eval_prod, ← pow_mul, Nat.mul_comm m 7] using
      (congrArg (Polynomial.eval 1) hp).symm

open scoped PowerSeries.WithPiTopology in
private theorem complex_euler_product (d : ℕ) (hd : 0 < d) :
    HasProd (fun n : ℕ => (1 : ℂ⟦X⟧) - X ^ (d * (n + 1))) (ιℂ (qEulerProduct d)) := by
  have hp := (hasProd_qEulerProduct d hd.ne').map (rotate 1) (rotation_continuous 1)
  simpa [rotate, Function.comp_def] using hp

open scoped PowerSeries.WithPiTopology in
private theorem multiples_product (d : ℕ) (hd : 0 < d) :
    HasProd (fun n : ℕ => if 7 ∣ n + 1 then (1 : ℂ⟦X⟧) - X ^ (d * (n + 1)) else 1)
      (ιℂ (qEulerProduct (d * 7))) := by
  let emb (j : ℕ) := 7 * j + 6
  have inj : Function.Injective emb := by intro i j h; dsimp [emb] at h; omega
  refine (inj.hasProd_iff ?_).mp ?_
  · intro n hn
    apply ite_eq_right
    rintro ⟨j, hj⟩
    exact hn ⟨j - 1, by dsimp [emb]; omega⟩
  · apply (complex_euler_product (d * 7) (by positivity)).congr_fun
    intro j
    dsimp only [emb, Function.comp_apply]
    rw [ite_eq_left (show 7 ∣ 7 * j + 6 + 1 from ⟨j + 1, by omega⟩)]
    ring_nf

open scoped PowerSeries.WithPiTopology in
private theorem product_euler_rotations (z : ℂ) (hz : IsPrimitiveRoot z 7) :
    (∏ i ∈ Finset.range 7, rotate (z ^ i) (qEulerProduct 1)) * ιℂ (qEulerProduct 49) =
      ιℂ (qEulerProduct 7) ^ 8 := by
  have hp := hasProd_prod (s := Finset.range 7) (fun i _ =>
    (hasProd_qEulerProduct 1 (by decide)).map (rotate (z ^ i)) (rotation_continuous _))
  have hleft := hp.mul (multiples_product 7 (by decide))
  have hright := (complex_euler_product 7 (by decide)).mul ((multiples_product 1 (by decide)).pow 7)
  change _ * ιℂ (qEulerProduct (7 * 7)) = _
  rw [show (8 : ℕ) = 1 + 7 by decide, pow_add, pow_one]
  apply hleft.unique (hright.congr_fun ?_)
  intro n
  simp only [Function.comp_apply, one_mul, prod_rotation_factor z hz]
  by_cases h : 7 ∣ n + 1 <;> simp [h, mul_comm]

private noncomputable def parameterNumerator : ℤ⟦X⟧ :=
  -8 * eulerD ^ 4 - (eulerA ^ 3 * eulerB + eulerB ^ 3 * eulerC + eulerC ^ 3 * eulerA)

open Polynomial hiding X C in
private noncomputable def septic {K : Type*} [CommRing K] (t : K) : Polynomial K :=
  Polynomial.X ^ 7 + (7 * Polynomial.X ^ 6 + 21 * Polynomial.X ^ 5 +
    49 * Polynomial.X ^ 4 + 147 * Polynomial.X ^ 3 + 343 * Polynomial.X ^ 2 +
    343 * Polynomial.X +
    Polynomial.C t * (7 * Polynomial.X ^ 3 + 35 * Polynomial.X ^ 2 + 49 * Polynomial.X) -
    Polynomial.C (t ^ 2))

private theorem normalized_root {K : Type*} [Field K] [CharZero K] (φ : ℤ⟦X⟧ →+* K)
    (hn : φ eulerD ≠ 0) :
    (septic (φ parameterNumerator / φ eulerD ^ 4)).IsRoot (φ (qEulerProduct 1) / φ eulerD) := by
  obtain ⟨h, h₁, h₂, h₃⟩ := euler_component_relations
  replace h := congrArg φ h
  replace h₁ := congrArg φ h₁
  replace h₂ := congrArg φ h₂
  replace h₃ := congrArg φ h₃
  simp only [map_neg, map_pow, map_mul, map_zero, map_add, map_sub] at h h₁ h₂ h₃
  let d := φ eulerD
  let a := φ eulerA / d
  let b := φ eulerB / d
  let c := φ eulerC / d
  have hp := septic_equation a b c (by dsimp [a, b, c, d]; field_simp; linear_combination h)
    (by dsimp [a, b, c, d]; field_simp; linear_combination h₁)
    (by dsimp [a, b, c, d]; field_simp; linear_combination h₂)
    (by dsimp [a, b, c, d]; field_simp; linear_combination h₃)
  have hx : φ (qEulerProduct 1) / d = -1 + a + b + c := by
    rw [euler_four_classes, map_sub, map_add, map_add]
    dsimp [a, b, c, d]
    field_simp
    ring
  have ht : φ parameterNumerator / d ^ 4 = -8 - (a ^ 3 * b + b ^ 3 * c + c ^ 3 * a) := by
    simp only [parameterNumerator, map_sub, map_neg, map_ofNat, map_add, map_mul, map_pow]
    dsimp [a, b, c, d]
    field_simp
  change (septic (φ parameterNumerator / d ^ 4)).eval (φ (qEulerProduct 1) / d) = 0
  rw [hx, ht]
  simp only [septic, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul,
    Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_ofNat, Polynomial.eval_C]
  linear_combination hp

private theorem rescale_class {z : ℂ} (hz : z ^ 7 = 1) (r : ℕ) (f : ℤ⟦X⟧) (hf : InResidue r f) :
    rotate z f = C (z ^ r) * ιℂ f := by
  ext n
  simp only [rotate, RingHom.comp_apply, coeff_rescale, coeff_C_mul, coeff_map]
  by_cases hn : coeff n f = 0
  · simp [hn]
  · rw [pow_eq_pow_mod n hz, hf n hn, ← pow_eq_pow_mod r hz]

private theorem rotate_D {z : ℂ} (hz : z ^ 7 = 1) :
    rotate z eulerD = C (z ^ 2) * ιℂ eulerD := by
  apply rescale_class hz
  intro n hn
  have hi := slice_supported 2 (by decide) (qEulerProduct 1)
  rw [euler_slice_two] at hi
  exact hi n (by simpa [eulerD] using hn)

private theorem rotate_parameter {z : ℂ} (hz : z ^ 7 = 1) :
    rotate z parameterNumerator = C z * ιℂ parameterNumerator := by
  simp only [parameterNumerator, map_sub, map_mul, map_pow, map_neg, map_ofNat, map_add,
    rotate_D hz, rescale_class hz _ _ (slice_supported 5 (by decide) _),
    rescale_class hz _ _ (slice_supported 0 (by decide) _),
    rescale_class hz _ _ (slice_supported 1 (by decide) _)]
  simp only [pow_one, pow_zero, one_mul]
  have h := congrArg (PowerSeries.C (R := ℂ)) hz
  rw [map_pow, map_one] at h
  linear_combination (norm := ring_nf) (C z *
    (-8 * ιℂ eulerD ^ 4 - ιℂ eulerA ^ 3 * ιℂ eulerB * ((C z)^7 + 1) -
      ιℂ eulerC ^ 3 * ιℂ eulerA)) * h

private instance instCharZeroComplexSeries : CharZero ℂ⟦X⟧ :=
  (constantCoeff : ℂ⟦X⟧ →+* ℂ).charZero

private abbrev SeriesField := FractionRing (ℂ⟦X⟧)
private noncomputable abbrev embedC := algebraMap (ℂ⟦X⟧) SeriesField
private noncomputable abbrev embedZ := embedC.comp ιℂ

private theorem embedC_injective : Function.Injective embedC :=
  IsFractionRing.injective _ _

private theorem complexify_injective : Function.Injective ιℂ :=
  PowerSeries.map_injective (Int.castRingHom ℂ) Int.cast_injective

private theorem euler_ne {d : ℕ} (hd : 1 ≤ d) : qEulerProduct d ≠ 0 := by
  intro h
  simpa [h] using constantCoeff_qEulerProduct hd

private theorem eulerD_ne : eulerD ≠ 0 :=
  mul_ne_zero (pow_ne_zero 2 PowerSeries.X_ne_zero) (euler_ne (by decide))

private theorem rotate_injective {z : ℂ} (hz : z ≠ 0) : Function.Injective (rotate z) := by
  intro f g h
  apply complexify_injective
  ext n
  apply mul_left_cancel₀ (pow_ne_zero n hz)
  simpa only [rotate, RingHom.comp_apply, coeff_rescale] using congrArg (coeff n) h

private theorem parameter_leading : parameterNumerator ≠ - (X * qEulerProduct 7 ^ 4) := by
  intro h
  have h' := congrArg (coeff 1) h
  have first (f g : ℤ⟦X⟧) : coeff 1 (f * g) =
      constantCoeff f * coeff 1 g + coeff 1 f * constantCoeff g := by
    rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simp [Finset.sum_range_succ, coeff_zero_eq_constantCoeff_apply]
  simp only [parameterNumerator, map_sub, map_add, map_neg, pow_succ, pow_zero, one_mul,
    first, map_mul, eulerA, eulerB, eulerC, eulerD, ← coeff_zero_eq_constantCoeff_apply,
    slice, coeff_mk, qEulerProduct_one, coeff_pentagonalSeries_one] at h'
  norm_num [coeff_zero_eq_constantCoeff_apply, ← qEulerProduct_one, constantCoeff_qEulerProduct,
    first] at h'

private noncomputable abbrev twistEmb (z : ℂ) := embedC.comp (rotate z)
private noncomputable def xiRoot (z : ℂ) : SeriesField :=
  twistEmb z (qEulerProduct 1) / twistEmb z eulerD

private noncomputable def septicParameter : SeriesField :=
  embedZ parameterNumerator / embedZ eulerD ^ 4

private theorem xi_isRoot {z : ℂ} (hz : z ^ 7 = 1) :
    (septic septicParameter).IsRoot (xiRoot z) := by
  have hz0 : z ≠ 0 := by intro h; simp [h] at hz
  have hd := ((embedC_injective.comp (rotate_injective hz0)).ne eulerD_ne)
  have h := normalized_root (twistEmb z) (by
    simpa only [twistEmb, RingHom.comp_apply, Function.comp_apply, map_zero] using hd)
  change (septic (embedC (rotate z parameterNumerator) / (embedC (rotate z eulerD)) ^ 4)).IsRoot
    (xiRoot z) at h
  have hzC : embedC (C z) ≠ 0 := by
    simpa only [Function.comp_apply, map_zero] using
      (embedC_injective.comp (C_injective (R := ℂ))).ne hz0
  rw [rotate_parameter hz, rotate_D hz, map_mul, map_mul, mul_pow,
    ← map_pow, ← map_pow, ← pow_mul, show z ^ (2 * 4) = z from
      by rw [show 2 * 4 = 7 + 1 by decide, pow_succ, hz, one_mul],
    mul_div_mul_left _ _ hzC] at h
  exact h

private theorem xi_injective {z : ℂ} (hz : IsPrimitiveRoot z 7) :
    Function.Injective (fun i : Fin 7 => xiRoot (z ^ (i : ℕ))) := by
  intro i j hij
  have hpow (t : ℕ) : (z ^ t) ^ 7 = 1 := by rw [pow_right_comm, hz.pow_eq_one, one_pow]
  have hne (t : ℕ) : twistEmb (z ^ t) eulerD ≠ 0 := by
    simpa only [twistEmb, RingHom.comp_apply, Function.comp_apply, map_zero] using
      (embedC_injective.comp (rotate_injective (pow_ne_zero t (hz.ne_zero (by decide))))).ne
        eulerD_ne
  have hcross := (div_eq_div_iff (hne i) (hne j)).mp hij
  change embedC (rotate _ _) * embedC (rotate _ _) =
    embedC (rotate _ _) * embedC (rotate _ _) at hcross
  rw [← map_mul, ← map_mul, embedC_injective.eq_iff] at hcross
  change rotate _ (qEulerProduct 1) * rotate _ eulerD =
    rotate _ (qEulerProduct 1) * rotate _ eulerD at hcross
  rw [rotate_D (hpow _), rotate_D (hpow _),
    ← mul_assoc, ← mul_assoc, mul_left_inj' (by
      simpa only [Function.comp_apply, map_zero] using complexify_injective.ne eulerD_ne)] at hcross
  have hcoeff := congrArg constantCoeff hcross
  have hconst (v : ℂ) : constantCoeff (rotate v (qEulerProduct 1)) = 1 := by
    rw [← coeff_zero_eq_constantCoeff_apply]
    simp only [rotate, RingHom.comp_apply, coeff_rescale, coeff_map, pow_zero,
      one_mul, coeff_zero_eq_constantCoeff_apply, constantCoeff_qEulerProduct (by decide : 0 < 1),
      map_one]
  simp only [map_mul, hconst, constantCoeff_C, one_mul, ← pow_mul] at hcoeff
  have hm := (hz.isOfFinOrder (by decide)).pow_eq_pow_iff_modEq.mp hcoeff
  rw [← hz.eq_orderOf] at hm
  apply Fin.ext
  change (j : ℕ) * 2 % 7 = (i : ℕ) * 2 % 7 at hm
  omega

open Polynomial hiding X C in
private theorem seven_factors {K : Type*} [Field K] (p : Polynomial K) (x : Fin 7 → K)
    (hm : p.Monic) (hd : p.natDegree ≤ 7)
    (hinj : Function.Injective x) (hx : ∀ j, p.IsRoot (x j)) :
    (∏ j, ((Polynomial.X : Polynomial K) - Polynomial.C (x j))) = p := by
  symm
  apply eq_of_monic_of_dvd_of_natDegree_le
  · exact monic_prod_of_monic _ _ (fun j _ => monic_X_sub_C (x j))
  · exact hm
  · apply Finset.prod_dvd_of_coprime
    · intro i _ j _ hij
      exact isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr (hinj.ne hij)).isUnit
    · exact fun i _ => dvd_iff_isRoot.mpr (hx i)
  · rw [natDegree_prod_of_monic _ _ (fun j _ => monic_X_sub_C (x j))]
    simp only [natDegree_X_sub_C, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one]
    exact hd

private theorem roots_factor {z : ℂ} (hz : IsPrimitiveRoot z 7) :
    (∏ i : Fin 7, ((Polynomial.X : Polynomial SeriesField) - Polynomial.C (xiRoot (z ^ (i : ℕ))))) =
      septic septicParameter :=
  seven_factors _ _ (by apply Polynomial.monic_X_pow_add; compute_degree; decide)
    (by unfold septic; compute_degree) (xi_injective hz) (fun i => xi_isRoot (by
    rw [pow_right_comm, hz.pow_eq_one, one_pow]))

private theorem parameter_identity {z : ℂ} (hz : IsPrimitiveRoot z 7) :
    parameterNumerator = X * qEulerProduct 7 ^ 4 := by
  have h := congrArg (Polynomial.eval 0) (roots_factor hz)
  have hpow (j : ℕ) : (z ^ j) ^ 7 = 1 := by rw [pow_right_comm, hz.pow_eq_one, one_pow]
  have hD (j : Fin 7) : twistEmb (z ^ (j : ℕ)) eulerD =
      embedC (C (z ^ (2 * (j : ℕ)))) * embedZ eulerD := by
    simp only [twistEmb, RingHom.comp_apply, rotate_D (hpow _), map_mul, ← pow_mul,
      Nat.mul_comm (j : ℕ) 2, embedZ]
  have hrot : (∏ j : Fin 7, twistEmb (z ^ (j : ℕ)) (qEulerProduct 1)) *
      embedZ (qEulerProduct 49) = embedZ (qEulerProduct 7) ^ 8 := by
    rw [Fin.prod_univ_eq_prod_range (fun i => twistEmb (z ^ i) (qEulerProduct 1))]
    simpa only [twistEmb, embedZ, RingHom.comp_apply, map_mul, map_pow, map_prod] using
      congrArg embedC (product_euler_rotations z hz)
  have hden : (∏ j : Fin 7, twistEmb (z ^ (j : ℕ)) eulerD) = embedZ eulerD ^ 7 := by
    simp only [hD, Finset.prod_mul_distrib, ← map_prod, Finset.prod_pow_eq_pow_sum,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [show (∑ j : Fin 7, 2 * (j : ℕ)) = 7 * 6 by decide, pow_mul, hz.pow_eq_one]
    simp
  have h49 : embedZ (qEulerProduct 49) ≠ 0 := by
    simpa only [embedZ, RingHom.comp_apply, Function.comp_apply, map_zero] using
      (embedC_injective.comp complexify_injective).ne
      (euler_ne (d := 49) (by decide))
  have hd : embedZ eulerD ≠ 0 := by
    simpa only [embedZ, RingHom.comp_apply, Function.comp_apply, map_zero] using
      (embedC_injective.comp complexify_injective).ne eulerD_ne
  have hr : (∏ j : Fin 7, xiRoot (z ^ (j : ℕ))) = septicParameter ^ 2 := by
    norm_num [Polynomial.eval_prod, septic, Finset.prod_neg] at h
    exact h
  simp only [xiRoot, Finset.prod_div_distrib, hden, septicParameter] at hr
  field_simp at hr
  have hs : embedZ parameterNumerator ^ 2 * embedZ (qEulerProduct 49) =
      embedZ (qEulerProduct 7) ^ 8 * embedZ eulerD := by
    linear_combination -embedZ (qEulerProduct 49) * hr + embedZ eulerD * hrot
  change embedZ parameterNumerator ^ 2 * _ = _ * embedZ (X ^ 2 * qEulerProduct 49) at hs
  rw [map_mul, map_pow] at hs
  have hs' : embedZ (parameterNumerator ^ 2) = embedZ ((X * qEulerProduct 7 ^ 4) ^ 2) := by
    simp only [map_pow, map_mul]
    apply mul_right_cancel₀ (b := embedZ (qEulerProduct 49)) h49
    linear_combination hs
  have hh := (embedC_injective.comp complexify_injective) hs'
  exact (sq_eq_sq_iff_eq_or_eq_neg.mp hh).resolve_right parameter_leading

private theorem garvan_zero_of_small_column (s j : ℕ) (h : 7 * j < 2 * s) :
    garvanM s j = 0 := by
  induction s using Nat.strong_induction_on generalizing j with
  | ind s ih =>
    by_cases hs : s < 8
    · have T : ∀ s j : Fin 8, 7 * (j : ℕ) < 2 * (s : ℕ) → garvanM s j = 0 := by decide
      exact T ⟨s, hs⟩ ⟨j, by omega⟩ h
    obtain ⟨i, rfl⟩ : ∃ i, s = i + 8 := ⟨s - 8, by omega⟩
    match j with
    | 0 | 1 | 2 => rfl
    | u + 3 =>
      rw [garvanM_rec]
      repeat' rw [ih _ (by omega) _ (by omega)]

private def linearWeight : ℕ → ℕ
  | 1 => 49
  | 2 => 35
  | 3 => 7
  | _ => 0

private def quadraticWeight : ℕ → ℕ
  | 1 => 343
  | 2 => 343
  | 3 => 147
  | 4 => 49
  | 5 => 21
  | 6 => 7
  | 7 => 1
  | _ => 0

private def weight {K : Type*} [CommRing K] (t : K) (d : ℕ) : K :=
  linearWeight d * t + quadraticWeight d * t ^ 2

private theorem garvan_zero_of_large_column (s j : ℕ) (hj : 2 * s < j) : garvanM s j = 0 := by
  induction s using Nat.strong_induction_on generalizing j with
  | ind s ih =>
    by_cases hs : s < 8
    · by_cases h : j < 15
      · have tab : ∀ i : Fin 8, ∀ v : Fin 15, 2 * (i : ℕ) < v.val → garvanM i v = 0 := by decide
        exact tab ⟨s, hs⟩ ⟨j, h⟩ hj
      obtain ⟨v, rfl⟩ : ∃ v, j = v + 15 := ⟨j - 15, by omega⟩
      interval_cases s <;> rfl
    obtain ⟨i, rfl⟩ : ∃ i, s = i + 8 := ⟨s - 8, by omega⟩
    obtain ⟨v, rfl⟩ : ∃ v, j = v + 3 := ⟨j - 3, by omega⟩
    rw [garvanM_rec]
    repeat' rw [ih _ (by omega) _ (by omega)]

private def shiftedEntry (s j d : ℕ) := if d ≤ j then garvanM s (j - d) else 0

private def rowCorrection (s j : ℕ) :=
  s * ((if j = 1 then linearWeight s else 0) + (if j = 2 then quadraticWeight s else 0))

private def rowContribution (s j d : ℕ) :=
  if d < s then
    7 * linearWeight d * shiftedEntry (s - d) j 1 +
      7 * quadraticWeight d * shiftedEntry (s - d) j 2
  else 0

-- Newton's recurrence for the tabulated rows, continued by Garvan's recurrence.
private theorem entry_recurrence (s j : ℕ) (hs : 0 < s) :
    7 * garvanM s j = rowCorrection s j + ∑ i : Fin 7, rowContribution s j (i + 1) := by
  by_cases h : s < 8
  · by_cases hj : j < 15
    · have tab : ∀ u : Fin 8, ∀ v : Fin 15, 0 < u.val →
          7 * garvanM u v = rowCorrection u v + ∑ i : Fin 7, rowContribution u v (i + 1) := by
        decide
      exact tab ⟨s, h⟩ ⟨j, hj⟩ hs
    rw [garvan_zero_of_large_column _ _ (by omega)]
    have zero (i : Fin 7) : rowContribution s j (i + 1) = 0 := by
      unfold rowContribution
      split_ifs with hi
      · simp only [shiftedEntry, ite_eq_left (by omega : 1 ≤ j), ite_eq_left (by omega : 2 ≤ j),
          garvan_zero_of_large_column (s - (i + 1)) (j - 1) (by omega),
          garvan_zero_of_large_column (s - (i + 1)) (j - 2) (by omega), mul_zero, add_zero]
      · rfl
    simp [rowCorrection, zero, show j ≠ 1 by omega, show j ≠ 2 by omega]
  obtain ⟨u, rfl⟩ : ∃ u, s = u + 8 := ⟨s - 8, by omega⟩
  have narrow (a b : ℕ) (hn : 7 * b < 2 * a) : garvanM a b = 0 :=
    garvan_zero_of_small_column a b hn
  match j with
  | 0 | 1 | 2 =>
    simp (disch := omega) [garvanM, rowCorrection, rowContribution, shiftedEntry, Fin.sum_univ_succ,
      linearWeight, quadraticWeight, narrow]
  | v + 3 =>
    simp [garvanM_rec, rowCorrection, rowContribution, shiftedEntry, Fin.sum_univ_succ,
      linearWeight, quadraticWeight]
    ring

private noncomputable def row (s : ℕ) : Polynomial ℤ :=
  ∑ j ∈ Finset.Icc 1 (2 * s), Polynomial.monomial j (garvanM s j : ℤ)

private theorem row_coeff (s j : ℕ) (hs : 0 < s) : (row s).coeff j = garvanM s j := by
  classical
  simp only [row, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Finsupp.single_apply]
  by_cases h : j ∈ Finset.Icc 1 (2 * s)
  · simp [h]
  · rw [Finset.mem_Icc] at h
    have hz : garvanM s j = 0 := by
      by_cases hj : j = 0
      · exact garvan_zero_of_small_column _ _ (by omega)
      · exact garvan_zero_of_large_column _ _ (by omega)
    simp [Finset.mem_Icc, h, hz]

private theorem coeff_mul_weight (p : Polynomial ℤ) (d j : ℕ) :
    (p * weight Polynomial.X d).coeff j =
      linearWeight d * (if 1 ≤ j then p.coeff (j - 1) else 0) +
      quadraticWeight d * (if 2 ≤ j then p.coeff (j - 2) else 0) := by
  have h : p * weight Polynomial.X d =
      Polynomial.C (linearWeight d : ℤ) * p * Polynomial.X ^ 1 +
      Polynomial.C (quadraticWeight d : ℤ) * p * Polynomial.X ^ 2 := by
    simp only [weight, Polynomial.C_eq_natCast, pow_one]
    ring
  rw [h]
  simp only [Polynomial.coeff_add, Polynomial.coeff_mul_X_pow', Polynomial.coeff_C_mul]
  split_ifs <;> ring

private theorem row_recurrence (s : ℕ) (hs : 0 < s) :
    (7 : Polynomial ℤ) * row s = (s : Polynomial ℤ) * weight Polynomial.X s +
      ∑ i : Fin 7, if i.val + 1 < s then
        7 * (row (s - (i.val + 1)) * weight Polynomial.X (i.val + 1)) else 0 := by
  ext j
  have cc (a : ℕ) (p : Polynomial ℤ) : ((a : Polynomial ℤ) * p).coeff j = a * p.coeff j := by
    rw [← Polynomial.C_eq_natCast (R := ℤ), Polynomial.coeff_C_mul]
  have hc : ((s : Polynomial ℤ) * weight Polynomial.X s).coeff j = (rowCorrection s j : ℤ) := by
    rw [coeff_mul_weight, ← Polynomial.C_eq_natCast (R := ℤ)]
    simp only [rowCorrection, Nat.cast_mul, Nat.cast_add, Nat.cast_ite, Nat.cast_zero,
      Polynomial.coeff_C]
    split_ifs <;> first | omega | ring
  have step (i : Fin 7) :
      (if i.val + 1 < s then 7 * (row (s - (i.val + 1)) * weight Polynomial.X (i.val + 1))
        else 0 : Polynomial ℤ).coeff j = (rowContribution s j (i + 1) : ℤ) := by
    simp only [rowContribution, shiftedEntry]
    by_cases hi : i.val + 1 < s
    · rw [ite_eq_left hi, ite_eq_left hi, show (7 : Polynomial ℤ) = (7 : ℕ) by rfl, cc,
        coeff_mul_weight]
      simp only [row_coeff _ _ (by omega : 0 < s - (i + 1)), Nat.cast_add, Nat.cast_mul,
        Nat.cast_ite, Nat.cast_zero, Nat.cast_ofNat]
      split_ifs <;> ring
    · simp [hi]
  rw [show (7 : Polynomial ℤ) = (7 : ℕ) by rfl, cc, row_coeff _ _ hs, Polynomial.coeff_add,
    hc, Polynomial.finsetSum_coeff]
  have he := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ => step i)
  norm_num only [Nat.cast_ofNat]
  rw [he]
  exact_mod_cast entry_recurrence s j hs

private theorem partitions_cancel : partitions * qEulerProduct 1 = 1 := by
  rw [qEulerProduct_one]
  exact mk_partitionFunction_mul_pentagonalSeries

private theorem expand_euler_seven : expand 7 (by decide) (qEulerProduct 1) = qEulerProduct 7 :=
  expand_qEulerProduct 7 1 (by decide) (by decide)

private theorem expand_euler_fortyNine :
    expand 7 (by decide) (qEulerProduct 7) = qEulerProduct 49 :=
  expand_qEulerProduct 7 7 (by decide) (by decide)

private theorem expand_parameter_inverse {z : ℂ} (hz : IsPrimitiveRoot z 7) :
    septicParameter * embedZ (expand 7 (by decide) modularParameter) = 1 := by
  have hd : embedZ eulerD ≠ 0 := by
    simpa only [embedZ, RingHom.comp_apply, Function.comp_apply, map_zero] using
      (embedC_injective.comp complexify_injective).ne eulerD_ne
  have hp : qEulerProduct 7 * expand 7 (by decide) partitions = 1 := by
    rw [← expand_euler_seven, ← map_mul, mul_comm, partitions_cancel, map_one]
  rw [septicParameter, div_mul_eq_mul_div, div_eq_iff (pow_ne_zero _ hd), one_mul,
    ← map_pow, ← map_mul]
  congr 1
  rw [parameter_identity hz]
  simp only [modularParameter, map_mul, map_pow, expand_X, expand_euler_fortyNine, eulerD]
  have hh := congrArg (fun p : ℤ⟦X⟧ => p ^ 4) hp
  simp only [mul_pow, one_pow] at hh
  linear_combination X ^ 8 * qEulerProduct 49 ^ 4 * hh

private theorem twist_inverse {z : ℂ} (hz : z ≠ 0) :
    xiRoot z * twistEmb z etaRatio = 1 := by
  have hd : twistEmb z eulerD ≠ 0 := by
    simpa only [twistEmb, RingHom.comp_apply, Function.comp_apply, map_zero] using
      (embedC_injective.comp (rotate_injective hz)).ne eulerD_ne
  change twistEmb z (qEulerProduct 1) / twistEmb z eulerD *
    twistEmb z (eulerD * partitions) = 1
  rw [map_mul, div_mul_eq_mul_div, div_eq_iff hd, one_mul]
  have h := congrArg (twistEmb z) partitions_cancel
  rw [map_mul, map_one] at h
  linear_combination twistEmb z eulerD * h

private theorem rotation_sum {z : ℂ} (hz : IsPrimitiveRoot z 7) (f : ℤ⟦X⟧) :
    (∑ i : Fin 7, rotate (z ^ (i : ℕ)) f) =
      C (7 : ℂ) * ιℂ (expand 7 (by decide) (selectCoeffs 7 0 f)) := by
  ext n
  rw [map_sum, coeff_C_mul]
  simp only [rotate, RingHom.comp_apply, coeff_rescale, coeff_map,
    ← Finset.sum_mul, pow_right_comm z _ n]
  rw [Fin.sum_univ_eq_sum_range (fun i => (z ^ n) ^ i)]
  by_cases h : 7 ∣ n
  · obtain ⟨m, rfl⟩ := h
    simp [pow_mul, hz.pow_eq_one, coeff_expand_mul, coeff_select]
  · have hp := hz.pow_of_coprime n ((Nat.prime_seven.coprime_iff_not_dvd.mpr h).symm)
    rw [hp.geom_sum_eq_zero (by decide), coeff_expand_of_not_dvd 7 (by decide) _ h]
    simp

private noncomputable def reciprocalSeptic {K : Type*} [CommRing K] (t : K) : Polynomial K :=
  Polynomial.X ^ 7 +
    (Polynomial.monomial 6 (-weight t 1) + Polynomial.monomial 5 (-weight t 2) +
      Polynomial.monomial 4 (-weight t 3) + Polynomial.monomial 3 (-weight t 4) +
      Polynomial.monomial 2 (-weight t 5) + Polynomial.monomial 1 (-weight t 6) +
      Polynomial.monomial 0 (-weight t 7))

private theorem reciprocal_root {K : Type*} [Field K] {x y t u : K}
    (hx : (septic t).IsRoot x) (hxy : x * y = 1) (htu : t * u = 1) :
    (reciprocalSeptic u).IsRoot y := by
  have hy : y ≠ 0 := by intro h; simp [h] at hxy
  have hu : u ≠ 0 := by intro h; simp [h] at htu
  rw [← eq_div_iff hy] at hxy
  rw [← eq_div_iff hu] at htu
  subst x t
  change (septic _).eval _ = 0 at hx
  simp only [septic, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul,
    Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_ofNat, Polynomial.eval_C] at hx
  field_simp at hx
  change (reciprocalSeptic u).eval y = 0
  simp [reciprocalSeptic, Polynomial.eval_monomial, weight, linearWeight, quadraticWeight]
  linear_combination -hx

private theorem diagonal_charpoly {z : ℂ} (hz : IsPrimitiveRoot z 7) :
    (Matrix.diagonal (fun i : Fin 7 => twistEmb (z ^ (i : ℕ)) etaRatio)).charpoly =
      reciprocalSeptic (embedZ (expand 7 (by decide) modularParameter)) := by
  have inv (i : Fin 7) := twist_inverse (pow_ne_zero (i : ℕ) (hz.ne_zero (by decide)))
  rw [Matrix.charpoly_diagonal]
  apply seven_factors
  · apply Polynomial.monic_X_pow_add
    compute_degree
    decide
  · unfold reciprocalSeptic
    compute_degree
  · intro i j hij
    apply xi_injective hz
    have h := inv i
    change twistEmb _ etaRatio = twistEmb _ etaRatio at hij
    rw [hij] at h
    exact mul_right_cancel₀ (right_ne_zero_of_mul_eq_one (inv j)) (h.trans (inv j).symm)
  · intro i
    exact reciprocal_root (xi_isRoot (z := z ^ (i : ℕ)) (by
      rw [pow_right_comm, hz.pow_eq_one, one_pow])) (inv i) (expand_parameter_inverse hz)

private theorem weight_vanishes {K : Type*} [CommRing K] (t : K) (d : ℕ) (h : 7 < d) :
    weight t d = 0 := by
  obtain ⟨i, rfl⟩ : ∃ i, d = i + 8 := ⟨d - 8, by omega⟩
  simp [weight, linearWeight, quadraticWeight]

open MathlibExt.LinearAlgebra.TraceNewtonWanted.LinearAlgebra.TraceNewton in
private theorem descending_coeff {K : Type*} [Field K] (A : Matrix (Fin 7) (Fin 7) K) (t : K)
    (h : A.charpoly = reciprocalSeptic t) (d : ℕ) :
    charpolyDescendingCoeff A d = if d = 0 then 1 else -weight t d := by
  simp only [charpolyDescendingCoeff, Fintype.card_fin, h]
  by_cases hd : d ≤ 7
  · interval_cases d <;>
      norm_num [reciprocalSeptic, Polynomial.coeff_add, Polynomial.coeff_X_pow,
        Polynomial.coeff_monomial, Finsupp.single_apply]
  · simp [hd, show d ≠ 0 by omega, weight_vanishes t d (by omega)]

private theorem newton_convolution {K : Type*} [Field K] (t : K) (f : ℕ → K) (s : ℕ) :
    (∑ j ∈ Finset.Icc 1 (s + 1), f j * (if s + 1 - j = 0 then 1 else -weight t (s + 1 - j))) =
      f (s + 1) - ∑ i : Fin 7, if i.val + 1 < s + 1 then
        f (s + 1 - (i.val + 1)) * weight t (i + 1) else 0 := by
  let term (i : ℕ) := f (s + 1 - (i + 1)) * weight t (i + 1)
  have cutoff : (∑ i ∈ Finset.range s, term i) =
      ∑ i : Fin 7, if i.val < s then term i else 0 := by
    rw [Fin.sum_univ_eq_sum_range (fun i => if i < s then term i else 0)]
    calc
      _ = ∑ i ∈ Finset.range s, if i < s then term i else 0 := by
        exact Finset.sum_congr rfl fun i hi => (ite_eq_left (Finset.mem_range.mp hi)).symm
      _ = _ := by
        rcases le_total s 7 with h | h
        · apply Finset.sum_subset (Finset.range_mono h)
          intro i _ hi
          exact ite_eq_right (fun h' => hi (Finset.mem_range.mpr h'))
        · symm
          apply Finset.sum_subset (Finset.range_mono h)
          intro i _ hi
          have hn : 7 ≤ i := by simpa using hi
          simp [term, weight_vanishes t (i + 1) (by omega)]
  rw [← Finset.Ico_succ_right_eq_Icc, Finset.sum_Ico_eq_sum_range]
  rw [show Order.succ (s + 1) - 1 = s + 1 by rfl, ← Finset.sum_range_reflect _ (s + 1)]
  calc
    _ = ∑ j ∈ Finset.range (s + 1), f (s + 1 - j) * (if j = 0 then 1 else -weight t j) := by
      apply Finset.sum_congr rfl
      intro j hj
      have hj' := Finset.mem_range.mp hj
      rw [show 1 + (s + 1 - 1 - j) = s + 1 - j by omega,
        show s + 1 - (s + 1 - j) = j by omega]
    _ = _ := by
      rw [Finset.sum_range_succ']
      simp only [Nat.add_one_ne_zero, ite_false, mul_neg, Finset.sum_neg_distrib, Nat.sub_zero,
        ite_true, mul_one, Nat.add_lt_add_iff_right]
      change -(∑ i ∈ Finset.range s, term i) + f (s + 1) = _
      rw [cutoff]
      ring

open MathlibExt.LinearAlgebra.TraceNewtonWanted.LinearAlgebra.TraceNewton in
private theorem trace_rows {K : Type*} [Field K] (A : Matrix (Fin 7) (Fin 7) K) (t : K)
    (hA : A.charpoly = reciprocalSeptic t) (s : ℕ) (hs : 0 < s) :
    (A ^ s).trace = 7 * Polynomial.eval₂ (Int.castRingHom K) t (row s) := by
  let ev := Polynomial.eval₂RingHom (Int.castRingHom K) t
  have ew (d : ℕ) : ev (weight Polynomial.X d) = weight t d := by
    simp [ev, weight]
  induction s using Nat.strong_induction_on with
  | ind s ih =>
    obtain ⟨l, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hs.ne'
    have h := trace_cayley_hamilton_newton A hs
    simp_rw [descending_coeff A t hA] at h
    rw [newton_convolution] at h
    simp only [Nat.add_one_ne_zero, ite_false, mul_neg] at h
    have hr := congrArg ev (row_recurrence (l + 1) hs)
    simp only [map_mul, map_natCast, map_ofNat, map_add, map_sum, apply_ite ev, map_zero, ew] at hr
    have he (i : Fin 7) (hi : i.val + 1 < l + 1) :
        (A ^ (l + 1 - (i.val + 1))).trace = 7 * ev (row (l + 1 - (i.val + 1))) :=
      ih _ (by omega) (by omega)
    have eqsum : (∑ i : Fin 7, if i.val + 1 < l + 1 then
        (A ^ (l + 1 - (i.val + 1))).trace * weight t (i + 1) else 0) =
        ∑ i : Fin 7, if i.val + 1 < l + 1 then
          7 * (ev (row (l + 1 - (i.val + 1))) * weight t (i + 1)) else 0 := by
      apply Finset.sum_congr rfl
      intro i _
      split_ifs with hi
      · rw [he i hi, mul_assoc]
      · rfl
    rw [eqsum] at h
    change _ = 7 * ev (row (l + 1))
    linear_combination h - hr

private theorem huffing_formula (s : ℕ) (hs : 0 < s) :
    selectCoeffs 7 0 (etaRatio ^ s) =
      ∑ j ∈ Finset.Icc 1 (2 * s), C (garvanM s j : ℤ) * modularParameter ^ j := by
  let z := Complex.exp (2 * Real.pi * Complex.I / 7)
  have hz : IsPrimitiveRoot z 7 := Complex.isPrimitiveRoot_exp 7 (by decide)
  let y (i : Fin 7) := twistEmb (z ^ (i : ℕ)) etaRatio
  let T := embedZ (expand 7 (by decide) modularParameter)
  have h := trace_rows (Matrix.diagonal y) T (diagonal_charpoly hz) s hs
  have ht : ((Matrix.diagonal y) ^ s).trace =
      7 * embedZ (expand 7 (by decide) (selectCoeffs 7 0 (etaRatio ^ s))) := by
    have rot := congrArg embedC (rotation_sum hz (etaRatio ^ s))
    simpa only [Matrix.diagonal_pow, Matrix.trace_diagonal, Pi.pow_apply, y, twistEmb, embedZ,
      RingHom.comp_apply, map_mul, map_sum, map_pow, map_ofNat] using rot
  rw [ht] at h
  have he : Polynomial.eval₂ (Int.castRingHom SeriesField) T (row s) =
      embedZ (expand 7 (by decide)
        (∑ j ∈ Finset.Icc 1 (2 * s), C (garvanM s j : ℤ) * modularParameter ^ j)) := by
    simp only [row, Polynomial.eval₂_finsetSum, Polynomial.eval₂_monomial, map_sum, map_mul,
      map_pow, T, map_natCast]
  rw [he] at h
  have g := complexify_injective (embedC_injective (mul_left_cancel₀ (by norm_num : (7 :
    SeriesField) ≠ 0) h))
  ext n
  simpa only [coeff_expand_mul] using congrArg (coeff (7 * n)) g

private theorem clear_term (i j a b : ℕ) (hij : i < j) (hi : 1 ≤ i) (ha : a ≤ 2) (hb : b ≤ 2) :
    modularParameter ^ j * qEulerProduct 1 ^ (4 * i - b) =
      X ^ (i + 1) * qEulerProduct 7 ^ (4 * i + a) * etaTerm b a (j - i) := by
  have hx : X ^ j = (X : ℤ⟦X⟧) ^ (i + 1) * X ^ (j - i - 1) := by
    rw [← pow_add]; congr 1; omega
  have hf : qEulerProduct 7 ^ (4 * j) =
      qEulerProduct 7 ^ (4 * i + a) * qEulerProduct 7 ^ (4 * (j - i) - a) := by
    rw [← pow_add]; congr 1; omega
  have hcancel : partitions ^ (4 * j) * qEulerProduct 1 ^ (4 * i - b) =
      partitions ^ (4 * (j - i) + b) := by
    rw [show 4 * j = (4 * (j - i) + b) + (4 * i - b) by omega, pow_add,
      mul_assoc, ← mul_pow, partitions_cancel, one_pow, mul_one]
  simp only [modularParameter, etaTerm, mul_pow, ← pow_mul]
  rw [hx, hf, ← hcancel]
  ring

private theorem extract_term {a b i : ℕ} (hi : 1 ≤ i)
    (ha : a ≤ 2) (hb : b ≤ 2) :
    selectCoeffs 7 (6 - 2 * a) (etaTerm a b i) =
      ∑ j ∈ Finset.Icc 1 (2 * (4 * i + a)),
        C (garvanM (4 * i + a) j : ℤ) * etaTerm b a (j - i) := by
  let s := 4 * i + a
  let r := 6 - 2 * a
  have hr : r < 7 := by dsimp [r]; omega
  have hx : (X ^ (7 * (i + 1) - r) * etaTerm a b i) * qEulerProduct 49 ^ s =
      etaRatio ^ s * qEulerProduct 7 ^ (4 * i - b) := by
    have he : 7 * (i + 1) - r + (i - 1) = 2 * s := by dsimp [s, r]; omega
    unfold etaTerm etaRatio
    simp only [mul_pow, ← pow_mul, ← he, pow_add]
    dsimp [s]
    ring
  have h := congrArg (selectCoeffs 7 0) hx
  have h49 : qEulerProduct 49 ^ s = expand 7 (by decide) (qEulerProduct 7 ^ s) := by
    rw [map_pow, expand_euler_fortyNine]
  have h7 : qEulerProduct 7 ^ (4 * i - b) =
      expand 7 (by decide) (qEulerProduct 1 ^ (4 * i - b)) := by rw [map_pow, expand_euler_seven]
  rw [h49, h7, select_mul_expanded (by decide : 0 < 7), select_shift hr,
    select_mul_expanded (by decide : 0 < 7), huffing_formula s (by dsimp [s]; omega),
    Finset.sum_mul] at h
  have hn : qEulerProduct 7 ≠ 0 := by
    intro h0
    have hv := constantCoeff_qEulerProduct (k := 7) (by decide)
    simp [h0] at hv
  refine mul_left_cancel₀ (mul_ne_zero (pow_ne_zero (i + 1) PowerSeries.X_ne_zero)
    (pow_ne_zero s hn)) ?_
  change (X ^ (i + 1) * qEulerProduct 7 ^ s) * selectCoeffs 7 r _ = _
  rw [mul_right_comm (X ^ (i + 1)), h, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  by_cases hij : i < j
  · have hh := clear_term i j a b hij hi ha hb
    dsimp [s]
    linear_combination (C (garvanM (4 * i + a) j : ℤ)) * hh
  · have hz := garvan_zero_of_small_column s j (by dsimp [s]; omega)
    change garvanM (4 * i + a) j = 0 at hz
    simp [s, hz]

-- The constant contribution is tracked separately from the index-dependent bound.
private inductive DivisibleExpansion (e a b : ℕ) : ℤ⟦X⟧ → Prop where
  | zero : DivisibleExpansion e a b 0
  | term (i c : ℕ) (hi : 1 ≤ i) (hc : 7 ^ (e + (7 * i - 7) / 4) ∣ c) :
    DivisibleExpansion e a b (C (c : ℤ) * etaTerm a b i)
  | add {f g} : DivisibleExpansion e a b f → DivisibleExpansion e a b g →
    DivisibleExpansion e a b (f + g)

private theorem sum_expansions {ι : Type*} {e a b : ℕ} (S : Finset ι) (f : ι → ℤ⟦X⟧)
    (h : ∀ i ∈ S, DivisibleExpansion e a b (f i)) : DivisibleExpansion e a b (∑ i ∈ S, f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using DivisibleExpansion.zero
  | insert x S hx ih =>
    rw [Finset.sum_insert hx]
    exact .add (h x (Finset.mem_insert_self ..)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

private theorem select_C_mul (d r : ℕ) (v : ℤ) (f : ℤ⟦X⟧) :
    selectCoeffs d r (C v * f) = C v * selectCoeffs d r f := by
  ext n
  simp only [coeff_select, coeff_C_mul]

private theorem expansion_step {e a b : ℕ} {f : ℤ⟦X⟧}
    (hf : DivisibleExpansion e a b f) (ha : a ≤ 2) (hb : b ≤ 2) :
    DivisibleExpansion (e + (if a = 0 then 1 else 0)) b a (selectCoeffs 7 (6 - 2 * a) f) := by
  induction hf with
  | zero => rw [map_zero]; exact .zero
  | add _ _ hf hg => rw [map_add]; exact .add hf hg
  | term i c hi hc =>
    rw [select_C_mul, extract_term hi ha hb, Finset.mul_sum]
    apply sum_expansions
    intro j _
    by_cases hij : i < j
    · rw [← mul_assoc, ← map_mul, ← Nat.cast_mul]
      apply DivisibleExpansion.term _ _ (by omega)
      let u := j - i
      have hu : 1 ≤ u := by dsimp [u]; omega
      have hj : j = i + u := by dsimp [u]; omega
      have hm := (seven_pow_dvd_garvanM (4 * i + a) j (by omega) (by omega)).1
      apply dvd_trans _ (mul_dvd_mul hc hm)
      rw [← pow_add]
      apply pow_dvd_pow
      have bound (v : ℕ) (hv : 1 ≤ v) :
          (if a = 0 then 1 else 0) + (7 * v - 7) / 4 ≤
            (7 * i - 7) / 4 + (7 * v - i - 2 * a - 1) / 4 := by
        rcases eq_or_lt_of_le hi with rfl | hi' <;> split <;> omega
      have heq : 7 * j - 2 * (4 * i + a) - 1 = 7 * u - i - 2 * a - 1 := by omega
      rw [heq]
      have hh := bound u hu
      omega
    · have hz := garvan_zero_of_small_column (4 * i + a) j (by omega)
      simp only [hz, Nat.cast_zero, map_zero, zero_mul, mul_zero]
      exact .zero

private theorem select_partitions_five :
    DivisibleExpansion 1 0 1 (selectCoeffs 7 5 partitions) := by
  have h := huffing_formula 1 (by decide)
  have hI : Finset.Icc 1 (2 * 1) = ({1, 2} : Finset ℕ) := by decide
  have hx : etaRatio = (X ^ (7 * (0 + 1) - 5) * partitions) *
      expand 7 (by decide) (qEulerProduct 7) := by
    rw [expand_euler_fortyNine]
    unfold etaRatio
    ring
  rw [pow_one, hx, select_mul_expanded (by decide : 0 < 7), select_shift (by decide : 5 < 7),
    hI, Finset.sum_insert (by decide), Finset.sum_singleton, garvanM_one.1,
    garvanM_one.2] at h
  have h₇ : qEulerProduct 7 ≠ 0 := by
    intro h0
    have hv := constantCoeff_qEulerProduct (k := 7) (by decide)
    simp [h0] at hv
  have hf : selectCoeffs 7 5 partitions =
      C (7 : ℤ) * etaTerm 0 1 1 + C (49 : ℤ) * etaTerm 0 1 2 := by
    apply mul_right_cancel₀ (b := X * qEulerProduct 7) (mul_ne_zero PowerSeries.X_ne_zero h₇)
    calc
      _ = _ := (show (selectCoeffs 7 5 partitions) * (X * qEulerProduct 7) =
          (X ^ (0 + 1) * selectCoeffs 7 5 partitions) * qEulerProduct 7 by ring)
      _ = _ := h
      _ = _ := by unfold modularParameter etaTerm; norm_num; ring
  rw [hf]
  exact .add (.term 1 7 (by decide) (by decide)) (.term 2 49 (by decide) (by decide))

private theorem expansion_mul_partitions {e a b : ℕ} {f : ℤ⟦X⟧}
    (hf : DivisibleExpansion e a b f) : DivisibleExpansion e (a + 1) b (f * partitions) := by
  induction hf with
  | zero => simp only [zero_mul]; exact .zero
  | add _ _ hf hg => rw [add_mul]; exact .add hf hg
  | term i c hi hc =>
    convert DivisibleExpansion.term (e := e) (a := a + 1) (b := b) i c hi hc using 1
    unfold etaTerm
    rw [← Nat.add_assoc, pow_succ]
    ring

private theorem expansion_mul_expanded_partitions {e a b : ℕ} {f : ℤ⟦X⟧}
    (hf : DivisibleExpansion e a b f) (hb : b ≤ 2) :
    DivisibleExpansion e a (b + 1) (f * expand 7 (by decide) partitions) := by
  have he : qEulerProduct 7 * expand 7 (by decide) partitions = 1 := by
    rw [← expand_euler_seven, ← map_mul, mul_comm, partitions_cancel, map_one]
  induction hf with
  | zero => simp only [zero_mul]; exact .zero
  | add _ _ hf hg => rw [add_mul]; exact .add hf hg
  | term i c hi hc =>
    convert DivisibleExpansion.term (e := e) (a := a) (b := b + 1) i c hi hc using 1
    unfold etaTerm
    rw [show 4 * i - b = (4 * i - (b + 1)) + 1 by omega, pow_succ]
    linear_combination C (c : ℤ) * X ^ (i - 1) * qEulerProduct 7 ^ (4 * i - (b + 1)) *
      partitions ^ (4 * i + a) * he

private theorem select_offset (s ℓ c c' d : ℕ) (hd : 7 * c' = 24 * d + c) (f : ℤ⟦X⟧) :
    selectCoeffs 7 d (selectCoeffs s ((c * s + ℓ + 1) / 24) f) =
      selectCoeffs (s * 7) ((c' * (s * 7) + ℓ + 1) / 24) f := by
  rw [select_composition]
  have h : c' * (s * 7) + ℓ + 1 = (c * s + ℓ + 1) + (s * d) * 24 := by
    calc
      _ = (7 * c') * s + ℓ + 1 := by ring
      _ = _ := by rw [hd]; ring
  rw [h, Nat.add_mul_div_right _ _ (by decide : 0 < 24), Nat.add_comm (s * d)]

private theorem ordinary_expansion (k : ℕ) (hk : 1 ≤ k) :
    let s := 7 ^ (2 * k - 1)
    DivisibleExpansion k 0 1 (selectCoeffs s ((17 * s + 0 + 1) / 24) partitions) := by
  induction k, hk using Nat.le_induction with
  | base => exact select_partitions_five
  | succ k hk ih =>
    let s := 7 ^ (2 * k - 1)
    have he : 7 ^ (2 * (k + 1) - 1) = s * 7 * 7 := by
      dsimp [s]
      rw [show 2 * (k + 1) - 1 = (2 * k - 1) + 1 + 1 by omega, pow_succ, pow_succ]
    change DivisibleExpansion k 0 1 (selectCoeffs s _ partitions) at ih
    have h' := expansion_step ih (by decide) (by decide)
    change DivisibleExpansion (k + 1) 1 0
      (selectCoeffs 7 6 (selectCoeffs s ((17 * s + 0 + 1) / 24) partitions)) at h'
    rw [select_offset s 0 17 23 6 (by decide)] at h'
    have h'' := expansion_step h' (by decide) (by decide)
    change DivisibleExpansion (k + 1) 0 1 (selectCoeffs 7 4 _) at h''
    rw [select_offset (s * 7) 0 23 17 4 (by decide)] at h''
    dsimp only
    rwa [he]

private theorem progression_eq (s ℓ c : ℕ) :
    progression s ℓ c = selectCoeffs s ((c * s + ℓ + 1) / 24)
      (mk fun n => (twoColorMultiplePartitionCount ℓ n : ℤ)) := by
  ext n
  simp only [progression, coeff_mk, coeff_select, shiftedIndex]

private theorem progression_step (s ℓ c c' d : ℕ) (hd : 7 * c' = 24 * d + c) :
    selectCoeffs 7 d (progression s ℓ c) = progression (s * 7) ℓ c' := by
  simp only [progression_eq, select_offset s ℓ c c' d hd]

private theorem start_expansions (k : ℕ) (hk : 1 ≤ k) :
    let s := 7 ^ (2 * k - 1)
    DivisibleExpansion k 1 1 (progression s s 16) ∧
      DivisibleExpansion k 0 2 (progression s (s * 7) 10) := by
  let s := 7 ^ (2 * k - 1)
  have hs : 0 < s := pow_pos (by decide) _
  have hr : (17 * s + 0 + 1) / 24 < s := by omega
  have h := ordinary_expansion k hk
  change DivisibleExpansion k 0 1 (selectCoeffs s _ partitions) at h
  constructor
  · change DivisibleExpansion k 1 1 (progression s s 16)
    rw [progression_eq, count_generation s hs, show 16 * s + s = 17 * s + 0 by omega,
      select_mul_expanded hr]
    exact expansion_mul_partitions h
  · change DivisibleExpansion k 0 2 (progression s (s * 7) 10)
    rw [progression_eq, count_generation _ (by positivity),
      show 10 * s + s * 7 = 17 * s + 0 by omega, expand_mul, select_mul_expanded hr]
    · exact expansion_mul_expanded_partitions h (by decide)
    · exact hs.ne'

private theorem odd_expansion (k β : ℕ) (hk : 1 ≤ k) :
    DivisibleExpansion k 1 1 (progression (7 ^ (2 * k + β - 1)) (7 ^ (2 * k - 1)) 16) := by
  induction β with
  | zero => exact (start_expansions k hk).1
  | succ β ih =>
    have hs := expansion_step ih (by decide) (by decide)
    change DivisibleExpansion k 1 1 (selectCoeffs 7 4 _) at hs
    rw [progression_step _ _ 16 16 4 (by decide)] at hs
    rwa [show 2 * k + (β + 1) - 1 = (2 * k + β - 1) + 1 by omega, pow_succ]

private theorem even_expansions (k β : ℕ) (hk : 1 ≤ k) :
    let ℓ := 7 ^ (2 * k)
    DivisibleExpansion (k + β) 0 2 (progression (7 ^ (2 * k + 2 * β - 1)) ℓ 10) ∧
      DivisibleExpansion (k + β + 1) 2 0 (progression (7 ^ (2 * k + 2 * β)) ℓ 22) := by
  let ℓ := 7 ^ (2 * k)
  have next (t : ℕ) (h : DivisibleExpansion (k + t) 0 2
      (progression (7 ^ (2 * k + 2 * t - 1)) ℓ 10)) :
      DivisibleExpansion (k + t + 1) 2 0 (progression (7 ^ (2 * k + 2 * t)) ℓ 22) := by
    have h' := expansion_step h (by decide) (by decide)
    change DivisibleExpansion (k + t + 1) 2 0 (selectCoeffs 7 6 _) at h'
    rw [progression_step _ _ 10 22 6 (by decide), ← pow_succ,
      show 2 * k + 2 * t - 1 + 1 = 2 * k + 2 * t by omega] at h'
    exact h'
  suffices h : DivisibleExpansion (k + β) 0 2
      (progression (7 ^ (2 * k + 2 * β - 1)) ℓ 10) from ⟨h, next β h⟩
  induction β with
  | zero =>
    have h := (start_expansions k hk).2
    rw [← pow_succ, show 2 * k - 1 + 1 = 2 * k by omega] at h
    simpa [ℓ] using h
  | succ β ih =>
    have h' := expansion_step (next β ih) (by decide) (by decide)
    change DivisibleExpansion (k + β + 1) 0 2 (selectCoeffs 7 2 _) at h'
    rw [progression_step _ _ 22 10 2 (by decide), ← pow_succ] at h'
    rwa [show 2 * k + 2 * (β + 1) - 1 = (2 * k + 2 * β) + 1 by omega]

private theorem divisible_coeff {e a b : ℕ} {f : ℤ⟦X⟧} (hf : DivisibleExpansion e a b f)
    (n : ℕ) : (7 : ℤ) ^ e ∣ coeff n f := by
  induction hf with
  | zero => simp
  | add _ _ h₁ h₂ => simpa only [map_add] using dvd_add h₁ h₂
  | term i c _ hc =>
    rw [coeff_C_mul]
    apply dvd_mul_of_dvd_left
    exact_mod_cast dvd_trans (pow_dvd_pow 7 (Nat.le_add_right ..)) hc

private theorem divisible_residue {e : ℕ} {f : ℤ⟦X⟧} (hf : DivisibleExpansion e 2 0 f)
    (n r : ℕ) (hr : r ∈ ({3, 4, 6} : Finset ℕ)) :
    (7 : ℤ) ^ (e + 1) ∣ coeff (7 * n + r) f := by
  induction hf with
  | zero => simp
  | add _ _ h₁ h₂ => simpa only [map_add] using dvd_add h₁ h₂
  | term i c hi hc =>
    rw [coeff_C_mul]
    rcases eq_or_lt_of_le hi with rfl | hi'
    · change 7 ^ e ∣ c at hc
      rw [pow_succ]
      exact mul_dvd_mul (by exact_mod_cast hc) (coeff_etaTerm_one n r hr)
    · apply dvd_mul_of_dvd_left
      exact_mod_cast dvd_trans (pow_dvd_pow 7 (by omega : e + 1 ≤ e + (7 * i - 7) / 4)) hc

/-- **Congruences for two-color partitions modulo powers of 7.** For all natural numbers $n$,
$\beta$ and $k \ge 1$, the two-color partition count $p_{1,\ell}$ satisfies
$$
p_{1,7^{2k-1}}(7^{2k+\beta-1} n + (16 \cdot 7^{2k+\beta-1} + 7^{2k-1} + 1)/24)
\equiv 0 \pmod{7^k},
$$
$$
p_{1,7^{2k}}(7^{2k+2\beta-1} n + (10 \cdot 7^{2k+2\beta-1} + 7^{2k} + 1)/24)
\equiv 0 \pmod{7^{k+\beta}},
$$
$$
p_{1,7^{2k}}(7^{2k+2\beta} n + (22 \cdot 7^{2k+2\beta} + 7^{2k} + 1)/24)
\equiv 0 \pmod{7^{k+\beta+1}},
$$
and, for each $r \in \{3, 4, 6\}$,
$$
p_{1,7^{2k}}(7^{2k+2\beta+1} n + ((24r + 22) \cdot 7^{2k+2\beta} + 7^{2k} + 1)/24)
\equiv 0 \pmod{7^{k+\beta+2}}.
$$
Each numerator is divisible by $24$, so every division above is exact.

Source: D. S. Gireesh, C. Shivashankar, and B. Hemanthkumar, *On 2-Color Partitions in Which
the Parts of One Color Are Restricted to Multiples of 7^k*, INTEGERS 26 (2026), Article A94,
Theorem 1 (`integers-2026-A94-thm-1`), congruences (6)-(9). -/
public theorem twoColorMultiplePartitionCount_seven_pow_congr (k β n : ℕ) (hk : 1 ≤ k) :
    7 ^ k ∣ twoColorMultiplePartitionCount (7 ^ (2 * k - 1))
        (7 ^ (2 * k + β - 1) * n + (16 * 7 ^ (2 * k + β - 1) + 7 ^ (2 * k - 1) + 1) / 24) ∧
    7 ^ (k + β) ∣ twoColorMultiplePartitionCount (7 ^ (2 * k))
        (7 ^ (2 * k + 2 * β - 1) * n + (10 * 7 ^ (2 * k + 2 * β - 1) + 7 ^ (2 * k) + 1) / 24) ∧
    7 ^ (k + β + 1) ∣ twoColorMultiplePartitionCount (7 ^ (2 * k))
        (7 ^ (2 * k + 2 * β) * n + (22 * 7 ^ (2 * k + 2 * β) + 7 ^ (2 * k) + 1) / 24) ∧
    ∀ r ∈ ({3, 4, 6} : Finset ℕ), 7 ^ (k + β + 2) ∣ twoColorMultiplePartitionCount (7 ^ (2 * k))
        (7 ^ (2 * k + 2 * β + 1) * n +
          ((24 * r + 22) * 7 ^ (2 * k + 2 * β) + 7 ^ (2 * k) + 1) / 24)
    := by
  have ho := divisible_coeff (odd_expansion k β hk) n
  obtain ⟨h₁, h₂⟩ := even_expansions k β hk
  have he := divisible_coeff h₁ n
  have he' := divisible_coeff h₂ n
  simp only [progression, coeff_mk, shiftedIndex] at ho he he'
  refine ⟨by exact_mod_cast ho, by exact_mod_cast he, by exact_mod_cast he', ?_⟩
  intro r hr
  have h := divisible_residue h₂ n r hr
  simp only [progression, coeff_mk, shiftedIndex] at h
  have index (s ℓ : ℕ) : s * (7 * n + r) + (22 * s + ℓ + 1) / 24 =
      s * 7 * n + ((24 * r + 22) * s + ℓ + 1) / 24 := by
    rw [show (24 * r + 22) * s + ℓ + 1 = (22 * s + ℓ + 1) + (r * s) * 24 by ring,
      Nat.add_mul_div_right _ _ (by decide : 0 < 24)]
    ring
  rw [index] at h
  rw [pow_succ 7 (2 * k + 2 * β)]
  exact_mod_cast h

end MetaMathlibExt
