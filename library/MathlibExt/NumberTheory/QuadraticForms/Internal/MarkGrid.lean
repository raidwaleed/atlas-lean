/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.QuadraticForms.Internal.NormaliseKeys
import MathlibExt.NumberTheory.QuadraticForms.Internal.ClearDenominator
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Finite coordinates for the radical of a ternary matrix modulo its determinant

The columns of the adjugate of a nonsingular matrix generate its radical. We can replace
them by any three columns whose span contains these columns modulo the determinant. A
period for each new generator then leaves a small rectangular box of representatives.
-/

open Matrix

@[expose] public section

namespace NumberTheory.QuadraticForms.Internal

local notation "Gram3" => Matrix (Fin 3) (Fin 3) ℤ
local notation "Vec3" => Fin 3 → ℤ

/- A grid for discriminant marks, with the tests used to compare their orbits. -/
structure MarkGrid where
  /- Columns whose span contains the columns of the adjugate modulo the determinant. They need not
  be independent, and some of them may be zero. -/
  gen : Gram3
  /- Expressions of the columns of the adjugate in the grid generators. -/
  coeff : Gram3
  /- Period of each column. -/
  period : Vec3
  /- Bit set of classes for which we check uniqueness. -/
  good : ℕ
  /- Some integral automorphisms, enough to implement the comparisons. -/
  autos : List Gram3
  /- Scalars sufficient to distinguish the orders of the unresolved pairs. -/
  probes : List ℤ

namespace MarkGrid

/- Congruence of vector representatives. -/
def equiv (d : ℤ) (x y : Vec3) : Prop := ∀ i, d ∣ x i - y i

/- Congruence is preserved by applying the same integral matrix to both vectors. -/
theorem equiv.map {d : ℤ} {x y : Vec3} (h : equiv d x y) (P : Gram3) :
    equiv d (P *ᵥ x) (P *ᵥ y) := by
  intro i
  rw [← Pi.sub_apply, ← mulVec_sub]
  exact map_dvd P (x := x - y) h i

/- For an even symmetric matrix, the value modulo twice the determinant squared is well defined on
radical classes. -/
theorem equiv.norm {T : Gram3} (hs : T.IsSymm) (he : ∀ i, 2 ∣ T i i)
    {x y : Vec3} (h : equiv T.det x y) (hr : ∀ i, T.det ∣ (T *ᵥ y) i) :
    2 * T.det ^ 2 ∣ x ⬝ᵥ T *ᵥ x - y ⬝ᵥ T *ᵥ y := by
  have hh : ∀ i, T.det ∣ (1 : ℤ) * y i - ((1 : Gram3) *ᵥ x) i := by
    intro i
    simpa only [one_mul, one_mulVec, neg_sub] using dvd_neg.mpr (h i)
  have hm := same_mark_norm (T := T) hs he isCoprime_one_left (by simp) hh hr
  simpa only [neg_sub] using dvd_neg.mpr hm

/- Scalar annihilation depends only on the residue. -/
theorem equiv.kill {d : ℤ} {x y : Vec3} (h : equiv d x y) (a : ℤ) :
    (∀ i, d ∣ a * x i) ↔ (∀ i, d ∣ a * y i) :=
  forall_congr' fun i => dvd_iff_dvd_of_dvd_sub (by rw [← mul_sub]; exact (h i).mul_left _)

/- The structural check of positive periods, containment and vanishing multiples. -/
def spans (G : MarkGrid) (T : Gram3) : Bool :=
  let d := Receiver.det T
  Receiver.every fun j => decide (0 < G.period j) && Receiver.every fun i =>
    decide (d ∣ G.gen i j * G.period j) &&
      decide (d ∣ Receiver.row G.gen (fun k => G.coeff k j) i - Keys.adj T i j)

/- Standard box of integral representatives for the three periods. -/
def box (G : MarkGrid) : List Vec3 :=
  (List.range (G.period 0).toNat).flatMap fun (a : ℕ) =>
    (List.range (G.period 1).toNat).flatMap fun (b : ℕ) =>
      (List.range (G.period 2).toNat).map fun (c : ℕ) => ![(a : ℤ), (b : ℤ), (c : ℤ)]

/- Select a grid representative of the image of a vector by the adjugate. -/
def reduce (G : MarkGrid) (z : Vec3) : Vec3 :=
  fun i => Receiver.row G.coeff z i % G.period i

/- Flatten the indices in the order of the three nested ranges. -/
def index (G : MarkGrid) (x : Vec3) : ℕ :=
  ((x 0 * G.period 1 + x 1) * G.period 2 + x 2).toNat

/- A computed representative is retained modulo the determinant of the form. -/
theorem reduce_sound {G : MarkGrid} {T : Gram3} (h : G.spans T = true) (z : Vec3) :
    G.reduce z ∈ G.box ∧ equiv T.det (G.gen *ᵥ G.reduce z) (T.adjugate *ᵥ z) := by
  simp only [spans, Receiver.every_iff, Bool.and_eq_true, decide_eq_true_eq,
    Receiver.det_eq, Keys.adj_eq] at h
  constructor
  · have hp (i : Fin 3) : 0 ≤ G.reduce z i ∧ G.reduce z i < G.period i :=
      ⟨Int.emod_nonneg _ (h i).1.ne', Int.emod_lt_of_pos _ (h i).1⟩
    have hmem (i : Fin 3) : (G.reduce z i).toNat ∈ List.range (G.period i).toNat := by
      rw [List.mem_range]
      specialize hp i
      omega
    refine List.mem_flatMap.mpr ⟨_, hmem 0, List.mem_flatMap.mpr
      ⟨_, hmem 1, List.mem_map.mpr ⟨_, hmem 2, ?_⟩⟩⟩
    ext i
    fin_cases i
    · exact Int.toNat_of_nonneg (hp 0).1
    · exact Int.toNat_of_nonneg (hp 1).1
    · exact Int.toNat_of_nonneg (hp 2).1
  · intro i
    have h1 : T.det ∣ (G.gen *ᵥ G.reduce z) i - (G.gen *ᵥ G.coeff *ᵥ z) i := by
      simp only [mulVec, dotProduct, ← Finset.sum_sub_distrib]
      apply Finset.dvd_sum
      intro j _
      have he : ∑ k, G.coeff j k * z k = Receiver.row G.coeff z j := by
        rw [Fin.sum_univ_three, Receiver.row]
      rw [he, reduce, Int.emod_def]
      convert ((h j).2 i).1.mul_right (-(Receiver.row G.coeff z j / G.period j)) using 1
      ring
    have h2 : T.det ∣ (G.gen *ᵥ G.coeff *ᵥ z) i - (T.adjugate *ᵥ z) i := by
      rw [mulVec_mulVec]
      simp only [mulVec, dotProduct, ← Finset.sum_sub_distrib]
      apply Finset.dvd_sum
      intro j _
      rw [← sub_mul]
      have he : (G.gen * G.coeff) i j = Receiver.row G.gen (fun k => G.coeff k j) i := by
        rw [Matrix.mul_apply, Fin.sum_univ_three, Receiver.row]
      rw [he]
      exact ((h j).2 i).2.mul_right _
    simpa only [sub_add_sub_cancel] using dvd_add h1 h2

/- For a nonsingular matrix, every integral vector of the radical is an image under the adjugate. -/
theorem preimage {T : Gram3} (hd : T.det ≠ 0) {y : Vec3} (h : ∀ i, T.det ∣ (T *ᵥ y) i) :
    ∃ z, T.adjugate *ᵥ z = y := by
  choose z hz using h
  have he : T *ᵥ y = T.det • z := funext hz
  have he' := congrArg (T.adjugate *ᵥ ·) he
  rw [adjugate_mulVec_mulVec, mulVec_smul] at he'
  exact ⟨z, funext fun i => mul_left_cancel₀ hd (congrFun he'.symm i)⟩

end MarkGrid

end NumberTheory.QuadraticForms.Internal
