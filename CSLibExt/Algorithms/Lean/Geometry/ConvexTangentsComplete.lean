/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Geometry.ConvexTangents
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Log
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Logarithmic orientation-test bound for tangents to a convex polygon

The complexity counts orientation queries made by a fixed `FreeM` program for a particular
polygon size, not the cost of constructing or storing the program.

## References

* D. M. Mount, *CMSC 754: Computational Geometry*, University of Maryland, Spring 2020,
  Lecture 3, p. 17, lemma on the two supporting lines through an external point.
* T. M. Chan, *Optimal output-sensitive convex hull algorithms in two and three dimensions*,
  Discrete & Computational Geometry 16 (1996), 361–368, §2,
  <https://doi.org/10.1007/BF02712873>.
-/

public section

namespace Cslib.Algorithms.Lean.Geometry

open Cslib (FreeM)

/-! ### Helper index arithmetic on `Fin n` -/

private def finMod {n : Nat} (hn : 0 < n) (k : Nat) : Fin n :=
  ⟨k % n, Nat.mod_lt k hn⟩

private def nextIdx {n : Nat} (i : Fin n) : Fin n :=
  ⟨(i.val + 1) % n, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩

private def prevIdx {n : Nat} (i : Fin n) : Fin n :=
  ⟨(i.val + n - 1) % n, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩

private def revIdx {n : Nat} (i : Fin n) : Fin n :=
  ⟨n - 1 - i.val, by omega⟩

private lemma nextIdx_prevIdx {n : Nat} (i : Fin n) : nextIdx (prevIdx i) = i := by
  ext
  simp only [nextIdx, prevIdx]
  have hi := i.isLt
  by_cases h0 : i.val = 0
  · rw [h0]
    have h1 : (n - 1) % n = n - 1 := Nat.mod_eq_of_lt (by omega)
    rw [Nat.zero_add, h1]
    have h2 : n - 1 + 1 = n := by omega
    rw [h2, Nat.mod_self]
  · have h1 : (i.val + n - 1) % n = i.val - 1 := by
      have : i.val + n - 1 = (i.val - 1) + n := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [h1]
    have h2 : i.val - 1 + 1 = i.val := by omega
    rw [h2, Nat.mod_eq_of_lt hi]

private lemma prevIdx_nextIdx {n : Nat} (i : Fin n) : prevIdx (nextIdx i) = i := by
  ext
  simp only [nextIdx, prevIdx]
  have hi := i.isLt
  by_cases h1 : i.val + 1 = n
  · rw [h1, Nat.mod_self, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
    omega
  · have hlt : i.val + 1 < n := by omega
    rw [Nat.mod_eq_of_lt hlt]
    have h2 : i.val + 1 + n - 1 = i.val + n := by omega
    rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt hi]

private lemma revIdx_revIdx {n : Nat} (i : Fin n) : revIdx (revIdx i) = i := by
  ext; simp only [revIdx]; omega

private lemma revIdx_injective {n : Nat} : Function.Injective (@revIdx n) := by
  intro i j h
  have := congrArg revIdx h
  simpa [revIdx_revIdx] using this

private lemma revIdx_nextIdx {n : Nat} (i : Fin n) : revIdx (nextIdx i) = prevIdx (revIdx i) := by
  ext
  simp only [revIdx, nextIdx, prevIdx]
  have hi := i.isLt
  by_cases h1 : i.val + 1 = n
  · rw [h1, Nat.mod_self, Nat.sub_zero]
    have h2 : n - 1 - i.val = 0 := by omega
    rw [h2, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
  · rw [Nat.mod_eq_of_lt (by omega)]
    have h2 : n - 1 - i.val + n - 1 = (n - 1 - (i.val + 1)) + n := by omega
    rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

private lemma nextIdx_finMod {n : Nat} (hn : 0 < n) (k : Nat) :
    nextIdx (finMod hn k) = finMod hn (k + 1) := by
  ext
  simp only [nextIdx, finMod, Nat.mod_add_mod]

/-! ### Pure 2D orientation algebra -/

private lemma direction_cyclic (a b c : ℝ × ℝ) : direction a b c = direction b c a := by
  rcases a with ⟨a1, a2⟩; rcases b with ⟨b1, b2⟩; rcases c with ⟨c1, c2⟩
  change (c1 - a1) * (b2 - a2) - (b1 - a1) * (c2 - a2) =
    (a1 - b1) * (c2 - b2) - (c1 - b1) * (a2 - b2)
  ring

private lemma direction_cyclic2 (a b c : ℝ × ℝ) : direction a b c = direction c a b := by
  rw [direction_cyclic, direction_cyclic]

private lemma direction_swap (a b c : ℝ × ℝ) : direction a b c = -direction a c b := by
  rcases a with ⟨a1, a2⟩; rcases b with ⟨b1, b2⟩; rcases c with ⟨c1, c2⟩
  change (c1 - a1) * (b2 - a2) - (b1 - a1) * (c2 - a2) =
    -((b1 - a1) * (c2 - a2) - (c1 - a1) * (b2 - a2))
  ring

private lemma direction_swap_first (a b c : ℝ × ℝ) : direction b a c = -direction a b c := by
  rcases a with ⟨a1, a2⟩; rcases b with ⟨b1, b2⟩; rcases c with ⟨c1, c2⟩
  change (c1 - b1) * (a2 - b2) - (a1 - b1) * (c2 - b2) =
    -((c1 - a1) * (b2 - a2) - (b1 - a1) * (c2 - a2))
  ring

private lemma direction_collinear_ratio (p r z l m : ℝ × ℝ) (heq : direction p r z = 0) :
    direction p r l * direction r z m = direction p r m * direction r z l := by
  rcases p with ⟨p1, p2⟩; rcases r with ⟨r1, r2⟩; rcases z with ⟨z1, z2⟩
  rcases l with ⟨l1, l2⟩; rcases m with ⟨m1, m2⟩
  have h : (z1 - p1) * (r2 - p2) - (r1 - p1) * (z2 - p2) = 0 := heq
  change ((l1 - p1) * (r2 - p2) - (r1 - p1) * (l2 - p2)) *
      ((m1 - r1) * (z2 - r2) - (z1 - r1) * (m2 - r2)) =
    ((m1 - p1) * (r2 - p2) - (r1 - p1) * (m2 - p2)) *
      ((l1 - r1) * (z2 - r2) - (z1 - r1) * (l2 - r2))
  linear_combination ((m1 - r1) * (l2 - r2) - (l1 - r1) * (m2 - r2)) * h

private lemma direction_self_left (a b : ℝ × ℝ) : direction a a b = 0 := by
  rcases a with ⟨a1, a2⟩; rcases b with ⟨b1, b2⟩
  change (b1 - a1) * (a2 - a2) - (a1 - a1) * (b2 - a2) = 0
  ring

private lemma direction_self_right (a b : ℝ × ℝ) : direction a b a = 0 := by
  rw [direction_swap, direction_self_left, neg_zero]

private lemma direction_self_mid (a b : ℝ × ℝ) : direction a b b = 0 := by
  rw [direction_cyclic, direction_self_left]

private lemma direction_triangle_sum (a b c p : ℝ × ℝ) :
    direction a b p + direction b c p + direction c a p = direction a b c := by
  rcases a with ⟨a1, a2⟩; rcases b with ⟨b1, b2⟩; rcases c with ⟨c1, c2⟩; rcases p with ⟨p1, p2⟩
  change ((p1 - a1) * (b2 - a2) - (b1 - a1) * (p2 - a2)) +
      ((p1 - b1) * (c2 - b2) - (c1 - b1) * (p2 - b2)) +
      ((p1 - c1) * (a2 - c2) - (a1 - c1) * (p2 - c2)) =
    (c1 - a1) * (b2 - a2) - (b1 - a1) * (c2 - a2)
  ring

private lemma direction_plucker (O A B C D : ℝ × ℝ) :
    direction O A C * direction O B D =
      direction O A B * direction O C D + direction O A D * direction O B C := by
  rcases O with ⟨o1, o2⟩; rcases A with ⟨a1, a2⟩; rcases B with ⟨b1, b2⟩
  rcases C with ⟨c1, c2⟩; rcases D with ⟨d1, d2⟩
  change ((c1 - o1) * (a2 - o2) - (a1 - o1) * (c2 - o2)) *
      ((d1 - o1) * (b2 - o2) - (b1 - o1) * (d2 - o2)) =
    ((b1 - o1) * (a2 - o2) - (a1 - o1) * (b2 - o2)) *
      ((d1 - o1) * (c2 - o2) - (c1 - o1) * (d2 - o2)) +
    ((d1 - o1) * (a2 - o2) - (a1 - o1) * (d2 - o2)) *
      ((c1 - o1) * (b2 - o2) - (b1 - o1) * (c2 - o2))
  ring

private lemma direction_cone_identity (p v u w z : ℝ × ℝ) :
    direction v u w * direction p v z =
      direction w v z * direction v u p - direction v u z * direction w v p := by
  rcases p with ⟨p1, p2⟩; rcases v with ⟨v1, v2⟩; rcases u with ⟨u1, u2⟩
  rcases w with ⟨w1, w2⟩; rcases z with ⟨z1, z2⟩
  change ((w1 - v1) * (u2 - v2) - (u1 - v1) * (w2 - v2)) *
      ((z1 - p1) * (v2 - p2) - (v1 - p1) * (z2 - p2)) =
    ((z1 - w1) * (v2 - w2) - (v1 - w1) * (z2 - w2)) *
      ((p1 - v1) * (u2 - v2) - (u1 - v1) * (p2 - v2)) -
    ((z1 - v1) * (u2 - v2) - (u1 - v1) * (z2 - v2)) *
      ((p1 - w1) * (v2 - w2) - (v1 - w1) * (p2 - w2))
  ring

private lemma barycentric_mem_convexHull (a b c p : ℝ × ℝ)
    (hD : direction a b c < 0)
    (h1 : direction b c p ≤ 0) (h2 : direction c a p ≤ 0) (h3 : direction a b p ≤ 0) :
    p ∈ _root_.convexHull ℝ ({a, b, c} : Set (ℝ × ℝ)) := by
  set D := direction a b c with hD_def
  set l1 := direction b c p / D
  set l2 := direction c a p / D
  set l3 := direction a b p / D
  have hl1 : 0 ≤ l1 := div_nonneg_of_nonpos h1 hD.le
  have hl2 : 0 ≤ l2 := div_nonneg_of_nonpos h2 hD.le
  have hl3 : 0 ≤ l3 := div_nonneg_of_nonpos h3 hD.le
  have hsum : l1 + l2 + l3 = 1 := by
    have hts := direction_triangle_sum a b c p
    dsimp only [l1, l2, l3]
    rw [← add_div, ← add_div, show direction b c p + direction c a p + direction a b p = D by
      linarith, div_self hD.ne]
  have hp : p = l1 • a + l2 • b + l3 • c := by
    rcases a with ⟨a1, a2⟩; rcases b with ⟨b1, b2⟩; rcases c with ⟨c1, c2⟩; rcases p with ⟨p1, p2⟩
    have hDne : (c1 - a1) * (b2 - a2) - (b1 - a1) * (c2 - a2) ≠ 0 := hD.ne
    ext
    · change p1 = ((p1 - b1) * (c2 - b2) - (c1 - b1) * (p2 - b2)) /
          ((c1 - a1) * (b2 - a2) - (b1 - a1) * (c2 - a2)) * a1 +
        ((p1 - c1) * (a2 - c2) - (a1 - c1) * (p2 - c2)) /
          ((c1 - a1) * (b2 - a2) - (b1 - a1) * (c2 - a2)) * b1 +
        ((p1 - a1) * (b2 - a2) - (b1 - a1) * (p2 - a2)) /
          ((c1 - a1) * (b2 - a2) - (b1 - a1) * (c2 - a2)) * c1
      field_simp [hDne]; ring
    · change p2 = ((p1 - b1) * (c2 - b2) - (c1 - b1) * (p2 - b2)) /
          ((c1 - a1) * (b2 - a2) - (b1 - a1) * (c2 - a2)) * a2 +
        ((p1 - c1) * (a2 - c2) - (a1 - c1) * (p2 - c2)) /
          ((c1 - a1) * (b2 - a2) - (b1 - a1) * (c2 - a2)) * b2 +
        ((p1 - a1) * (b2 - a2) - (b1 - a1) * (p2 - a2)) /
          ((c1 - a1) * (b2 - a2) - (b1 - a1) * (c2 - a2)) * c2
      field_simp [hDne]; ring
  have hconv := convex_convexHull ℝ ({a, b, c} : Set (ℝ × ℝ))
  have ha : a ∈ _root_.convexHull ℝ ({a, b, c} : Set (ℝ × ℝ)) :=
    subset_convexHull ℝ _ (by simp)
  have hb : b ∈ _root_.convexHull ℝ ({a, b, c} : Set (ℝ × ℝ)) :=
    subset_convexHull ℝ _ (by simp)
  have hc : c ∈ _root_.convexHull ℝ ({a, b, c} : Set (ℝ × ℝ)) :=
    subset_convexHull ℝ _ (by simp)
  rw [hp]
  by_cases h12 : l1 + l2 = 0
  · have hl10 : l1 = 0 := by linarith
    have hl20 : l2 = 0 := by linarith
    have hl31 : l3 = 1 := by linarith
    simpa [hl10, hl20, hl31] using hc
  · have h12pos : 0 < l1 + l2 := lt_of_le_of_ne (add_nonneg hl1 hl2) (Ne.symm h12)
    have hcomb12 : (l1 / (l1 + l2)) • a + (l2 / (l1 + l2)) • b ∈
        _root_.convexHull ℝ ({a, b, c} : Set (ℝ × ℝ)) :=
      hconv ha hb (div_nonneg hl1 h12pos.le) (div_nonneg hl2 h12pos.le)
        (by rw [← add_div, div_self h12])
    have hcomb := hconv hcomb12 hc h12pos.le hl3 hsum
    have heq : (l1 + l2) • ((l1 / (l1 + l2)) • a + (l2 / (l1 + l2)) • b) + l3 • c =
        l1 • a + l2 • b + l3 • c := by
      rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ h12, mul_div_cancel₀ _ h12]
    rwa [heq] at hcomb

/-! ### Strictly CCW cyclic convex polygons -/

private def IsCCW {n : Nat} (v : Fin n → ℝ × ℝ) : Prop :=
  3 ≤ n ∧ ∀ i j : Fin n, j ≠ i → j ≠ nextIdx i → direction (v i) (v (nextIdx i)) (v j) < 0

private lemma isCCW_le {n : Nat} {v : Fin n → ℝ × ℝ} (hv : IsCCW v) (i j : Fin n) :
    direction (v i) (v (nextIdx i)) (v j) ≤ 0 := by
  by_cases h1 : j = i
  · subst h1; simp [direction_self_right]
  · by_cases h2 : j = nextIdx i
    · subst h2; simp [direction_self_mid]
    · exact (hv.2 i j h1 h2).le

private def cycDist {n : Nat} (a b : Fin n) : Nat :=
  (b.val + n - a.val) % n

private lemma cycDist_eq_zero_iff {n : Nat} (a b : Fin n) : cycDist a b = 0 ↔ a = b := by
  simp only [cycDist]
  have ha := a.isLt; have hb := b.isLt
  constructor
  · intro h
    ext
    by_cases hle : a.val ≤ b.val
    · have : (b.val + n - a.val) % n = b.val - a.val := by
        rw [show b.val + n - a.val = (b.val - a.val) + n by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)]
      rw [this] at h; omega
    · rw [Nat.mod_eq_of_lt (by omega)] at h; omega
  · rintro rfl
    rw [show a.val + n - a.val = n by omega, Nat.mod_self]

private lemma cycDist_lt {n : Nat} (a b : Fin n) : cycDist a b < n :=
  Nat.mod_lt _ (Nat.zero_lt_of_lt a.isLt)

private lemma isCCW_shift {n : Nat} {v : Fin n → ℝ × ℝ} (hv : IsCCW v) (s : Nat) :
    IsCCW (fun i : Fin n => v (finMod (Nat.lt_of_lt_of_le (by norm_num) hv.1) (i.val + s))) := by
  have hn : 0 < n := Nat.lt_of_lt_of_le (by norm_num) hv.1
  refine ⟨hv.1, fun i j hji hjn => ?_⟩
  have hnext : finMod hn ((nextIdx i).val + s) = nextIdx (finMod hn (i.val + s)) := by
    ext
    simp only [finMod, nextIdx]
    rw [Nat.mod_add_mod, Nat.mod_add_mod, show i.val + 1 + s = i.val + s + 1 by omega]
  dsimp only
  rw [hnext]
  refine hv.2 (finMod hn (i.val + s)) (finMod hn (j.val + s)) ?_ ?_
  · intro heq
    apply hji
    ext
    have hmod : (j.val + s) % n = (i.val + s) % n := congrArg Fin.val heq
    have hsub : (j.val + s + (n - s % n)) % n = (i.val + s + (n - s % n)) % n := by
      rw [Nat.add_mod, hmod, ← Nat.add_mod]
    have hsimp : ∀ x < n, (x + s + (n - s % n)) % n = x := fun x hx => by
      have : x + s + (n - s % n) = x + (s / n + 1) * n := by
        have hdm := Nat.div_add_mod s n
        have hml := Nat.mod_lt s hn
        rw [Nat.add_mul, one_mul, mul_comm (s / n) n]
        omega
      rw [this, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hx]
    rw [hsimp j.val j.isLt, hsimp i.val i.isLt] at hsub
    exact hsub
  · intro heq
    apply hjn
    ext
    have hmod : (j.val + s) % n = ((i.val + s) % n + 1) % n := congrArg Fin.val heq
    rw [Nat.mod_add_mod, show i.val + s + 1 = (i.val + 1) + s by omega] at hmod
    have hmod2 : (j.val + s) % n = ((i.val + 1) % n + s) % n := by
      rwa [Nat.mod_add_mod]
    have hsub : (j.val + s + (n - s % n)) % n = ((i.val + 1) % n + s + (n - s % n)) % n := by
      rw [Nat.add_mod, hmod2, ← Nat.add_mod]
    have hsimp : ∀ x < n, (x + s + (n - s % n)) % n = x := fun x hx => by
      have : x + s + (n - s % n) = x + (s / n + 1) * n := by
        have hdm := Nat.div_add_mod s n
        have hml := Nat.mod_lt s hn
        rw [Nat.add_mul, one_mul, mul_comm (s / n) n]
        omega
      rw [this, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hx]
    rw [hsimp j.val j.isLt, hsimp ((i.val + 1) % n) (Nat.mod_lt _ hn)] at hsub
    exact hsub

private lemma isCCW_triple_zero {n : Nat} {v : Fin n → ℝ × ℝ} (hv : IsCCW v) :
    ∀ {b c : Fin n}, 0 < b.val → b.val < c.val →
      direction (v ⟨0, Nat.lt_of_lt_of_le (by norm_num) hv.1⟩) (v b) (v c) < 0 := by
  have hn : 3 ≤ n := hv.1
  have hn0 : 0 < n := by omega
  intro b c hb hbc
  induction hdiff : c.val - b.val generalizing c with
  | zero => omega
  | succ d ih =>
    by_cases hd : d = 0
    · subst hd
      have hc : c = nextIdx b := by
        ext; simp only [nextIdx]; rw [Nat.mod_eq_of_lt (by omega)]; omega
      rw [hc, direction_cyclic]
      exact hv.2 b ⟨0, hn0⟩ (by intro h; have := congrArg Fin.val h; dsimp at this; omega)
        (by intro h; have := congrArg Fin.val h; simp only [nextIdx] at this
            rw [Nat.mod_eq_of_lt (by omega)] at this; omega)
    · set c' : Fin n := ⟨c.val - 1, by omega⟩
      have hbc' : b.val < c'.val := by simp [c']; omega
      have hih : direction (v ⟨0, hn0⟩) (v b) (v c') < 0 :=
        ih hbc' (by simp [c']; omega)
      have hc_next : c = nextIdx c' := by
        ext; simp only [nextIdx, c']; rw [Nat.mod_eq_of_lt (by omega)]; omega
      have h01 : nextIdx (⟨0, hn0⟩ : Fin n) = ⟨1, by omega⟩ := by
        ext; simp [nextIdx, Nat.mod_eq_of_lt (by omega : 1 < n)]
      have hpl := direction_plucker (v ⟨0, hn0⟩) (v ⟨1, by omega⟩) (v b) (v c') (v c)
      have h1c' : direction (v ⟨0, hn0⟩) (v ⟨1, by omega⟩) (v c') < 0 := by
        rw [← h01]
        exact hv.2 ⟨0, hn0⟩ c'
          (by intro h; have := congrArg Fin.val h; dsimp [c'] at this; omega)
          (by intro h; rw [h01] at h; have := congrArg Fin.val h; dsimp [c'] at this; omega)
      have h1b : direction (v ⟨0, hn0⟩) (v ⟨1, by omega⟩) (v b) ≤ 0 := by
        rw [← h01]
        exact isCCW_le hv ⟨0, hn0⟩ b
      have h1c : direction (v ⟨0, hn0⟩) (v ⟨1, by omega⟩) (v c) < 0 := by
        rw [← h01]
        exact hv.2 ⟨0, hn0⟩ c (by intro h; have := congrArg Fin.val h; dsimp at this; omega)
          (by intro h; rw [h01] at h; have := congrArg Fin.val h; dsimp at this; omega)
      have hc'c : direction (v ⟨0, hn0⟩) (v c') (v c) < 0 := by
        have hstep : direction (v c') (v (nextIdx c')) (v ⟨0, hn0⟩) < 0 :=
          hv.2 c' ⟨0, hn0⟩ (by intro h; have := congrArg Fin.val h; dsimp [c'] at this; omega)
            (by intro h; rw [← hc_next] at h; have := congrArg Fin.val h; dsimp at this; omega)
        rw [← hc_next, ← direction_cyclic] at hstep
        exact hstep
      have hrhs : 0 < direction (v ⟨0, hn0⟩) (v ⟨1, by omega⟩) (v b) *
            direction (v ⟨0, hn0⟩) (v c') (v c) +
          direction (v ⟨0, hn0⟩) (v ⟨1, by omega⟩) (v c) *
            direction (v ⟨0, hn0⟩) (v b) (v c') :=
        add_pos_of_nonneg_of_pos (mul_nonneg_of_nonpos_of_nonpos h1b hc'c.le)
          (mul_pos_of_neg_of_neg h1c hih)
      rw [← hpl] at hrhs
      nlinarith

private lemma isCCW_triple {n : Nat} {v : Fin n → ℝ × ℝ} (hv : IsCCW v)
    {a b c : Fin n} (hab : a.val < b.val) (hbc : b.val < c.val) :
    direction (v a) (v b) (v c) < 0 := by
  have hn3 : 3 ≤ n := hv.1
  have hn : 0 < n := by omega
  have hsh := isCCW_shift hv a.val
  have h := isCCW_triple_zero hsh (b := ⟨b.val - a.val, by omega⟩)
    (c := ⟨c.val - a.val, by omega⟩) (by dsimp; omega) (by dsimp; omega)
  have h1 : finMod hn (0 + a.val) = a := by
    ext; simp [finMod, Nat.mod_eq_of_lt a.isLt]
  have h2 : finMod hn (b.val - a.val + a.val) = b := by
    ext; simp only [finMod, Nat.sub_add_cancel hab.le, Nat.mod_eq_of_lt b.isLt]
  have h3 : finMod hn (c.val - a.val + a.val) = c := by
    ext; simp only [finMod, Nat.sub_add_cancel (hab.trans hbc).le, Nat.mod_eq_of_lt c.isLt]
  simpa only [h1, h2, h3] using h

private lemma isCCW_triple_cyclic {n : Nat} {v : Fin n → ℝ × ℝ} (hv : IsCCW v)
    (a b c : Fin n) (hab : cycDist a b ≠ 0) (hbc : cycDist a b < cycDist a c) :
    direction (v a) (v b) (v c) < 0 := by
  have hn3 : 3 ≤ n := hv.1
  have hn : 0 < n := by omega
  have hsh := isCCW_shift hv a.val
  set db := cycDist a b
  set dc := cycDist a c
  have h := isCCW_triple_zero hsh (b := ⟨db, Nat.mod_lt _ hn⟩) (c := ⟨dc, Nat.mod_lt _ hn⟩)
    (Nat.pos_of_ne_zero hab) hbc
  have h1 : finMod hn (0 + a.val) = a := by
    ext; simp [finMod, Nat.mod_eq_of_lt a.isLt]
  have h2 : finMod hn (db + a.val) = b := by
    ext
    simp only [finMod, db, cycDist]
    rw [Nat.mod_add_mod, show b.val + n - a.val + a.val = b.val + n by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt b.isLt]
  have h3 : finMod hn (dc + a.val) = c := by
    ext
    simp only [finMod, dc, cycDist]
    rw [Nat.mod_add_mod, show c.val + n - a.val + a.val = c.val + n by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt c.isLt]
  simpa only [h1, h2, h3] using h

/-! ### Local-to-global tangent characterization & existence of both edge signs -/

private lemma supportsLeft_of_edgeSign {n : Nat} {v : Fin n → ℝ × ℝ} (hv : IsCCW v) (p : ℝ × ℝ)
    (i : Fin n) (hprev : 0 ≤ direction (v (prevIdx i)) (v i) p)
    (hcurr : direction (v i) (v (nextIdx i)) p ≤ 0) :
    ∀ j : Fin n, direction p (v i) (v j) ≤ 0 := by
  intro j
  have hn := hv.1
  have hD : direction (v i) (v (nextIdx i)) (v (prevIdx i)) < 0 := by
    refine hv.2 i (prevIdx i) ?_ ?_
    · intro h
      have h1 := congrArg Fin.val h
      simp only [prevIdx] at h1
      by_cases hi0 : i.val = 0
      · rw [hi0, Nat.zero_add, Nat.mod_eq_of_lt (by omega)] at h1; omega
      · have : (i.val + n - 1) % n = i.val - 1 := by
          rw [show i.val + n - 1 = i.val - 1 + n by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega)]
        rw [this] at h1; omega
    · intro h
      have h1 := congrArg nextIdx h
      rw [nextIdx_prevIdx] at h1
      have h2 := congrArg Fin.val h1
      simp only [nextIdx] at h2
      have h3 : ((i.val + 1) % n + 1) % n = (i.val + 2) % n := by
        rw [Nat.mod_add_mod, show i.val + 1 + 1 = i.val + 2 by omega]
      rw [h3] at h2
      by_cases hlt : i.val + 2 < n
      · rw [Nat.mod_eq_of_lt hlt] at h2; omega
      · have hi := i.isLt
        have hmod : (i.val + 2) % n = i.val + 2 - n := by
          conv_lhs => rw [show i.val + 2 = (i.val + 2 - n) + n by omega, Nat.add_mod_right]
          exact Nat.mod_eq_of_lt (by omega)
        rw [hmod] at h2; omega
  have h1 : direction (v (prevIdx i)) (v i) (v j) ≤ 0 := by
    have := isCCW_le hv (prevIdx i) j
    rwa [nextIdx_prevIdx] at this
  have h2 : direction (v i) (v (nextIdx i)) (v j) ≤ 0 := isCCW_le hv i j
  have hid := direction_cone_identity p (v i) (v (nextIdx i)) (v (prevIdx i)) (v j)
  nlinarith

private lemma supportsRight_of_edgeSign {n : Nat} {v : Fin n → ℝ × ℝ} (hv : IsCCW v) (p : ℝ × ℝ)
    (i : Fin n) (hprev : direction (v (prevIdx i)) (v i) p ≤ 0)
    (hcurr : 0 ≤ direction (v i) (v (nextIdx i)) p) :
    ∀ j : Fin n, 0 ≤ direction p (v i) (v j) := by
  intro j
  have hn := hv.1
  have hD : direction (v i) (v (nextIdx i)) (v (prevIdx i)) < 0 := by
    refine hv.2 i (prevIdx i) ?_ ?_
    · intro h
      have h1 := congrArg Fin.val h
      simp only [prevIdx] at h1
      by_cases hi0 : i.val = 0
      · rw [hi0, Nat.zero_add, Nat.mod_eq_of_lt (by omega)] at h1; omega
      · have : (i.val + n - 1) % n = i.val - 1 := by
          rw [show i.val + n - 1 = i.val - 1 + n by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega)]
        rw [this] at h1; omega
    · intro h
      have h1 := congrArg nextIdx h
      rw [nextIdx_prevIdx] at h1
      have h2 := congrArg Fin.val h1
      simp only [nextIdx] at h2
      have h3 : ((i.val + 1) % n + 1) % n = (i.val + 2) % n := by
        rw [Nat.mod_add_mod, show i.val + 1 + 1 = i.val + 2 by omega]
      rw [h3] at h2
      by_cases hlt : i.val + 2 < n
      · rw [Nat.mod_eq_of_lt hlt] at h2; omega
      · have hi := i.isLt
        have hmod : (i.val + 2) % n = i.val + 2 - n := by
          conv_lhs => rw [show i.val + 2 = (i.val + 2 - n) + n by omega, Nat.add_mod_right]
          exact Nat.mod_eq_of_lt (by omega)
        rw [hmod] at h2; omega
  have h1 : direction (v (prevIdx i)) (v i) (v j) ≤ 0 := by
    have := isCCW_le hv (prevIdx i) j
    rwa [nextIdx_prevIdx] at this
  have h2 : direction (v i) (v (nextIdx i)) (v j) ≤ 0 := isCCW_le hv i j
  have hid := direction_cone_identity p (v i) (v (nextIdx i)) (v (prevIdx i)) (v j)
  nlinarith

private lemma exists_edgeSign_neg {n : Nat} {v : Fin n → ℝ × ℝ} (hv : IsCCW v) (p : ℝ × ℝ) :
    ∃ i : Fin n, direction (v i) (v (nextIdx i)) p < 0 := by
  have hn := hv.1
  have hn0 : 0 < n := by omega
  by_contra h
  push Not at h
  have hsum_nonneg : 0 ≤ ∑ i : Fin n, direction (v i) (v (nextIdx i)) p :=
    Finset.sum_nonneg fun i _ => h i
  have htel : ∀ k : Nat, k + 2 < n →
      (∑ j ∈ Finset.range (k + 2),
        direction (v (finMod hn0 j)) (v (finMod hn0 (j + 1))) p) +
        direction (v (finMod hn0 (k + 2))) (v (finMod hn0 0)) p =
      ∑ j ∈ Finset.range (k + 1),
        direction (v (finMod hn0 0)) (v (finMod hn0 (j + 1))) (v (finMod hn0 (j + 2))) := by
    intro k
    induction k with
    | zero =>
      intro _
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
      exact direction_triangle_sum (v (finMod hn0 0)) (v (finMod hn0 1)) (v (finMod hn0 2)) p
    | succ k ih =>
      intro hk
      have hih := ih (by omega)
      rw [show k + 1 + 2 = (k + 2) + 1 by omega, Finset.sum_range_succ]
      conv_rhs => rw [show k + 1 + 1 = (k + 1) + 1 by omega, Finset.sum_range_succ]
      simp only [show k + 1 + 1 = k + 2 by omega]
      have htri := direction_triangle_sum (v (finMod hn0 0)) (v (finMod hn0 (k + 2)))
        (v (finMod hn0 (k + 2 + 1))) p
      have hsw := direction_swap_first (v (finMod hn0 0)) (v (finMod hn0 (k + 2))) p
      linarith
  have hfull : ∑ i : Fin n, direction (v i) (v (nextIdx i)) p =
      ∑ j ∈ Finset.range (n - 2),
        direction (v (finMod hn0 0)) (v (finMod hn0 (j + 1))) (v (finMod hn0 (j + 2))) := by
    have hsplit : ∑ i : Fin n, direction (v i) (v (nextIdx i)) p =
        (∑ j ∈ Finset.range (n - 1),
          direction (v (finMod hn0 j)) (v (finMod hn0 (j + 1))) p) +
        direction (v (finMod hn0 (n - 1))) (v (finMod hn0 0)) p := by
      have hrew : ∑ i : Fin n, direction (v i) (v (nextIdx i)) p =
          ∑ i : Fin n, direction (v (finMod hn0 i.val)) (v (nextIdx (finMod hn0 i.val))) p := by
        refine Finset.sum_congr rfl fun i _ => ?_
        have hi : finMod hn0 i.val = i := by ext; simp [finMod, Nat.mod_eq_of_lt i.isLt]
        rw [hi]
      rw [hrew, Fin.sum_univ_eq_sum_range (fun j =>
        direction (v (finMod hn0 j)) (v (nextIdx (finMod hn0 j))) p) n]
      have hrg : Finset.range n = Finset.range ((n - 1) + 1) := by congr 1; omega
      rw [hrg, Finset.sum_range_succ]
      congr 1
      · refine Finset.sum_congr rfl fun j _ => ?_
        rw [nextIdx_finMod]
      · rw [nextIdx_finMod, show n - 1 + 1 = n by omega]
        have : finMod hn0 n = finMod hn0 0 := by ext; simp [finMod]
        rw [this]
    rw [hsplit]
    have ht := htel (n - 3) (by omega)
    have h1 : n - 3 + 2 = n - 1 := by omega
    have h2 : n - 3 + 1 = n - 2 := by omega
    simp only [h1, h2] at ht
    exact ht
  have hneg : ∑ j ∈ Finset.range (n - 2),
      direction (v (finMod hn0 0)) (v (finMod hn0 (j + 1))) (v (finMod hn0 (j + 2))) < 0 := by
    have hzero : (0 : ℝ) = ∑ _j ∈ Finset.range (n - 2), (0 : ℝ) := by simp
    rw [hzero]
    refine Finset.sum_lt_sum_of_nonempty ⟨0, Finset.mem_range.mpr (by omega)⟩ fun j hj => ?_
    have hjlt : j < n - 2 := Finset.mem_range.mp hj
    have h0 : finMod hn0 0 = ⟨0, hn0⟩ := by ext; simp [finMod]
    rw [h0]
    exact isCCW_triple_zero hv
      (by simp [finMod, Nat.mod_eq_of_lt (by omega : j + 1 < n)])
      (by simp [finMod, Nat.mod_eq_of_lt (by omega : j + 1 < n),
        Nat.mod_eq_of_lt (by omega : j + 2 < n)])
  linarith

private lemma exists_edgeSign_pos {n : Nat} {v : Fin n → ℝ × ℝ} (hv : IsCCW v) {p : ℝ × ℝ}
    (hp : p ∉ _root_.convexHull ℝ (Set.range v)) :
    ∃ i : Fin n, 0 < direction (v i) (v (nextIdx i)) p := by
  have hn := hv.1
  have hn0 : 0 < n := by omega
  by_contra h
  push Not at h
  -- Find largest k ∈ {1, ..., n - 2} with direction (v 0) (v k) p ≤ 0
  set S : Finset ℕ := (Finset.Icc 1 (n - 2)).filter fun k =>
    direction (v ⟨0, hn0⟩) (v (finMod hn0 k)) p ≤ 0
  have h1mem : 1 ∈ S := by
    simp only [S, Finset.mem_filter, Finset.mem_Icc]
    refine ⟨⟨le_rfl, by omega⟩, ?_⟩
    have h01 : nextIdx (⟨0, hn0⟩ : Fin n) = finMod hn0 1 := by
      ext; simp [nextIdx, finMod]
    simpa only [h01] using h ⟨0, hn0⟩
  set k := S.max' ⟨1, h1mem⟩ with hk_def
  have hk_mem : k ∈ S := Finset.max'_mem S ⟨1, h1mem⟩
  simp only [S, Finset.mem_filter, Finset.mem_Icc] at hk_mem
  obtain ⟨⟨hk1, hk2⟩, hdir_k⟩ := hk_mem
  have hdir_k1 : direction (v (finMod hn0 (k + 1))) (v ⟨0, hn0⟩) p ≤ 0 := by
    by_cases hlast : k + 1 = n - 1
    · have hn1 : nextIdx (finMod hn0 (n - 1)) = ⟨0, hn0⟩ := by
        ext; simp [nextIdx, finMod, Nat.mod_eq_of_lt (by omega : n - 1 < n),
          show n - 1 + 1 = n by omega]
      have := h (finMod hn0 (n - 1))
      rw [hn1] at this
      simpa only [hlast] using this
    · have hnot : k + 1 ∉ S := fun hm => by
        have := Finset.le_max' S (k + 1) hm
        omega
      simp only [S, Finset.mem_filter, Finset.mem_Icc, not_and, not_le] at hnot
      have hgt : 0 < direction (v ⟨0, hn0⟩) (v (finMod hn0 (k + 1))) p :=
        hnot ⟨by omega, by omega⟩
      rw [direction_swap_first]
      linarith
  have hdir_edge : direction (v (finMod hn0 k)) (v (finMod hn0 (k + 1))) p ≤ 0 := by
    simpa only [nextIdx_finMod] using h (finMod hn0 k)
  have hD : direction (v ⟨0, hn0⟩) (v (finMod hn0 k)) (v (finMod hn0 (k + 1))) < 0 :=
    isCCW_triple_zero hv
      (by simp [finMod, Nat.mod_eq_of_lt (by omega : k < n)]; omega)
      (by simp [finMod, Nat.mod_eq_of_lt (by omega : k < n),
        Nat.mod_eq_of_lt (by omega : k + 1 < n)])
  have hmem := barycentric_mem_convexHull (v ⟨0, hn0⟩) (v (finMod hn0 k))
    (v (finMod hn0 (k + 1))) p hD hdir_edge hdir_k1 hdir_k
  have hsub : ({v ⟨0, hn0⟩, v (finMod hn0 k), v (finMod hn0 (k + 1))} : Set (ℝ × ℝ)) ⊆
      Set.range v := by
    rintro _ (rfl | rfl | rfl) <;> exact ⟨_, rfl⟩
  exact hp (convexHull_mono hsub hmem)

private lemma direction_tangents_ne_zero {n : Nat} {v : Fin n → ℝ × ℝ} (hv : IsCCW v) {p : ℝ × ℝ}
    (hp : p ∉ _root_.convexHull ℝ (Set.range v)) {i j : Fin n}
    (hL : ∀ k : Fin n, direction p (v i) (v k) ≤ 0)
    (hR : ∀ k : Fin n, 0 ≤ direction p (v j) (v k)) :
    direction p (v i) (v j) ≠ 0 := by
  intro hzero
  have hn := hv.1
  have hpi : p ≠ v i := fun he => hp (subset_convexHull ℝ _ ⟨i, he.symm⟩)
  have hpj : p ≠ v j := fun he => hp (subset_convexHull ℝ _ ⟨j, he.symm⟩)
  -- Since direction p (v i) (v j) = 0 and p ≠ v i, v j - p = c • (v i - p) for some c ≠ 0
  have hvi_ne : v i - p ≠ 0 := sub_ne_zero.mpr hpi.symm
  have hvj_ne : v j - p ≠ 0 := sub_ne_zero.mpr hpj.symm
  obtain ⟨c, hc⟩ : ∃ c : ℝ, v j - p = c • (v i - p) := by
    rcases hx : v i - p with ⟨x1, x2⟩
    rcases hy : v j - p with ⟨y1, y2⟩
    have hdet : y1 * x2 - x1 * y2 = 0 := by
      rw [direction, hx, hy] at hzero; exact hzero
    by_cases hx1 : x1 ≠ 0
    · refine ⟨y1 / x1, ?_⟩
      ext
      · change y1 = (y1 / x1) * x1; field_simp
      · change y2 = (y1 / x1) * x2; field_simp; linarith
    · push Not at hx1
      have hx2 : x2 ≠ 0 := fun h => hvi_ne (by rw [hx]; exact Prod.ext hx1 h)
      refine ⟨y2 / x2, ?_⟩
      ext
      · change y1 = (y2 / x2) * x1
        rw [hx1, mul_zero]
        rw [hx1, zero_mul, sub_zero] at hdet
        exact (mul_eq_zero.mp hdet).resolve_right hx2
      · change y2 = (y2 / x2) * x2; field_simp
  have hc_ne : c ≠ 0 := fun h0 => hvj_ne (by simpa [h0] using hc)
  have hc_pos : 0 < c := by
    by_contra hle
    have hc_neg : c < 0 := lt_of_le_of_ne (not_lt.mp hle) hc_ne
    -- Then p is a convex combination of v i and v j
    set t := 1 / (1 - c)
    have h1mc : 0 < 1 - c := by linarith
    have ht0 : 0 ≤ t := by positivity
    have ht1 : 0 ≤ 1 - t := by
      dsimp only [t]; rw [sub_nonneg, div_le_one h1mc]; linarith
    have hp_comb : p = (1 - t) • v i + t • v j := by
      have hvj : v j = p + c • (v i - p) := eq_add_of_sub_eq' hc
      rw [hvj]
      ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
        Prod.fst_sub, Prod.snd_sub, smul_eq_mul, t] <;> field_simp [h1mc.ne'] <;> ring
    have hconv := convex_convexHull ℝ (Set.range v)
    have hmem := hconv (subset_convexHull ℝ _ ⟨i, rfl⟩) (subset_convexHull ℝ _ ⟨j, rfl⟩)
      ht1 ht0 (by ring)
    exact hp (hp_comb ▸ hmem)
  -- For every k, direction p (v j) (v k) = c * direction p (v i) (v k)
  have hcol : ∀ k : Fin n, direction p (v i) (v k) = 0 := by
    intro k
    have hscale : direction p (v j) (v k) = c * direction p (v i) (v k) := by
      simp only [direction, hc]
      rcases v k - p with ⟨k1, k2⟩
      rcases v i - p with ⟨i1, i2⟩
      change k1 * (c * i2) - (c * i1) * k2 = c * (k1 * i2 - i1 * k2)
      ring
    have hle := hL k
    have hge := hR k
    rw [hscale] at hge
    nlinarith
  -- Contradicts direction (v 0) (v 1) (v 2) < 0 since all three lie on the line through p and v i
  have h012 : direction (v ⟨0, by omega⟩) (v ⟨1, by omega⟩) (v ⟨2, by omega⟩) < 0 :=
    isCCW_triple_zero hv (by dsimp; omega) (by dsimp; omega)
  have hcol2 : ∀ a b : Fin n, direction p (v a) (v b) = 0 := by
    intro a b
    have h1 := hcol a
    have h2 := hcol b
    rcases hi : v i - p with ⟨i1, i2⟩
    rcases ha : v a - p with ⟨a1, a2⟩
    rcases hb : v b - p with ⟨b1, b2⟩
    rw [direction, ha, hb]
    change b1 * a2 - a1 * b2 = 0
    have h1' : a1 * i2 - i1 * a2 = 0 := by rw [direction, hi, ha] at h1; exact h1
    have h2' : b1 * i2 - i1 * b2 = 0 := by rw [direction, hi, hb] at h2; exact h2
    by_cases hi1 : i1 ≠ 0
    · have : i1 * (b1 * a2 - a1 * b2) = a1 * (b1 * i2 - i1 * b2) - b1 * (a1 * i2 - i1 * a2) := by
        ring
      have h0 : i1 * (b1 * a2 - a1 * b2) = 0 := by rw [this, h1', h2']; ring
      exact (mul_eq_zero.mp h0).resolve_left hi1
    · push Not at hi1
      have hi2 : i2 ≠ 0 := fun h => hvi_ne (by rw [hi]; exact Prod.ext hi1 h)
      have : i2 * (b1 * a2 - a1 * b2) = a2 * (b1 * i2 - i1 * b2) - b2 * (a1 * i2 - i1 * a2) := by
        ring
      have h0 : i2 * (b1 * a2 - a1 * b2) = 0 := by rw [this, h1', h2']; ring
      exact (mul_eq_zero.mp h0).resolve_left hi2
  have htri := direction_triangle_sum (v ⟨0, by omega⟩) (v ⟨1, by omega⟩) (v ⟨2, by omega⟩) p
  have ha := hcol2 ⟨0, by omega⟩ ⟨1, by omega⟩
  have hb := hcol2 ⟨1, by omega⟩ ⟨2, by omega⟩
  have hc' := hcol2 ⟨2, by omega⟩ ⟨0, by omega⟩
  rw [← direction_cyclic2] at ha hb hc'
  linarith

/-! ### Global arc monotonicity for Step 2 binary search -/

/-- Existence of a left tangent and right tangent vertex in any CCW polygon with exterior `p`. -/
private lemma exists_tangents {n : Nat} {v : Fin n → ℝ × ℝ} (hv : IsCCW v) {p : ℝ × ℝ}
    (hp : p ∉ _root_.convexHull ℝ (Set.range v)) :
    (∃ iL : Fin n, ∀ k : Fin n, direction p (v iL) (v k) ≤ 0) ∧
    (∃ iR : Fin n, ∀ k : Fin n, 0 ≤ direction p (v iR) (v k)) := by
  have hn3 := hv.1
  have hn : 0 < n := by omega
  obtain ⟨a, ha⟩ := exists_edgeSign_pos hv hp
  obtain ⟨b, hb⟩ := exists_edgeSign_neg hv p
  constructor
  · -- Walk from a to b to find first index with edgeSign ≤ 0
    have hex : ∃ d ≤ n, direction (v (finMod hn (a.val + d)))
        (v (nextIdx (finMod hn (a.val + d)))) p ≤ 0 := by
      refine ⟨(b.val + n - a.val) % n, (Nat.mod_lt _ hn).le, ?_⟩
      have heq : finMod hn (a.val + (b.val + n - a.val) % n) = b := by
        ext; simp only [finMod]; rw [Nat.add_mod_mod, show a.val + (b.val + n - a.val) = b.val + n
          by omega, Nat.add_mod_right, Nat.mod_eq_of_lt b.isLt]
      rw [heq]; exact hb.le
    set d := Nat.find hex with hd_def
    have hd_spec : d ≤ n ∧ direction (v (finMod hn (a.val + d)))
        (v (nextIdx (finMod hn (a.val + d)))) p ≤ 0 := Nat.find_spec hex
    have hd_pos : 0 < d := by
      by_contra h0
      have hd0 : d = 0 := by omega
      have ha0 : finMod hn (a.val + 0) = a := by ext; simp [finMod, Nat.mod_eq_of_lt a.isLt]
      rw [hd0, ha0] at hd_spec
      linarith
    have hprev_gt : 0 < direction (v (finMod hn (a.val + (d - 1))))
        (v (nextIdx (finMod hn (a.val + (d - 1))))) p := by
      by_contra hle
      exact Nat.find_min hex (by omega : d - 1 < d) ⟨by omega, not_lt.mp hle⟩
    set iL := finMod hn (a.val + d)
    have hprev_eq : prevIdx iL = finMod hn (a.val + (d - 1)) := by
      have : nextIdx (finMod hn (a.val + (d - 1))) = iL := by
        rw [nextIdx_finMod, show a.val + (d - 1) + 1 = a.val + d by omega]
      rw [← this, prevIdx_nextIdx]
    refine ⟨iL, supportsLeft_of_edgeSign hv p iL ?_ hd_spec.2⟩
    rw [hprev_eq]
    have hnext_eq : nextIdx (finMod hn (a.val + (d - 1))) = iL := by
      rw [nextIdx_finMod, show a.val + (d - 1) + 1 = a.val + d by omega]
    rw [hnext_eq] at hprev_gt
    exact hprev_gt.le
  · -- Walk from b to a to find first index with edgeSign ≥ 0
    have hex : ∃ d ≤ n, 0 ≤ direction (v (finMod hn (b.val + d)))
        (v (nextIdx (finMod hn (b.val + d)))) p := by
      refine ⟨(a.val + n - b.val) % n, (Nat.mod_lt _ hn).le, ?_⟩
      have heq : finMod hn (b.val + (a.val + n - b.val) % n) = a := by
        ext; simp only [finMod]; rw [Nat.add_mod_mod, show b.val + (a.val + n - b.val) = a.val + n
          by omega, Nat.add_mod_right, Nat.mod_eq_of_lt a.isLt]
      rw [heq]; exact ha.le
    set d := Nat.find hex with hd_def
    have hd_spec : d ≤ n ∧ 0 ≤ direction (v (finMod hn (b.val + d)))
        (v (nextIdx (finMod hn (b.val + d)))) p := Nat.find_spec hex
    have hd_pos : 0 < d := by
      by_contra h0
      have hd0 : d = 0 := by omega
      have hb0 : finMod hn (b.val + 0) = b := by ext; simp [finMod, Nat.mod_eq_of_lt b.isLt]
      rw [hd0, hb0] at hd_spec
      linarith
    have hprev_lt : direction (v (finMod hn (b.val + (d - 1))))
        (v (nextIdx (finMod hn (b.val + (d - 1))))) p < 0 := by
      by_contra hge
      exact Nat.find_min hex (by omega : d - 1 < d) ⟨by omega, not_lt.mp hge⟩
    set iR := finMod hn (b.val + d)
    have hprev_eq : prevIdx iR = finMod hn (b.val + (d - 1)) := by
      have : nextIdx (finMod hn (b.val + (d - 1))) = iR := by
        rw [nextIdx_finMod, show b.val + (d - 1) + 1 = b.val + d by omega]
      rw [← this, prevIdx_nextIdx]
    refine ⟨iR, supportsRight_of_edgeSign hv p iR ?_ hd_spec.2⟩
    rw [hprev_eq]
    have hnext_eq : nextIdx (finMod hn (b.val + (d - 1))) = iR := by
      rw [nextIdx_finMod, show b.val + (d - 1) + 1 = b.val + d by omega]
    rw [hnext_eq] at hprev_lt
    exact hprev_lt.le

/-- Core polynomial identity in the wedge spanned by `vL - p` and `vR - p`:
`direction p vR x * direction vL x y - direction p vL x * direction x y vR =
  direction vL vR x * direction p x y`. -/
private lemma wedge_arc_identity (p vL vR x y : ℝ × ℝ) :
    direction p vR x * direction vL x y - direction p vL x * direction x y vR =
      direction vL vR x * direction p x y := by
  rcases p with ⟨p1, p2⟩; rcases vL with ⟨l1, l2⟩; rcases vR with ⟨r1, r2⟩
  rcases x with ⟨x1, x2⟩; rcases y with ⟨y1, y2⟩
  change ((x1 - p1) * (r2 - p2) - (r1 - p1) * (x2 - p2)) *
      ((y1 - l1) * (x2 - l2) - (x1 - l1) * (y2 - l2)) -
    ((x1 - p1) * (l2 - p2) - (l1 - p1) * (x2 - p2)) *
      ((r1 - x1) * (y2 - x2) - (y1 - x1) * (r2 - x2)) =
    ((x1 - l1) * (r2 - l2) - (r1 - l1) * (x2 - l2)) *
      ((y1 - p1) * (x2 - p2) - (x1 - p1) * (y2 - p2))
  ring

/-- In the wedge spanned by `vL` and `vR` with `direction p vL vR < 0`, a point `x ≠ p` cannot
lie on both supporting lines simultaneously. -/
private lemma not_both_wedge_zero (p vL vR x : ℝ × ℝ) (hD : direction p vL vR < 0)
    (hx : p ≠ x) (h1 : direction p vL x = 0) (h2 : direction p vR x = 0) : False := by
  rcases hxp : x - p with ⟨x1, x2⟩
  rcases hlp : vL - p with ⟨l1, l2⟩
  rcases hrp : vR - p with ⟨r1, r2⟩
  have h1' : x1 * l2 - l1 * x2 = 0 := by rw [direction, hxp, hlp] at h1; exact h1
  have h2' : x1 * r2 - r1 * x2 = 0 := by rw [direction, hxp, hrp] at h2; exact h2
  have hD' : r1 * l2 - l1 * r2 < 0 := by rw [direction, hrp, hlp] at hD; exact hD
  have hne : x1 ≠ 0 ∨ x2 ≠ 0 := by
    by_contra h; push Not at h
    exact hx (sub_eq_zero.mp (by rw [hxp]; exact Prod.ext h.1 h.2)).symm
  rcases hne with hx1 | hx2
  · have : x1 * (r1 * l2 - l1 * r2) = r1 * (x1 * l2 - l1 * x2) - l1 * (x1 * r2 - r1 * x2) := by
      ring
    have h0 : x1 * (r1 * l2 - l1 * r2) = 0 := by rw [this, h1', h2']; ring
    exact (mul_eq_zero.mp h0).elim hx1 hD'.ne
  · have : x2 * (r1 * l2 - l1 * r2) = r2 * (x1 * l2 - l1 * x2) - l2 * (x1 * r2 - r1 * x2) := by
      ring
    have h0 : x2 * (r1 * l2 - l1 * r2) = 0 := by rw [this, h1', h2']; ring
    exact (mul_eq_zero.mp h0).elim hx2 hD'.ne

/-- Strictly inside the back arc `(iL, iR)` (`direction vL vR x > 0`), any step `x → y` with
`direction vL x y < 0` and `direction x y vR < 0` turns strictly CCW (`direction p x y < 0`). -/
private lemma wedge_back_arc_lt (p vL vR x y : ℝ × ℝ) (hD : direction p vL vR < 0)
    (hx : p ≠ x) (hxL : direction p vL x ≤ 0) (hxR : 0 ≤ direction p vR x)
    (h1 : direction vL x y < 0) (h2 : direction x y vR < 0) (hside : 0 < direction vL vR x) :
    direction p x y < 0 := by
  have hid := wedge_arc_identity p vL vR x y
  have hpos : 0 < direction p vR x ∨ direction p vL x < 0 := by
    by_contra h; push Not at h
    exact not_both_wedge_zero p vL vR x hD hx (le_antisymm hxL h.2) (le_antisymm h.1 hxR)
  have hlhs : direction p vR x * direction vL x y - direction p vL x * direction x y vR < 0 := by
    rcases hpos with hRpos | hLneg
    · have ha : direction p vR x * direction vL x y < 0 := mul_neg_of_pos_of_neg hRpos h1
      have hb : 0 ≤ direction p vL x * direction x y vR := mul_nonneg_of_nonpos_of_nonpos hxL h2.le
      linarith
    · have ha : direction p vR x * direction vL x y ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hxR h1.le
      have hb : 0 < direction p vL x * direction x y vR := mul_pos_of_neg_of_neg hLneg h2
      linarith
  nlinarith

/-- Non-strict version on the back arc (`direction vL vR x > 0`): if `direction vL x y ≤ 0` and
`direction x y vR ≤ 0`, then `direction p x y ≤ 0`. -/
private lemma wedge_back_arc_le (p vL vR x y : ℝ × ℝ)
    (hxL : direction p vL x ≤ 0) (hxR : 0 ≤ direction p vR x)
    (h1 : direction vL x y ≤ 0) (h2 : direction x y vR ≤ 0) (hside : 0 < direction vL vR x) :
    direction p x y ≤ 0 := by
  have hid := wedge_arc_identity p vL vR x y
  have ha : direction p vR x * direction vL x y ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hxR h1
  have hb : 0 ≤ direction p vL x * direction x y vR := mul_nonneg_of_nonpos_of_nonpos hxL h2
  nlinarith

/-- Strictly inside the front arc `(iR, iL)` (`direction vL vR x < 0`), any step `x → y` with
`direction vL x y < 0` and `direction x y vR < 0` turns strictly CW (`0 < direction p x y`). -/
private lemma wedge_front_arc_gt (p vL vR x y : ℝ × ℝ) (hD : direction p vL vR < 0)
    (hx : p ≠ x) (hxL : direction p vL x ≤ 0) (hxR : 0 ≤ direction p vR x)
    (h1 : direction vL x y < 0) (h2 : direction x y vR < 0) (hside : direction vL vR x < 0) :
    0 < direction p x y := by
  have hid := wedge_arc_identity p vL vR x y
  have hpos : 0 < direction p vR x ∨ direction p vL x < 0 := by
    by_contra h; push Not at h
    exact not_both_wedge_zero p vL vR x hD hx (le_antisymm hxL h.2) (le_antisymm h.1 hxR)
  have hlhs : direction p vR x * direction vL x y - direction p vL x * direction x y vR < 0 := by
    rcases hpos with hRpos | hLneg
    · have ha : direction p vR x * direction vL x y < 0 := mul_neg_of_pos_of_neg hRpos h1
      have hb : 0 ≤ direction p vL x * direction x y vR := mul_nonneg_of_nonpos_of_nonpos hxL h2.le
      linarith
    · have ha : direction p vR x * direction vL x y ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hxR h1.le
      have hb : 0 < direction p vL x * direction x y vR := mul_pos_of_neg_of_neg hLneg h2
      linarith
  nlinarith

/-- Non-strict version on the front arc (`direction vL vR x < 0`): if `direction vL x y ≤ 0` and
`direction x y vR ≤ 0`, then `0 ≤ direction p x y`. -/
private lemma wedge_front_arc_ge (p vL vR x y : ℝ × ℝ)
    (hxL : direction p vL x ≤ 0) (hxR : 0 ≤ direction p vR x)
    (h1 : direction vL x y ≤ 0) (h2 : direction x y vR ≤ 0) (hside : direction vL vR x < 0) :
    0 ≤ direction p x y := by
  have hid := wedge_arc_identity p vL vR x y
  have ha : direction p vR x * direction vL x y ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hxR h1
  have hb : 0 ≤ direction p vL x * direction x y vR := mul_nonneg_of_nonpos_of_nonpos hxL h2
  nlinarith

private lemma edgeSign_le_zero_on_back_arc {n : Nat} {v : Fin n → ℝ × ℝ} (hv : IsCCW v)
    {p : ℝ × ℝ} {iL iR : Fin n}
    (hL : ∀ k : Fin n, direction p (v iL) (v k) ≤ 0)
    (hR : ∀ k : Fin n, 0 ≤ direction p (v iR) (v k))
    {a : Fin n} (ha : cycDist iL a < cycDist iL iR) :
    direction (v a) (v (nextIdx a)) p ≤ 0 := by
  by_cases haL : a = iL
  · rw [haL, direction_cyclic2]
    exact hL (nextIdx iL)
  · have hda_pos : 0 < cycDist iL a := Nat.pos_of_ne_zero fun h0 =>
      haL ((cycDist_eq_zero_iff iL a).mp h0).symm
    have hside : 0 < direction (v iL) (v iR) (v a) := by
      have htri := isCCW_triple_cyclic hv iL a iR (by omega) ha
      rw [direction_swap (v iL) (v iR) (v a)]
      linarith
    have h1 : direction (v iL) (v a) (v (nextIdx a)) ≤ 0 := by
      rw [direction_cyclic]; exact isCCW_le hv a iL
    have h2 : direction (v a) (v (nextIdx a)) (v iR) ≤ 0 := isCCW_le hv a iR
    rw [direction_cyclic2]
    exact wedge_back_arc_le p (v iL) (v iR) (v a) (v (nextIdx a)) (hL a) (hR a) h1 h2 hside

private lemma edgeSign_ge_zero_on_front_arc {n : Nat} {v : Fin n → ℝ × ℝ} (hv : IsCCW v)
    {p : ℝ × ℝ} {iL iR : Fin n}
    (hL : ∀ k : Fin n, direction p (v iL) (v k) ≤ 0)
    (hR : ∀ k : Fin n, 0 ≤ direction p (v iR) (v k))
    (hLR : iL ≠ iR)
    {a : Fin n} (ha : cycDist iL iR ≤ cycDist iL a) :
    0 ≤ direction (v a) (v (nextIdx a)) p := by
  by_cases haR : a = iR
  · rw [haR, direction_cyclic2]
    exact hR (nextIdx iR)
  · have hda_gt : cycDist iL iR < cycDist iL a := by
      refine lt_of_le_of_ne ha fun heq => haR ?_
      have hn : 0 < n := by omega
      have h1 := heq
      simp only [cycDist] at h1
      ext
      have hiL := iL.isLt; have hiR := iR.isLt; have ha' := a.isLt
      have hsub : ∀ x < n, (x + n - iL.val + iL.val) % n = x := fun x hx => by
        rw [show x + n - iL.val + iL.val = x + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hx]
      have h2 : ((iR.val + n - iL.val) % n + iL.val) % n =
          ((a.val + n - iL.val) % n + iL.val) % n := by rw [h1]
      rw [Nat.mod_add_mod, Nat.mod_add_mod, hsub iR.val hiR, hsub a.val ha'] at h2
      exact h2.symm
    have hR_pos : 0 < cycDist iL iR := Nat.pos_of_ne_zero fun h0 =>
      hLR ((cycDist_eq_zero_iff iL iR).mp h0)
    have hside : direction (v iL) (v iR) (v a) < 0 :=
      isCCW_triple_cyclic hv iL iR a (by omega) hda_gt
    have h1 : direction (v iL) (v a) (v (nextIdx a)) ≤ 0 := by
      rw [direction_cyclic]; exact isCCW_le hv a iL
    have h2 : direction (v a) (v (nextIdx a)) (v iR) ≤ 0 := isCCW_le hv a iR
    rw [direction_cyclic2]
    exact wedge_front_arc_ge p (v iL) (v iR) (v a) (v (nextIdx a)) (hL a) (hR a) h1 h2 hside

/-- **Step 2 key lemma (front arc, `edgeSign 0 > 0`)**:
If `edgeSign 0 > 0`, `edgeSign mid > 0`, and `edgeSign b ≤ 0`:
- If `0 < b < mid < n`, then `direction p (v 0) (v mid) < 0`.
- If `0 < mid < b < n`, then `0 < direction p (v 0) (v mid)`. -/
private lemma step2_front_arc_dichotomy {n : Nat} {v : Fin n → ℝ × ℝ} (hv : IsCCW v) {p : ℝ × ℝ}
    (hp : p ∉ _root_.convexHull ℝ (Set.range v))
    (h0 : 0 < direction (v ⟨0, Nat.lt_of_lt_of_le (by norm_num) hv.1⟩)
      (v (nextIdx ⟨0, Nat.lt_of_lt_of_le (by norm_num) hv.1⟩)) p)
    {mid b : Fin n} (hmid_pos : 0 < mid.val) (hb_pos : 0 < b.val)
    (hmid : 0 < direction (v mid) (v (nextIdx mid)) p)
    (hb : direction (v b) (v (nextIdx b)) p ≤ 0) :
    (b.val < mid.val → direction p (v ⟨0, Nat.lt_of_lt_of_le (by norm_num) hv.1⟩) (v mid) < 0) ∧
    (mid.val < b.val → 0 < direction p (v ⟨0, Nat.lt_of_lt_of_le (by norm_num) hv.1⟩) (v mid)) := by
  have hn := hv.1
  have hn0 : 0 < n := by omega
  obtain ⟨⟨iL, hL⟩, ⟨iR, hR⟩⟩ := exists_tangents hv hp
  have hD_ne : direction p (v iL) (v iR) ≠ 0 := direction_tangents_ne_zero hv hp hL hR
  have hD : direction p (v iL) (v iR) < 0 := lt_of_le_of_ne (hL iR) hD_ne
  have hLR : iL ≠ iR := fun h => hD_ne (by subst h; exact direction_self_mid p (v iL))
  -- From h0 > 0, 0 is on the front arc: cycDist iL iR ≤ cycDist iL 0
  have h0_front : cycDist iL iR ≤ cycDist iL ⟨0, by omega⟩ := by
    by_contra hlt
    exact (not_le_of_gt h0) (edgeSign_le_zero_on_back_arc hv hL hR (not_le.mp hlt))
  -- From hmid > 0, mid is on the front arc: cycDist iL iR ≤ cycDist iL mid
  have hmid_front : cycDist iL iR ≤ cycDist iL mid := by
    by_contra hlt
    exact (not_le_of_gt hmid) (edgeSign_le_zero_on_back_arc hv hL hR (not_le.mp hlt))
  -- Note iL ≠ 0 because if iL = 0 then edgeSign 0 = direction p (v iL) (v 1) ≤ 0, contradicting h0
  have hiL_pos : 0 < iL.val := by
    by_contra h
    have hiL0 : iL = ⟨0, hn0⟩ := by ext; dsimp; omega
    have := hL (nextIdx ⟨0, hn0⟩)
    rw [hiL0, ← direction_cyclic2] at this
    linarith
  have hdist0 : cycDist iL ⟨0, hn0⟩ = n - iL.val := by
    simp only [cycDist]; rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
  have hiR_cases : iR.val = 0 ∨ iL.val < iR.val := by
    by_contra h; push Not at h
    have hiR_lt : iR.val < iL.val := lt_of_le_of_ne h.2 (fun heq => hLR (Fin.ext heq.symm))
    have hdistR : cycDist iL iR = iR.val + n - iL.val := by
      simp only [cycDist]; rw [Nat.mod_eq_of_lt (by omega)]
    rw [hdist0, hdistR] at h0_front
    omega
  have hmid_loc : mid.val < iL.val ∨ (iR.val ≠ 0 ∧ iR.val ≤ mid.val) := by
    by_cases hlt : mid.val < iL.val
    · exact Or.inl hlt
    · right
      have hdm : cycDist iL mid = mid.val - iL.val := by
        simp only [cycDist]
        rw [show mid.val + n - iL.val = (mid.val - iL.val) + n by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)]
      rcases hiR_cases with hiR0 | hiLR
      · have hdistR : cycDist iL iR = n - iL.val := by
          simp only [cycDist, hiR0, Nat.zero_add]; exact Nat.mod_eq_of_lt (by omega)
        omega
      · have hdistR : cycDist iL iR = iR.val - iL.val := by
          simp only [cycDist]
          rw [show iR.val + n - iL.val = (iR.val - iL.val) + n by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega)]
        omega
  have hb_not_strict_front1 : ¬ (b.val + 1 < iL.val) := by
    intro hlt
    have hnext : nextIdx b = ⟨b.val + 1, by omega⟩ := by
      ext; simp [nextIdx, Nat.mod_eq_of_lt (by omega : b.val + 1 < n)]
    have hside : direction (v iL) (v iR) (v b) < 0 := by
      have hdb : cycDist iL b = b.val + n - iL.val := by
        simp only [cycDist]; rw [Nat.mod_eq_of_lt (by omega)]
      have hdR : cycDist iL iR < cycDist iL b := by
        rcases hiR_cases with hiR0 | hiLR
        · have : cycDist iL iR = n - iL.val := by
            simp only [cycDist, hiR0, Nat.zero_add]; exact Nat.mod_eq_of_lt (by omega)
          omega
        · have : cycDist iL iR = iR.val - iL.val := by
            simp only [cycDist]
            rw [show iR.val + n - iL.val = (iR.val - iL.val) + n by omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt (by omega)]
          omega
      have hR_pos : 0 < cycDist iL iR := Nat.pos_of_ne_zero fun h0 =>
        hLR ((cycDist_eq_zero_iff iL iR).mp h0)
      exact isCCW_triple_cyclic hv iL iR b (by omega) hdR
    have h1 : direction (v iL) (v b) (v (nextIdx b)) < 0 := by
      rw [direction_cyclic]
      exact hv.2 b iL (by intro h; have := congrArg Fin.val h; omega)
        (by intro h; rw [hnext] at h; have := congrArg Fin.val h; dsimp at this; omega)
    have h2 : direction (v b) (v (nextIdx b)) (v iR) < 0 := by
      refine hv.2 b iR ?_ ?_
      · intro h; rcases hiR_cases with hiR0 | hiLR <;> (have := congrArg Fin.val h; omega)
      · intro h; rw [hnext] at h
        rcases hiR_cases with hiR0 | hiLR <;> (have := congrArg Fin.val h; dsimp at this; omega)
    have hpb : p ≠ v b := fun he => hp (subset_convexHull ℝ _ ⟨b, he.symm⟩)
    have hgt := wedge_front_arc_gt p (v iL) (v iR) (v b) (v (nextIdx b)) hD hpb (hL b) (hR b)
      h1 h2 hside
    rw [← direction_cyclic2] at hgt
    linarith
  have hb_not_strict_front2 : ¬ (iR.val ≠ 0 ∧ iR.val < b.val) := by
    rintro ⟨hiR0, hiRb⟩
    have hiLR : iL.val < iR.val := hiR_cases.resolve_left hiR0
    have hside : direction (v iL) (v iR) (v b) < 0 :=
      isCCW_triple hv hiLR hiRb
    have h1 : direction (v iL) (v b) (v (nextIdx b)) < 0 := by
      rw [direction_cyclic]
      refine hv.2 b iL (by intro h; have := congrArg Fin.val h; omega) ?_
      intro h
      have hval := congrArg Fin.val h
      simp only [nextIdx] at hval
      by_cases hbn : b.val + 1 = n
      · rw [hbn, Nat.mod_self] at hval; omega
      · rw [Nat.mod_eq_of_lt (by omega)] at hval; omega
    have h2 : direction (v b) (v (nextIdx b)) (v iR) < 0 := by
      refine hv.2 b iR (by intro h; have := congrArg Fin.val h; omega) ?_
      intro h
      have hval := congrArg Fin.val h
      simp only [nextIdx] at hval
      by_cases hbn : b.val + 1 = n
      · rw [hbn, Nat.mod_self] at hval; omega
      · rw [Nat.mod_eq_of_lt (by omega)] at hval; omega
    have hpb : p ≠ v b := fun he => hp (subset_convexHull ℝ _ ⟨b, he.symm⟩)
    have hgt := wedge_front_arc_gt p (v iL) (v iR) (v b) (v (nextIdx b)) hD hpb (hL b) (hR b)
      h1 h2 hside
    rw [← direction_cyclic2] at hgt
    linarith
  constructor
  · -- b.val < mid.val → direction p (v 0) (v mid) < 0
    intro hbmid
    have hmid_ge_R : iR.val ≠ 0 ∧ iR.val ≤ mid.val := by
      rcases hmid_loc with hlt | hge
      · omega
      · exact hge
    have hiLR : iL.val < iR.val := hiR_cases.resolve_left hmid_ge_R.1
    -- mid is on [iR, n) and 0 is strictly after mid on (iR, iL)!
    -- So direction p (v mid) (v 0) > 0, hence direction p (v 0) (v mid) < 0!
    by_cases hmidR : mid = iR
    · rw [hmidR]
      have hmid' : 0 < direction (v iR) (v (nextIdx iR)) p := hmidR ▸ hmid
      have hgt : 0 < direction p (v iR) (v ⟨0, hn0⟩) := by
        refine lt_of_le_of_ne (hR ⟨0, hn0⟩) (Ne.symm fun heq => ?_)
        by_cases hnext0 : nextIdx iR = ⟨0, hn0⟩
        · rw [hnext0, direction_cyclic2] at hmid'; linarith
        · have hlt : iR.val + 1 < n := by
            by_contra hge
            apply hnext0; ext; simp [nextIdx, show iR.val + 1 = n by omega]
          have hnext_val : (nextIdx iR).val = iR.val + 1 := by
            simp [nextIdx, Nat.mod_eq_of_lt hlt]
          have h1 : direction (v iR) (v ⟨0, hn0⟩) (v iL) < 0 := by
            have h0L := isCCW_triple_zero hv hiL_pos hiLR
            rwa [direction_cyclic2] at h0L
          have h2 : 0 < direction (v iR) (v ⟨0, hn0⟩) (v (nextIdx iR)) := by
            have htri' : direction (v ⟨0, hn0⟩) (v iR) (v (nextIdx iR)) < 0 :=
              isCCW_triple_zero hv (by omega) (by omega)
            rw [direction_swap_first]
            linarith
          have hprod := direction_collinear_ratio p (v iR) (v ⟨0, hn0⟩) (v iL) (v (nextIdx iR)) heq
          have hRL : 0 < direction p (v iR) (v iL) := by
            rw [direction_swap]; linarith
          have hRm : 0 < direction p (v iR) (v (nextIdx iR)) := by
            rw [← direction_cyclic2]; exact hmid'
          nlinarith
      rw [direction_swap]; linarith
    · -- mid is strictly inside (iR, n), so iL < iR < mid < n!
      have hiR_lt_mid : iR.val < mid.val :=
        lt_of_le_of_ne hmid_ge_R.2 (fun h => hmidR (Fin.ext h.symm))
      have hside : direction (v iL) (v iR) (v mid) < 0 := isCCW_triple hv hiLR hiR_lt_mid
      have h1 : direction (v iL) (v mid) (v ⟨0, hn0⟩) < 0 := by
        have := isCCW_triple_zero hv hiL_pos (by omega : iL.val < mid.val)
        rwa [direction_cyclic] at this
      have h2 : direction (v mid) (v ⟨0, hn0⟩) (v iR) < 0 := by
        have := isCCW_triple_zero hv (by omega : 0 < iR.val) hiR_lt_mid
        rwa [direction_cyclic2] at this
      have hpmid : p ≠ v mid := fun h => hp (subset_convexHull ℝ _ ⟨mid, h.symm⟩)
      have hgt := wedge_front_arc_gt p (v iL) (v iR) (v mid) (v ⟨0, hn0⟩) hD hpmid
        (hL mid) (hR mid) h1 h2 hside
      rw [direction_swap]; linarith
  · -- mid.val < b.val → 0 < direction p (v 0) (v mid)
    intro hmidb
    have hmid_lt_L : mid.val < iL.val := by
      rcases hmid_loc with hlt | ⟨hiR0, hge⟩
      · exact hlt
      · exfalso; exact hb_not_strict_front2 ⟨hiR0, by omega⟩
    -- 0 is on [iR, iL) and mid is strictly in (0, iL)!
    by_cases h0R : (⟨0, hn0⟩ : Fin n) = iR
    · -- iR = 0, so direction p (v 0) (v mid) ≥ 0; prove > 0!
      have hge : 0 ≤ direction p (v ⟨0, hn0⟩) (v mid) := h0R ▸ hR mid
      refine lt_of_le_of_ne hge (Ne.symm fun heq => ?_)
      have h1 : direction (v ⟨0, hn0⟩) (v mid) (v iL) < 0 :=
        isCCW_triple_zero hv hmid_pos hmid_lt_L
      have h2 : 0 < direction (v ⟨0, hn0⟩) (v mid) (v ⟨1, by omega⟩) := by
        by_cases hmid1 : mid.val = 1
        · have hmid_eq : mid = nextIdx ⟨0, hn0⟩ := by
            ext; simp [nextIdx, Nat.mod_eq_of_lt (by omega : 1 < n), hmid1]
          rw [← hmid_eq, direction_cyclic2] at h0
          linarith
        · have := isCCW_triple_zero hv (b := ⟨1, by omega⟩) (c := mid)
            (by dsimp; omega) (by dsimp; omega)
          rw [direction_swap] at this; linarith
      have hprod := direction_collinear_ratio p (v ⟨0, hn0⟩) (v mid) (v iL) (v ⟨1, by omega⟩) heq
      have h0L : 0 < direction p (v ⟨0, hn0⟩) (v iL) := by
        rw [h0R, direction_swap]; linarith
      have h01 : 0 < direction p (v ⟨0, hn0⟩) (v ⟨1, by omega⟩) := by
        have hnext0 : nextIdx (⟨0, hn0⟩ : Fin n) = ⟨1, by omega⟩ := by
          ext; simp [nextIdx, Nat.mod_eq_of_lt (by omega : 1 < n)]
        rw [← hnext0, ← direction_cyclic2]; exact h0
      nlinarith
    · -- iR ≠ 0, so 0 < mid < iL < iR < n, hence 0 is strictly inside (iR, iL)!
      have hiR0 : iR.val ≠ 0 := fun h => h0R (Fin.ext h.symm)
      have hiLR : iL.val < iR.val := hiR_cases.resolve_left hiR0
      have hside : direction (v iL) (v iR) (v ⟨0, hn0⟩) < 0 := by
        have := isCCW_triple_zero hv hiL_pos hiLR
        rwa [direction_cyclic] at this
      have h1 : direction (v iL) (v ⟨0, hn0⟩) (v mid) < 0 := by
        have := isCCW_triple_zero hv hmid_pos hmid_lt_L
        rwa [direction_cyclic2] at this
      have h2 : direction (v ⟨0, hn0⟩) (v mid) (v iR) < 0 :=
        isCCW_triple_zero hv hmid_pos (by omega)
      have hp0 : p ≠ v ⟨0, hn0⟩ :=
        fun h => hp (subset_convexHull ℝ _ ⟨⟨0, hn0⟩, h.symm⟩)
      exact wedge_front_arc_gt p (v iL) (v iR) (v ⟨0, hn0⟩) (v mid) hD hp0
        (hL ⟨0, hn0⟩) (hR ⟨0, hn0⟩) h1 h2 hside

/-- **Step 2 key lemma (back arc, `edgeSign 0 < 0`)**:
If `edgeSign 0 < 0`, `edgeSign mid < 0`, and `0 ≤ edgeSign a`:
- If `0 < a < mid < n`, then `0 < direction p (v 0) (v mid)`.
- If `0 < mid < a < n`, then `direction p (v 0) (v mid) < 0`. -/
private lemma step2_back_arc_dichotomy {n : Nat} {v : Fin n → ℝ × ℝ} (hv : IsCCW v) {p : ℝ × ℝ}
    (hp : p ∉ _root_.convexHull ℝ (Set.range v))
    (h0 : direction (v ⟨0, Nat.lt_of_lt_of_le (by norm_num) hv.1⟩)
      (v (nextIdx ⟨0, Nat.lt_of_lt_of_le (by norm_num) hv.1⟩)) p < 0)
    {mid a : Fin n} (hmid_pos : 0 < mid.val) (ha_pos : 0 < a.val)
    (hmid : direction (v mid) (v (nextIdx mid)) p < 0)
    (ha : 0 ≤ direction (v a) (v (nextIdx a)) p) :
    (a.val < mid.val → 0 < direction p (v ⟨0, Nat.lt_of_lt_of_le (by norm_num) hv.1⟩) (v mid)) ∧
    (mid.val < a.val → direction p (v ⟨0, Nat.lt_of_lt_of_le (by norm_num) hv.1⟩) (v mid) < 0) := by
  have hn := hv.1
  have hn0 : 0 < n := by omega
  obtain ⟨⟨iL, hL⟩, ⟨iR, hR⟩⟩ := exists_tangents hv hp
  have hD_ne : direction p (v iL) (v iR) ≠ 0 := direction_tangents_ne_zero hv hp hL hR
  have hD : direction p (v iL) (v iR) < 0 := lt_of_le_of_ne (hL iR) hD_ne
  have hLR : iL ≠ iR := fun h => hD_ne (by subst h; exact direction_self_mid p (v iL))
  have h0_back : cycDist iL ⟨0, by omega⟩ < cycDist iL iR := by
    by_contra hge
    exact (not_le_of_gt h0) (edgeSign_ge_zero_on_front_arc hv hL hR hLR (not_lt.mp hge))
  have hmid_back : cycDist iL mid < cycDist iL iR := by
    by_contra hge
    exact (not_le_of_gt hmid) (edgeSign_ge_zero_on_front_arc hv hL hR hLR (not_lt.mp hge))
  have hiR_pos : 0 < iR.val := by
    by_contra h
    have hiR0 : iR = ⟨0, hn0⟩ := by ext; dsimp; omega
    have := hR (nextIdx ⟨0, hn0⟩)
    rw [hiR0, ← direction_cyclic2] at this
    linarith
  have hiL_cases : iL.val = 0 ∨ iR.val < iL.val := by
    by_contra h; push Not at h
    have hiL_lt : iL.val < iR.val := lt_of_le_of_ne h.2 (fun heq => hLR (Fin.ext heq))
    have hdist0 : cycDist iL ⟨0, by omega⟩ = n - iL.val := by
      simp only [cycDist]; rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
    have hdistR : cycDist iL iR = iR.val - iL.val := by
      simp only [cycDist]
      rw [show iR.val + n - iL.val = (iR.val - iL.val) + n by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]
    omega
  have hmid_loc : mid.val < iR.val ∨ (iL.val ≠ 0 ∧ iL.val ≤ mid.val) := by
    by_cases hlt : mid.val < iR.val
    · exact Or.inl hlt
    · right
      rcases hiL_cases with hiL0 | hiRL
      · have hdm : cycDist iL mid = mid.val := by
          simp only [cycDist, hiL0, Nat.sub_zero, Nat.add_mod_right, Nat.mod_eq_of_lt mid.isLt]
        have hdR : cycDist iL iR = iR.val := by
          simp only [cycDist, hiL0, Nat.sub_zero, Nat.add_mod_right, Nat.mod_eq_of_lt iR.isLt]
        omega
      · refine ⟨by omega, ?_⟩
        by_contra hmlt
        have hdm : cycDist iL mid = mid.val + n - iL.val := by
          simp only [cycDist]; rw [Nat.mod_eq_of_lt (by omega)]
        have hdR : cycDist iL iR = iR.val + n - iL.val := by
          simp only [cycDist]; rw [Nat.mod_eq_of_lt (by omega)]
        omega
  have ha_not_strict_back1 : ¬ (a.val + 1 < iR.val) := by
    intro hlt
    have hnext : nextIdx a = ⟨a.val + 1, by omega⟩ := by
      ext; simp [nextIdx, Nat.mod_eq_of_lt (by omega : a.val + 1 < n)]
    have hside : 0 < direction (v iL) (v iR) (v a) := by
      have hda : cycDist iL a < cycDist iL iR := by
        rcases hiL_cases with hiL0 | hiRL
        · simp only [cycDist, hiL0, Nat.sub_zero, Nat.add_mod_right, Nat.mod_eq_of_lt a.isLt,
            Nat.mod_eq_of_lt iR.isLt]; omega
        · simp only [cycDist, Nat.mod_eq_of_lt (by omega : a.val + n - iL.val < n),
            Nat.mod_eq_of_lt (by omega : iR.val + n - iL.val < n)]; omega
      have hda_pos : 0 < cycDist iL a := Nat.pos_of_ne_zero fun h0 => by
        have := (cycDist_eq_zero_iff iL a).mp h0
        rcases hiL_cases with hiL0 | hiRL <;> (have := congrArg Fin.val this; omega)
      have htri := isCCW_triple_cyclic hv iL a iR (by omega) hda
      rw [direction_swap (v iL) (v iR) (v a)]; linarith
    have h1 : direction (v iL) (v a) (v (nextIdx a)) < 0 := by
      rw [direction_cyclic]
      refine hv.2 a iL ?_ ?_
      · intro h; rcases hiL_cases with hiL0 | hiRL <;> (have := congrArg Fin.val h; omega)
      · intro h; rw [hnext] at h
        rcases hiL_cases with hiL0 | hiRL <;> (have := congrArg Fin.val h; dsimp at this; omega)
    have h2 : direction (v a) (v (nextIdx a)) (v iR) < 0 := by
      refine hv.2 a iR (by intro h; have := congrArg Fin.val h; omega)
        (by intro h; rw [hnext] at h; have := congrArg Fin.val h; dsimp at this; omega)
    have hpa : p ≠ v a := fun he => hp (subset_convexHull ℝ _ ⟨a, he.symm⟩)
    have hlt' := wedge_back_arc_lt p (v iL) (v iR) (v a) (v (nextIdx a)) hD hpa (hL a) (hR a)
      h1 h2 hside
    rw [← direction_cyclic2] at hlt'
    linarith
  have ha_not_strict_back2 : ¬ (iL.val ≠ 0 ∧ iL.val < a.val) := by
    rintro ⟨hiL0, hiLa⟩
    have hiRL : iR.val < iL.val := hiL_cases.resolve_left hiL0
    have hside : 0 < direction (v iL) (v iR) (v a) := by
      have htri := isCCW_triple hv hiRL hiLa
      rw [direction_swap_first (v iR) (v iL) (v a)]; linarith
    have h1 : direction (v iL) (v a) (v (nextIdx a)) < 0 := by
      rw [direction_cyclic]
      refine hv.2 a iL (by intro h; have := congrArg Fin.val h; omega) ?_
      intro h
      have hval := congrArg Fin.val h
      simp only [nextIdx] at hval
      by_cases han : a.val + 1 = n
      · rw [han, Nat.mod_self] at hval; omega
      · rw [Nat.mod_eq_of_lt (by omega)] at hval; omega
    have h2 : direction (v a) (v (nextIdx a)) (v iR) < 0 := by
      refine hv.2 a iR (by intro h; have := congrArg Fin.val h; omega) ?_
      intro h
      have hval := congrArg Fin.val h
      simp only [nextIdx] at hval
      by_cases han : a.val + 1 = n
      · rw [han, Nat.mod_self] at hval; omega
      · rw [Nat.mod_eq_of_lt (by omega)] at hval; omega
    have hpa : p ≠ v a := fun he => hp (subset_convexHull ℝ _ ⟨a, he.symm⟩)
    have hlt' := wedge_back_arc_lt p (v iL) (v iR) (v a) (v (nextIdx a)) hD hpa (hL a) (hR a)
      h1 h2 hside
    rw [← direction_cyclic2] at hlt'
    linarith
  constructor
  · -- a.val < mid.val → 0 < direction p (v 0) (v mid)
    intro hamid
    have hmid_ge_L : iL.val ≠ 0 ∧ iL.val ≤ mid.val := by
      rcases hmid_loc with hlt | hge
      · omega
      · exact hge
    have hiRL : iR.val < iL.val := hiL_cases.resolve_left hmid_ge_L.1
    by_cases hmidL : mid = iL
    · rw [hmidL]
      have hmid' : direction (v iL) (v (nextIdx iL)) p < 0 := hmidL ▸ hmid
      have hlt : direction p (v iL) (v ⟨0, hn0⟩) < 0 := by
        refine lt_of_le_of_ne (hL ⟨0, hn0⟩) fun heq => ?_
        by_cases hnext0 : nextIdx iL = ⟨0, hn0⟩
        · rw [hnext0, direction_cyclic2] at hmid'; linarith
        · have hlt_n : iL.val + 1 < n := by
            by_contra hge
            apply hnext0; ext; simp [nextIdx, show iL.val + 1 = n by omega]
          have hnext_val : (nextIdx iL).val = iL.val + 1 := by
            simp [nextIdx, Nat.mod_eq_of_lt hlt_n]
          have h1 : direction (v iL) (v ⟨0, hn0⟩) (v iR) < 0 := by
            have := isCCW_triple_zero hv hiR_pos hiRL
            rwa [direction_cyclic2] at this
          have h2 : 0 < direction (v iL) (v ⟨0, hn0⟩) (v (nextIdx iL)) := by
            have htri := isCCW_triple_zero hv (b := iL) (c := nextIdx iL) (by omega) (by omega)
            rw [direction_swap_first]
            linarith
          have hprod := direction_collinear_ratio p (v iL) (v ⟨0, hn0⟩) (v iR) (v (nextIdx iL)) heq
          have hLm : direction p (v iL) (v (nextIdx iL)) < 0 := by
            rw [← direction_cyclic2]; exact hmid'
          nlinarith
      rw [direction_swap]; linarith
    · have hiL_lt_mid : iL.val < mid.val :=
        lt_of_le_of_ne hmid_ge_L.2 (fun h => hmidL (Fin.ext h.symm))
      have hside : 0 < direction (v iL) (v iR) (v mid) := by
        have := isCCW_triple hv hiRL hiL_lt_mid
        rw [direction_swap_first (v iR) (v iL) (v mid)]; linarith
      have h1 : direction (v iL) (v mid) (v ⟨0, hn0⟩) < 0 := by
        have := isCCW_triple_zero hv (b := iL) (c := mid) (by omega) hiL_lt_mid
        rwa [direction_cyclic] at this
      have h2 : direction (v mid) (v ⟨0, hn0⟩) (v iR) < 0 := by
        have := isCCW_triple_zero hv (b := iR) (c := mid) hiR_pos (by omega)
        rwa [direction_cyclic2] at this
      have hpmid : p ≠ v mid := fun h => hp (subset_convexHull ℝ _ ⟨mid, h.symm⟩)
      have hlt := wedge_back_arc_lt p (v iL) (v iR) (v mid) (v ⟨0, hn0⟩) hD hpmid
        (hL mid) (hR mid) h1 h2 hside
      rw [direction_swap]; linarith
  · -- mid.val < a.val → direction p (v 0) (v mid) < 0
    intro hmida
    have hmid_lt_R : mid.val < iR.val := by
      rcases hmid_loc with hlt | ⟨hiL0, hge⟩
      · exact hlt
      · exfalso; exact ha_not_strict_back2 ⟨hiL0, by omega⟩
    by_cases h0L : (⟨0, hn0⟩ : Fin n) = iL
    · have hle : direction p (v ⟨0, hn0⟩) (v mid) ≤ 0 := h0L ▸ hL mid
      refine lt_of_le_of_ne hle fun heq => ?_
      have h1 : direction (v ⟨0, hn0⟩) (v mid) (v iR) < 0 :=
        isCCW_triple_zero hv hmid_pos hmid_lt_R
      have h2 : 0 < direction (v ⟨0, hn0⟩) (v mid) (v ⟨1, by omega⟩) := by
        by_cases hmid1 : mid.val = 1
        · have hmid_eq : mid = nextIdx ⟨0, hn0⟩ := by
            ext; simp [nextIdx, Nat.mod_eq_of_lt (by omega : 1 < n), hmid1]
          rw [← hmid_eq, direction_cyclic2] at h0
          linarith
        · have := isCCW_triple_zero hv (b := ⟨1, by omega⟩) (c := mid)
            (by dsimp; omega) (by dsimp; omega)
          rw [direction_swap] at this; linarith
      have hprod := direction_collinear_ratio p (v ⟨0, hn0⟩) (v mid) (v iR) (v ⟨1, by omega⟩) heq
      have h0R : direction p (v ⟨0, hn0⟩) (v iR) < 0 := h0L ▸ hD
      have h01 : direction p (v ⟨0, hn0⟩) (v ⟨1, by omega⟩) < 0 := by
        have hnext0 : nextIdx (⟨0, hn0⟩ : Fin n) = ⟨1, by omega⟩ := by
          ext; simp [nextIdx, Nat.mod_eq_of_lt (by omega : 1 < n)]
        rw [← hnext0, ← direction_cyclic2]; exact h0
      nlinarith
    · have hiL0 : iL.val ≠ 0 := fun h => h0L (Fin.ext h.symm)
      have hiRL : iR.val < iL.val := hiL_cases.resolve_left hiL0
      have hside : 0 < direction (v iL) (v iR) (v ⟨0, hn0⟩) := by
        have := isCCW_triple_zero hv hiR_pos hiRL
        rw [direction_swap_first (v iR) (v iL) (v ⟨0, hn0⟩), ← direction_cyclic]
        linarith
      have h1 : direction (v iL) (v ⟨0, hn0⟩) (v mid) < 0 := by
        have := isCCW_triple_zero hv hmid_pos (by omega : mid.val < iL.val)
        rwa [direction_cyclic2] at this
      have h2 : direction (v ⟨0, hn0⟩) (v mid) (v iR) < 0 :=
        isCCW_triple_zero hv hmid_pos hmid_lt_R
      have hp0 : p ≠ v ⟨0, hn0⟩ :=
        fun h => hp (subset_convexHull ℝ _ ⟨⟨0, hn0⟩, h.symm⟩)
      exact wedge_back_arc_lt p (v iL) (v iR) (v ⟨0, hn0⟩) (v mid) hD hp0
        (hL ⟨0, hn0⟩) (hR ⟨0, hn0⟩) h1 h2 hside

/-! ### The `O(log n)` `FreeM` tangent-search program -/

private def mapIdx {n : Nat} (ccw : Bool) (i : Fin n) : Fin n :=
  if ccw then i else revIdx i

private def askEdge {n : Nat} (ccw : Bool) (i : Fin n) : FreeM (TangentQuery n) Ordering :=
  FreeM.lift (.orient (.vertex (mapIdx ccw i)) (.vertex (mapIdx ccw (nextIdx i))) .query)

private def askRay {n : Nat} (ccw : Bool) (i j : Fin n) : FreeM (TangentQuery n) Ordering :=
  FreeM.lift (.orient .query (.vertex (mapIdx ccw i)) (.vertex (mapIdx ccw j)))

/-- Binary search in `(lo, hi)` for an edge of opposite (or zero) sign relative to `edge 0`. -/
private def findOpp {n : Nat} (hn : 0 < n) (ccw : Bool) (startPos : Bool) :
    Nat → Nat → Nat → FreeM (TangentQuery n) (Fin n)
  | lo, _, 0 => pure (finMod hn lo)
  | lo, hi, fuel + 1 =>
    match decide (hi ≤ lo + 1) with
    | true => pure (finMod hn lo)
    | false =>
      let mid := (lo + hi) / 2
      let midIdx := finMod hn mid
      askEdge ccw midIdx >>= fun ord =>
        match (startPos && ord != .gt) || (!startPos && ord != .lt) with
        | true => pure midIdx
        | false =>
          askRay ccw ⟨0, hn⟩ midIdx >>= fun ray =>
            match (startPos && ray == .gt) || (!startPos && ray == .lt) with
            | true => findOpp hn ccw startPos mid hi fuel
            | false => findOpp hn ccw startPos lo mid fuel

/-- Binary search along the cyclic arc `[start, start + len]` for a sign transition.
When `findLeft = true`, requires `edgeSign start ≥ 0` and `edgeSign (start + len) ≤ 0`, returning
an index `iL` with `edgeSign (prevIdx iL) ≥ 0` and `edgeSign iL ≤ 0`.
When `findLeft = false`, requires `edgeSign start ≤ 0` and `edgeSign (start + len) ≥ 0`, returning
an index `iR` with `edgeSign (prevIdx iR) ≤ 0` and `edgeSign iR ≥ 0`. -/
private def binSearchTransition {n : Nat} (hn : 0 < n) (ccw : Bool) (findLeft : Bool) :
    Nat → Nat → Nat → FreeM (TangentQuery n) (Fin n)
  | start, _, 0 => pure (finMod hn (start + 1))
  | start, len, fuel + 1 =>
    match decide (len ≤ 1) with
    | true => pure (finMod hn (start + 1))
    | false =>
      let half := len / 2
      let midIdx := finMod hn (start + half)
      askEdge ccw midIdx >>= fun ord =>
        match (findLeft && ord != .lt) || (!findLeft && ord != .gt) with
        | true => binSearchTransition hn ccw findLeft (start + half) (len - half) fuel
        | false => binSearchTransition hn ccw findLeft start half fuel

/-- Complete `O(log n)` tangent-search program for `3 ≤ n`. -/
private def tangentSearch {n : Nat} (hn : 3 ≤ n) :
    FreeM (TangentQuery n) (Option (Fin n × Fin n)) :=
  have hn0 : 0 < n := by omega
  let fuel := Nat.clog 2 n
  let i0 : Fin n := ⟨0, hn0⟩
  let i1 : Fin n := ⟨1, by omega⟩
  let i2 : Fin n := ⟨2, by omega⟩
  FreeM.lift (.orient (.vertex i0) (.vertex i1) (.vertex i2)) >>= fun orientOrd =>
    let ccw := orientOrd == .lt
    askEdge ccw i0 >>= fun ord0 =>
      match ord0 with
      | .eq =>
        askEdge ccw i1 >>= fun ord1 =>
          match ord1 != .gt with
          | true =>
            binSearchTransition hn0 ccw false 1 (n - 1) fuel >>= fun iR =>
              pure (some (mapIdx ccw i1, mapIdx ccw iR))
          | false =>
            binSearchTransition hn0 ccw true 1 (n - 1) fuel >>= fun iL =>
              pure (some (mapIdx ccw iL, mapIdx ccw i1))
      | .gt =>
        findOpp hn0 ccw true 0 n fuel >>= fun b =>
          binSearchTransition hn0 ccw true 0 b.val fuel >>= fun iL =>
            binSearchTransition hn0 ccw false b.val (n - b.val) fuel >>= fun iR =>
              pure (some (mapIdx ccw iL, mapIdx ccw iR))
      | .lt =>
        findOpp hn0 ccw false 0 n fuel >>= fun a =>
          binSearchTransition hn0 ccw false 0 a.val fuel >>= fun iR =>
            binSearchTransition hn0 ccw true a.val (n - a.val) fuel >>= fun iL =>
              pure (some (mapIdx ccw iL, mapIdx ccw iR))

/-! ### Query-count bounds for `findOpp`, `binSearchTransition`, and `tangentSearch` -/

private lemma countQueries_askEdge {n : Nat} (oracle : {ι : Type} → TangentQuery n ι → ι)
    (ccw : Bool) (i : Fin n) :
    (askEdge ccw i).countQueries oracle = 1 := by
  simp [askEdge, FreeM.countQueries, FreeM.cost]

private lemma countQueries_askRay {n : Nat} (oracle : {ι : Type} → TangentQuery n ι → ι)
    (ccw : Bool) (i j : Fin n) :
    (askRay ccw i j).countQueries oracle = 1 := by
  simp [askRay, FreeM.countQueries, FreeM.cost]

private lemma countQueries_findOpp_le {n : Nat} (hn : 0 < n)
    (oracle : {ι : Type} → TangentQuery n ι → ι) (ccw startPos : Bool) :
    ∀ (fuel lo hi : Nat),
      (findOpp hn ccw startPos lo hi fuel).countQueries oracle ≤ 2 * fuel := by
  intro fuel
  induction fuel with
  | zero => intro lo hi; simp [findOpp]
  | succ fuel ih =>
    intro lo hi
    unfold findOpp
    cases decide (hi ≤ lo + 1)
    · simp only [FreeM.countQueries_bind, countQueries_askEdge]
      cases ((startPos && FreeM.eval oracle (askEdge ccw (finMod hn ((lo + hi) / 2))) != .gt) ||
          (!startPos && FreeM.eval oracle (askEdge ccw (finMod hn ((lo + hi) / 2))) != .lt))
      · simp only [FreeM.countQueries_bind, countQueries_askRay]
        cases ((startPos &&
            FreeM.eval oracle (askRay ccw ⟨0, hn⟩ (finMod hn ((lo + hi) / 2))) == .gt) ||
            (!startPos &&
            FreeM.eval oracle (askRay ccw ⟨0, hn⟩ (finMod hn ((lo + hi) / 2))) == .lt))
        · dsimp only; have := ih lo ((lo + hi) / 2); omega
        · dsimp only; have := ih ((lo + hi) / 2) hi; omega
      · simp; omega
    · simp

private lemma countQueries_binSearchTransition_le {n : Nat} (hn : 0 < n)
    (oracle : {ι : Type} → TangentQuery n ι → ι) (ccw findLeft : Bool) :
    ∀ (fuel start len : Nat),
      (binSearchTransition hn ccw findLeft start len fuel).countQueries oracle ≤ fuel := by
  intro fuel
  induction fuel with
  | zero => intro start len; simp [binSearchTransition]
  | succ fuel ih =>
    intro start len
    unfold binSearchTransition
    cases decide (len ≤ 1)
    · simp only [FreeM.countQueries_bind, countQueries_askEdge]
      cases ((findLeft && FreeM.eval oracle (askEdge ccw (finMod hn (start + len / 2))) != .lt) ||
          (!findLeft && FreeM.eval oracle (askEdge ccw (finMod hn (start + len / 2))) != .gt))
      · dsimp only; have := ih start (len / 2); omega
      · dsimp only; have := ih (start + len / 2) (len - len / 2); omega
    · simp

private lemma countQueries_tangentSearch_le {n : Nat} (hn : 3 ≤ n)
    (oracle : {ι : Type} → TangentQuery n ι → ι) :
    (tangentSearch hn).countQueries oracle ≤ 4 * (1 + Nat.clog 2 n) := by
  unfold tangentSearch
  simp only [FreeM.countQueries_bind, FreeM.countQueries_lift, FreeM.eval_lift,
    countQueries_askEdge]
  set ccw := oracle (.orient (.vertex ⟨0, by omega⟩)
    (.vertex ⟨1, by omega⟩) (.vertex ⟨2, by omega⟩)) == .lt
  cases h : FreeM.eval oracle (askEdge ccw ⟨0, by omega⟩)
  · -- .lt
    simp only [FreeM.countQueries_bind, FreeM.countQueries_pure]
    have h1 := countQueries_findOpp_le (by omega : 0 < n) oracle ccw false (Nat.clog 2 n) 0 n
    have h2 := countQueries_binSearchTransition_le (by omega : 0 < n) oracle ccw false
      (Nat.clog 2 n) 0 (FreeM.eval oracle (findOpp (by omega) ccw false 0 n (Nat.clog 2 n))).val
    have h3 := countQueries_binSearchTransition_le (by omega : 0 < n) oracle ccw true
      (Nat.clog 2 n) (FreeM.eval oracle (findOpp (by omega) ccw false 0 n (Nat.clog 2 n))).val
      (n - (FreeM.eval oracle (findOpp (by omega) ccw false 0 n (Nat.clog 2 n))).val)
    omega
  · -- .eq
    simp only [FreeM.countQueries_bind, countQueries_askEdge]
    cases (FreeM.eval oracle (askEdge ccw ⟨1, by omega⟩) != .gt)
    · simp only [FreeM.countQueries_bind, FreeM.countQueries_pure]
      have h1 := countQueries_binSearchTransition_le (by omega : 0 < n) oracle ccw true
        (Nat.clog 2 n) 1 (n - 1)
      omega
    · simp only [FreeM.countQueries_bind, FreeM.countQueries_pure]
      have h1 := countQueries_binSearchTransition_le (by omega : 0 < n) oracle ccw false
        (Nat.clog 2 n) 1 (n - 1)
      omega
  · -- .gt
    simp only [FreeM.countQueries_bind, FreeM.countQueries_pure]
    have h1 := countQueries_findOpp_le (by omega : 0 < n) oracle ccw true (Nat.clog 2 n) 0 n
    have h2 := countQueries_binSearchTransition_le (by omega : 0 < n) oracle ccw true
      (Nat.clog 2 n) 0 (FreeM.eval oracle (findOpp (by omega) ccw true 0 n (Nat.clog 2 n))).val
    have h3 := countQueries_binSearchTransition_le (by omega : 0 < n) oracle ccw false
      (Nat.clog 2 n) (FreeM.eval oracle (findOpp (by omega) ccw true 0 n (Nat.clog 2 n))).val
      (n - (FreeM.eval oracle (findOpp (by omega) ccw true 0 n (Nat.clog 2 n))).val)
    omega

/-! ### Correctness of `findOpp`, `binSearchTransition`, and `tangentSearch` -/

private lemma compare_zero_eq_lt {x : ℝ} : compare x 0 = .lt ↔ x < 0 :=
  compare_lt_iff_lt

private lemma compare_zero_eq_gt {x : ℝ} : compare x 0 = .gt ↔ 0 < x :=
  compare_gt_iff_gt

private lemma compare_zero_eq_eq {x : ℝ} : compare x 0 = .eq ↔ x = 0 :=
  compare_eq_iff_eq

private lemma eval_findOpp_pos {n : Nat} (hn : 0 < n) (a : TangentPolygon ℝ n) (p : ℝ × ℝ)
    (ccw : Bool) (hv : IsCCW (fun i => a[mapIdx ccw i]))
    (hp : p ∉ _root_.convexHull ℝ (Set.range fun i => a[mapIdx ccw i]))
    (h0 : 0 < direction a[mapIdx ccw ⟨0, hn⟩] a[mapIdx ccw (nextIdx ⟨0, hn⟩)] p) :
    ∀ (fuel lo hi : Nat), hi ≤ n → hi - lo ≤ 2 ^ fuel →
      (∃ b : Nat, lo < b ∧ b < hi ∧
        direction a[mapIdx ccw (finMod hn b)] a[mapIdx ccw (nextIdx (finMod hn b))] p ≤ 0) →
      let r := (findOpp hn ccw true lo hi fuel).eval (tangentOracle a p)
      0 < r.val ∧ direction a[mapIdx ccw r] a[mapIdx ccw (nextIdx r)] p ≤ 0 := by
  intro fuel
  induction fuel with
  | zero =>
    intro lo hi _ hlen ⟨b, hlb, hbh, _⟩
    simp only [Nat.pow_zero] at hlen
    omega
  | succ fuel ih =>
    intro lo hi hhi hlen ⟨b, hlb, hbh, hb⟩
    dsimp only
    unfold findOpp
    have hnotle : decide (hi ≤ lo + 1) = false := decide_eq_false (by omega)
    simp only [hnotle]
    simp only [FreeM.eval_bind, askEdge, FreeM.eval_lift, tangentOracle, Bool.true_and,
      Bool.not_true, Bool.false_and, Bool.or_false]
    set mid := (lo + hi) / 2 with hmid_def
    set midIdx := finMod hn mid with hmidIdx_def
    have hmid_lt : mid < n := by omega
    have hmid_val : midIdx.val = mid := Nat.mod_eq_of_lt hmid_lt
    have hmid_pos : 0 < midIdx.val := by omega
    by_cases hord : (compare (direction a[mapIdx ccw midIdx] a[mapIdx ccw (nextIdx midIdx)] p) 0 !=
        Ordering.gt) = true
    · simp only [← hmid_def, ← hmidIdx_def, hord, FreeM.eval_pure]
      refine ⟨hmid_pos, ?_⟩
      by_contra hgt
      have hcmp : compare (direction a[mapIdx ccw midIdx] a[mapIdx ccw (nextIdx midIdx)] p) 0 =
          .gt := compare_zero_eq_gt.mpr (not_le.mp hgt)
      rw [hcmp] at hord; simp at hord
    · have hordF : (compare (direction a[mapIdx ccw midIdx] a[mapIdx ccw (nextIdx midIdx)] p) 0 !=
          Ordering.gt) = false := Bool.eq_false_iff.mpr hord
      simp only [← hmid_def, ← hmidIdx_def, hordF]
      simp only [FreeM.eval_bind, askRay, FreeM.eval_lift, tangentOracle]
      have hmid_gt : 0 < direction a[mapIdx ccw midIdx] a[mapIdx ccw (nextIdx midIdx)] p := by
        have hcmp : compare (direction a[mapIdx ccw midIdx] a[mapIdx ccw (nextIdx midIdx)] p) 0 =
            .gt := by
          cases hc : compare (direction a[mapIdx ccw midIdx] a[mapIdx ccw (nextIdx midIdx)] p) 0
          · rw [hc] at hordF; simp at hordF
          · rw [hc] at hordF; simp at hordF
          · rfl
        exact compare_zero_eq_gt.mp hcmp
      have hb_lt : b < n := by omega
      have hb_val : (finMod hn b).val = b := Nat.mod_eq_of_lt hb_lt
      have hdich := step2_front_arc_dichotomy hv hp h0 hmid_pos (by omega : 0 < (finMod hn b).val)
        hmid_gt hb
      by_cases hray : (compare (direction p a[mapIdx ccw ⟨0, hn⟩] a[mapIdx ccw midIdx]) 0 ==
          Ordering.gt) = true
      · simp only [hray]
        have hray_gt : 0 < direction p a[mapIdx ccw ⟨0, hn⟩] a[mapIdx ccw midIdx] :=
          compare_zero_eq_gt.mp (beq_iff_eq.mp hray)
        have hmb : mid < b := by
          by_contra hle
          by_cases heq : b = mid
          · subst heq; simp only [← hmidIdx_def] at hb; linarith
          · have hlt : (finMod hn b).val < midIdx.val := by omega
            linarith [hdich.1 hlt]
        exact ih mid hi hhi (by rw [Nat.pow_succ] at hlen; omega) ⟨b, hmb, hbh, hb⟩
      · have hrayF : (compare (direction p a[mapIdx ccw ⟨0, hn⟩] a[mapIdx ccw midIdx]) 0 ==
            Ordering.gt) = false := Bool.eq_false_iff.mpr hray
        simp only [hrayF]
        have hray_le : direction p a[mapIdx ccw ⟨0, hn⟩] a[mapIdx ccw midIdx] ≤ 0 := by
          by_contra hgt
          have hcmp := compare_zero_eq_gt.mpr (not_le.mp hgt)
          rw [hcmp] at hrayF; simp at hrayF
        have hbm : b < mid := by
          by_contra hge
          by_cases heq : b = mid
          · subst heq; simp only [← hmidIdx_def] at hb; linarith
          · have hlt : midIdx.val < (finMod hn b).val := by omega
            linarith [hdich.2 hlt]
        exact ih lo mid (by omega) (by rw [Nat.pow_succ] at hlen; omega) ⟨b, hlb, hbm, hb⟩

private lemma eval_findOpp_neg {n : Nat} (hn : 0 < n) (a : TangentPolygon ℝ n) (p : ℝ × ℝ)
    (ccw : Bool) (hv : IsCCW (fun i => a[mapIdx ccw i]))
    (hp : p ∉ _root_.convexHull ℝ (Set.range fun i => a[mapIdx ccw i]))
    (h0 : direction a[mapIdx ccw ⟨0, hn⟩] a[mapIdx ccw (nextIdx ⟨0, hn⟩)] p < 0) :
    ∀ (fuel lo hi : Nat), hi ≤ n → hi - lo ≤ 2 ^ fuel →
      (∃ b : Nat, lo < b ∧ b < hi ∧
        0 ≤ direction a[mapIdx ccw (finMod hn b)] a[mapIdx ccw (nextIdx (finMod hn b))] p) →
      let r := (findOpp hn ccw false lo hi fuel).eval (tangentOracle a p)
      0 < r.val ∧ 0 ≤ direction a[mapIdx ccw r] a[mapIdx ccw (nextIdx r)] p := by
  intro fuel
  induction fuel with
  | zero =>
    intro lo hi _ hlen ⟨b, hlb, hbh, _⟩
    simp only [Nat.pow_zero] at hlen
    omega
  | succ fuel ih =>
    intro lo hi hhi hlen ⟨b, hlb, hbh, hb⟩
    dsimp only
    unfold findOpp
    have hnotle : decide (hi ≤ lo + 1) = false := decide_eq_false (by omega)
    simp only [hnotle]
    simp only [FreeM.eval_bind, askEdge, FreeM.eval_lift, tangentOracle, Bool.false_and,
      Bool.not_false, Bool.true_and, Bool.false_or]
    set mid := (lo + hi) / 2 with hmid_def
    set midIdx := finMod hn mid with hmidIdx_def
    have hmid_lt : mid < n := by omega
    have hmid_val : midIdx.val = mid := Nat.mod_eq_of_lt hmid_lt
    have hmid_pos : 0 < midIdx.val := by omega
    by_cases hord : (compare (direction a[mapIdx ccw midIdx] a[mapIdx ccw (nextIdx midIdx)] p) 0 !=
        Ordering.lt) = true
    · simp only [← hmid_def, ← hmidIdx_def, hord, FreeM.eval_pure]
      refine ⟨hmid_pos, ?_⟩
      by_contra hlt
      have hcmp : compare (direction a[mapIdx ccw midIdx] a[mapIdx ccw (nextIdx midIdx)] p) 0 =
          .lt := compare_zero_eq_lt.mpr (not_le.mp hlt)
      rw [hcmp] at hord; simp at hord
    · have hordF : (compare (direction a[mapIdx ccw midIdx] a[mapIdx ccw (nextIdx midIdx)] p) 0 !=
          Ordering.lt) = false := Bool.eq_false_iff.mpr hord
      simp only [← hmid_def, ← hmidIdx_def, hordF]
      simp only [FreeM.eval_bind, askRay, FreeM.eval_lift, tangentOracle]
      have hmid_lt' : direction a[mapIdx ccw midIdx] a[mapIdx ccw (nextIdx midIdx)] p < 0 := by
        have hcmp : compare (direction a[mapIdx ccw midIdx] a[mapIdx ccw (nextIdx midIdx)] p) 0 =
            .lt := by
          cases hc : compare (direction a[mapIdx ccw midIdx] a[mapIdx ccw (nextIdx midIdx)] p) 0
          · rfl
          · rw [hc] at hordF; simp at hordF
          · rw [hc] at hordF; simp at hordF
        exact compare_zero_eq_lt.mp hcmp
      have hb_lt : b < n := by omega
      have hb_val : (finMod hn b).val = b := Nat.mod_eq_of_lt hb_lt
      have hdich := step2_back_arc_dichotomy hv hp h0 hmid_pos (by omega : 0 < (finMod hn b).val)
        hmid_lt' hb
      by_cases hray : (compare (direction p a[mapIdx ccw ⟨0, hn⟩] a[mapIdx ccw midIdx]) 0 ==
          Ordering.lt) = true
      · simp only [hray]
        have hray_lt : direction p a[mapIdx ccw ⟨0, hn⟩] a[mapIdx ccw midIdx] < 0 :=
          compare_zero_eq_lt.mp (beq_iff_eq.mp hray)
        have hmb : mid < b := by
          by_contra hle
          by_cases heq : b = mid
          · subst heq; simp only [← hmidIdx_def] at hb; linarith
          · have hlt : (finMod hn b).val < midIdx.val := by omega
            linarith [hdich.1 hlt]
        exact ih mid hi hhi (by rw [Nat.pow_succ] at hlen; omega) ⟨b, hmb, hbh, hb⟩
      · have hrayF : (compare (direction p a[mapIdx ccw ⟨0, hn⟩] a[mapIdx ccw midIdx]) 0 ==
            Ordering.lt) = false := Bool.eq_false_iff.mpr hray
        simp only [hrayF]
        have hray_ge : 0 ≤ direction p a[mapIdx ccw ⟨0, hn⟩] a[mapIdx ccw midIdx] := by
          by_contra hlt
          have hcmp := compare_zero_eq_lt.mpr (not_le.mp hlt)
          rw [hcmp] at hrayF; simp at hrayF
        have hbm : b < mid := by
          by_contra hge
          by_cases heq : b = mid
          · subst heq; simp only [← hmidIdx_def] at hb; linarith
          · have hlt : midIdx.val < (finMod hn b).val := by omega
            linarith [hdich.2 hlt]
        exact ih lo mid (by omega) (by rw [Nat.pow_succ] at hlen; omega) ⟨b, hlb, hbm, hb⟩

private lemma eval_binSearchTransition_left {n : Nat} (hn : 0 < n) (a : TangentPolygon ℝ n)
    (p : ℝ × ℝ) (ccw : Bool) :
    ∀ (fuel start len : Nat), 1 ≤ len → len ≤ 2 ^ fuel →
      0 ≤ direction a[mapIdx ccw (finMod hn start)]
            a[mapIdx ccw (nextIdx (finMod hn start))] p →
      direction a[mapIdx ccw (finMod hn (start + len))]
        a[mapIdx ccw (nextIdx (finMod hn (start + len)))] p ≤ 0 →
      let r := (binSearchTransition hn ccw true start len fuel).eval (tangentOracle a p)
      0 ≤ direction a[mapIdx ccw (prevIdx r)] a[mapIdx ccw r] p ∧
        direction a[mapIdx ccw r] a[mapIdx ccw (nextIdx r)] p ≤ 0 := by
  intro fuel
  induction fuel with
  | zero =>
    intro start len h1 hlen hstart hend
    simp only [Nat.pow_zero] at hlen
    have hlen1 : len = 1 := by omega
    subst hlen1
    simp only [binSearchTransition, FreeM.eval_pure]
    have hprev : prevIdx (finMod hn (start + 1)) = finMod hn start := by
      rw [← nextIdx_finMod hn start, prevIdx_nextIdx]
    simpa only [hprev, nextIdx_finMod] using And.intro hstart hend
  | succ fuel ih =>
    intro start len h1 hlen hstart hend
    dsimp only
    unfold binSearchTransition
    by_cases hle1 : len ≤ 1
    · have hd : decide (len ≤ 1) = true := decide_eq_true hle1
      simp only [hd, FreeM.eval_pure]
      have hlen1 : len = 1 := by omega
      subst hlen1
      have hprev : prevIdx (finMod hn (start + 1)) = finMod hn start := by
        rw [← nextIdx_finMod hn start, prevIdx_nextIdx]
      simpa only [hprev, nextIdx_finMod] using And.intro hstart hend
    · have hd : decide (len ≤ 1) = false := decide_eq_false hle1
      simp only [hd]
      simp only [FreeM.eval_bind, askEdge, FreeM.eval_lift, tangentOracle, Bool.true_and,
        Bool.not_true, Bool.false_and, Bool.or_false]
      set half := len / 2 with hhalf_def
      set midIdx := finMod hn (start + half) with hmidIdx_def
      by_cases hord :
          (compare (direction a[mapIdx ccw midIdx] a[mapIdx ccw (nextIdx midIdx)] p) 0 !=
            Ordering.lt) = true
      · simp only [← hhalf_def, ← hmidIdx_def, hord]
        have hmid_ge : 0 ≤ direction a[mapIdx ccw midIdx] a[mapIdx ccw (nextIdx midIdx)] p := by
          by_contra hlt
          have hcmp := compare_zero_eq_lt.mpr (not_le.mp hlt)
          rw [hcmp] at hord; simp at hord
        have hsum : start + half + (len - half) = start + len := by omega
        exact ih (start + half) (len - half) (by omega) (by rw [Nat.pow_succ] at hlen; omega)
          hmid_ge (by simpa only [hsum] using hend)
      · have hordF : (compare (direction a[mapIdx ccw midIdx] a[mapIdx ccw (nextIdx midIdx)] p) 0 !=
            Ordering.lt) = false := Bool.eq_false_iff.mpr hord
        simp only [← hhalf_def, ← hmidIdx_def, hordF]
        have hmid_le : direction a[mapIdx ccw midIdx] a[mapIdx ccw (nextIdx midIdx)] p ≤ 0 := by
          have hcmp : compare (direction a[mapIdx ccw midIdx] a[mapIdx ccw (nextIdx midIdx)] p) 0 =
              .lt := by
            cases hc : compare (direction a[mapIdx ccw midIdx] a[mapIdx ccw (nextIdx midIdx)] p) 0
            · rfl
            · rw [hc] at hordF; simp at hordF
            · rw [hc] at hordF; simp at hordF
          exact (compare_zero_eq_lt.mp hcmp).le
        exact ih start half (by omega) (by rw [Nat.pow_succ] at hlen; omega) hstart hmid_le

private lemma eval_binSearchTransition_right {n : Nat} (hn : 0 < n) (a : TangentPolygon ℝ n)
    (p : ℝ × ℝ) (ccw : Bool) :
    ∀ (fuel start len : Nat), 1 ≤ len → len ≤ 2 ^ fuel →
      direction a[mapIdx ccw (finMod hn start)]
        a[mapIdx ccw (nextIdx (finMod hn start))] p ≤ 0 →
      0 ≤ direction a[mapIdx ccw (finMod hn (start + len))]
            a[mapIdx ccw (nextIdx (finMod hn (start + len)))] p →
      let r := (binSearchTransition hn ccw false start len fuel).eval (tangentOracle a p)
      direction a[mapIdx ccw (prevIdx r)] a[mapIdx ccw r] p ≤ 0 ∧
        0 ≤ direction a[mapIdx ccw r] a[mapIdx ccw (nextIdx r)] p := by
  intro fuel
  induction fuel with
  | zero =>
    intro start len h1 hlen hstart hend
    simp only [Nat.pow_zero] at hlen
    have hlen1 : len = 1 := by omega
    subst hlen1
    simp only [binSearchTransition, FreeM.eval_pure]
    have hprev : prevIdx (finMod hn (start + 1)) = finMod hn start := by
      rw [← nextIdx_finMod hn start, prevIdx_nextIdx]
    simpa only [hprev, nextIdx_finMod] using And.intro hstart hend
  | succ fuel ih =>
    intro start len h1 hlen hstart hend
    dsimp only
    unfold binSearchTransition
    by_cases hle1 : len ≤ 1
    · have hd : decide (len ≤ 1) = true := decide_eq_true hle1
      simp only [hd, FreeM.eval_pure]
      have hlen1 : len = 1 := by omega
      subst hlen1
      have hprev : prevIdx (finMod hn (start + 1)) = finMod hn start := by
        rw [← nextIdx_finMod hn start, prevIdx_nextIdx]
      simpa only [hprev, nextIdx_finMod] using And.intro hstart hend
    · have hd : decide (len ≤ 1) = false := decide_eq_false hle1
      simp only [hd]
      simp only [FreeM.eval_bind, askEdge, FreeM.eval_lift, tangentOracle, Bool.false_and,
        Bool.not_false, Bool.true_and, Bool.false_or]
      set half := len / 2 with hhalf_def
      set midIdx := finMod hn (start + half) with hmidIdx_def
      by_cases hord :
          (compare (direction a[mapIdx ccw midIdx] a[mapIdx ccw (nextIdx midIdx)] p) 0 !=
            Ordering.gt) = true
      · simp only [← hhalf_def, ← hmidIdx_def, hord]
        have hmid_le : direction a[mapIdx ccw midIdx] a[mapIdx ccw (nextIdx midIdx)] p ≤ 0 := by
          by_contra hgt
          have hcmp := compare_zero_eq_gt.mpr (not_le.mp hgt)
          rw [hcmp] at hord; simp at hord
        have hsum : start + half + (len - half) = start + len := by omega
        exact ih (start + half) (len - half) (by omega) (by rw [Nat.pow_succ] at hlen; omega)
          hmid_le (by simpa only [hsum] using hend)
      · have hordF : (compare (direction a[mapIdx ccw midIdx] a[mapIdx ccw (nextIdx midIdx)] p) 0 !=
            Ordering.gt) = false := Bool.eq_false_iff.mpr hord
        simp only [← hhalf_def, ← hmidIdx_def, hordF]
        have hmid_ge : 0 ≤ direction a[mapIdx ccw midIdx] a[mapIdx ccw (nextIdx midIdx)] p := by
          have hcmp : compare (direction a[mapIdx ccw midIdx] a[mapIdx ccw (nextIdx midIdx)] p) 0 =
              .gt := by
            cases hc : compare (direction a[mapIdx ccw midIdx] a[mapIdx ccw (nextIdx midIdx)] p) 0
            · rw [hc] at hordF; simp at hordF
            · rw [hc] at hordF; simp at hordF
            · rfl
          exact (compare_zero_eq_gt.mp hcmp).le
        exact ih start half (by omega) (by rw [Nat.pow_succ] at hlen; omega) hstart hmid_ge

private lemma isAnswer_of_mapIdx {n : Nat} {a : TangentPolygon ℝ n} {p : ℝ × ℝ}
    (ccw : Bool) (hv : IsCCW (fun i => a[mapIdx ccw i]))
    (hExt : a.IsExterior p) {iL iR : Fin n}
    (hL_prev : 0 ≤ direction a[mapIdx ccw (prevIdx iL)] a[mapIdx ccw iL] p)
    (hL_curr : direction a[mapIdx ccw iL] a[mapIdx ccw (nextIdx iL)] p ≤ 0)
    (hR_prev : direction a[mapIdx ccw (prevIdx iR)] a[mapIdx ccw iR] p ≤ 0)
    (hR_curr : 0 ≤ direction a[mapIdx ccw iR] a[mapIdx ccw (nextIdx iR)] p) :
    a.IsAnswer p (mapIdx ccw iL) (mapIdx ccw iR) := by
  have hsurj : Function.Surjective (mapIdx (n := n) ccw) := by
    intro k
    cases ccw
    · exact ⟨revIdx k, by simp [mapIdx, revIdx_revIdx]⟩
    · exact ⟨k, rfl⟩
  have hrange : (Set.range fun i : Fin n => a[mapIdx ccw i]) = Set.range fun i : Fin n => a[i] := by
    ext x
    constructor
    · rintro ⟨i, rfl⟩; exact ⟨mapIdx ccw i, rfl⟩
    · rintro ⟨k, rfl⟩; obtain ⟨i, rfl⟩ := hsurj k; exact ⟨i, rfl⟩
  have hp' : p ∉ _root_.convexHull ℝ (Set.range fun i : Fin n => a[mapIdx ccw i]) := by
    rwa [hrange]
  have hL : ∀ j : Fin n, direction p a[mapIdx ccw iL] a[mapIdx ccw j] ≤ 0 :=
    supportsLeft_of_edgeSign hv p iL hL_prev hL_curr
  have hR : ∀ j : Fin n, 0 ≤ direction p a[mapIdx ccw iR] a[mapIdx ccw j] :=
    supportsRight_of_edgeSign hv p iR hR_prev hR_curr
  refine ⟨⟨hExt.ne_vertex _, fun k => ?_⟩, ⟨hExt.ne_vertex _, fun k => ?_⟩,
    direction_tangents_ne_zero hv hp' hL hR⟩
  · obtain ⟨j, rfl⟩ := hsurj k; exact hL j
  · obtain ⟨j, rfl⟩ := hsurj k; exact hR j

/-- **Logarithmic tangent search.** For each vertex count $n \ge 3$, there is one orientation
query program that works for every cyclic array of $n$ extreme vertices of a convex polygon
and every external query point. The two returned indices specify distinct supporting lines
through the query. The program makes at most $C(1 + \lceil\log_2 n\rceil)$ queries on its
executed branch, with $C$ independent of $n$ and the coordinates. The polygon and exterior
hypotheses are promises on the input, not conditions the program must check. -/
theorem exists_logarithmic_tangent_tree :
    ∃ C : Nat, ∀ n : Nat, 3 ≤ n →
      ∃ search : FreeM (TangentQuery n) (Option (Fin n × Fin n)),
        ∀ (a : TangentPolygon ℝ n) (p : ℝ × ℝ),
          a.IsCyclicConvex → a.IsExterior p →
          (∃ i j, search.eval (tangentOracle a p) = some (i, j) ∧ a.IsAnswer p i j) ∧
          search.countQueries (tangentOracle a p) ≤ C * (1 + Nat.clog 2 n) := by
  refine ⟨4, fun n hn => ⟨tangentSearch hn, fun a p hConv hExt => ?_⟩⟩
  refine ⟨?_, countQueries_tangentSearch_le hn (tangentOracle a p)⟩
  have hn0 : 0 < n := by omega
  set i0 : Fin n := ⟨0, hn0⟩
  set i1 : Fin n := ⟨1, by omega⟩
  set i2 : Fin n := ⟨2, by omega⟩
  have hnext0 : nextIdx i0 = i1 := by
    ext; simp [nextIdx, i0, i1, Nat.mod_eq_of_lt (by omega : 1 < n)]
  set orientOrd := compare (direction a[i0] a[i1] a[i2]) 0
  set ccw : Bool := orientOrd == .lt
  -- Prove that v := fun i => a[mapIdx ccw i] is strictly CCW!
  have hv : IsCCW (fun i : Fin n => a[mapIdx ccw i]) := by
    rcases hConv.2.2 with hlt | hgt
    · have h012 : direction a[i0] a[i1] a[i2] < 0 := by
        have hstep := hlt i0 i2
          (by intro h; have := congrArg Fin.val h; dsimp [i0, i2] at this; omega)
          (by intro h; have := congrArg Fin.val h; dsimp only [i0, i2] at this
              rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega : 1 < n)] at this; omega)
        change direction a[i0] a[nextIdx i0] a[i2] < 0 at hstep
        simpa only [hnext0] using hstep
      have hccw : ccw = true := by
        simp [ccw, orientOrd, compare_zero_eq_lt.mpr h012]
      refine ⟨hn, fun i j hji hjn => ?_⟩
      simp only [hccw, mapIdx, ↓reduceIte]
      exact hlt i j hji hjn
    · have h012 : 0 < direction a[i0] a[i1] a[i2] := by
        have hstep := hgt i0 i2
          (by intro h; have := congrArg Fin.val h; dsimp [i0, i2] at this; omega)
          (by intro h; have := congrArg Fin.val h; dsimp only [i0, i2] at this
              rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega : 1 < n)] at this; omega)
        change 0 < direction a[i0] a[nextIdx i0] a[i2] at hstep
        simpa only [hnext0] using hstep
      have hccw : ccw = false := by
        simp [ccw, orientOrd, compare_zero_eq_gt.mpr h012]
      refine ⟨hn, fun i j hji hjn => ?_⟩
      simp only [hccw, mapIdx, Bool.false_eq_true, ↓reduceIte, revIdx_nextIdx]
      have h1 : direction a[revIdx i] a[prevIdx (revIdx i)] a[revIdx j] =
          -direction a[prevIdx (revIdx i)] a[revIdx i] a[revIdx j] :=
        direction_swap_first _ _ _
      rw [h1]
      have h2 := hgt (prevIdx (revIdx i)) (revIdx j)
        (fun h => hjn (revIdx_injective (by rw [revIdx_nextIdx, h])))
        (fun h => hji (revIdx_injective (by
          have : nextIdx (prevIdx (revIdx i)) = revIdx i := nextIdx_prevIdx _
          exact h.trans this)))
      have hnp : nextIdx (prevIdx (revIdx i)) = revIdx i := nextIdx_prevIdx _
      change 0 < direction a[prevIdx (revIdx i)] a[nextIdx (prevIdx (revIdx i))] a[revIdx j] at h2
      simp only [hnp] at h2
      linarith
  have hsurj : Function.Surjective (mapIdx (n := n) ccw) := by
    intro k
    cases ccw
    · exact ⟨revIdx k, by simp [mapIdx, revIdx_revIdx]⟩
    · exact ⟨k, rfl⟩
  have hrange : (Set.range fun i : Fin n => a[mapIdx ccw i]) = Set.range fun i : Fin n => a[i] := by
    ext x
    constructor
    · rintro ⟨i, rfl⟩; exact ⟨mapIdx ccw i, rfl⟩
    · rintro ⟨k, rfl⟩; obtain ⟨i, rfl⟩ := hsurj k; exact ⟨i, rfl⟩
  have hp' : p ∉ _root_.convexHull ℝ (Set.range fun i : Fin n => a[mapIdx ccw i]) := by
    rwa [hrange]
  have hpow : n ≤ 2 ^ Nat.clog 2 n := Nat.le_pow_clog (by norm_num : 1 < 2) n
  have hmod0 : finMod hn0 0 = i0 := by ext; simp [finMod, i0]
  have hmodn : finMod hn0 n = i0 := by ext; simp [finMod, i0]
  have hmod1 : finMod hn0 1 = i1 := by
    ext; simp [finMod, i1, Nat.mod_eq_of_lt (by omega : 1 < n)]
  unfold tangentSearch
  simp only [FreeM.eval_bind, FreeM.eval_lift, tangentOracle, askEdge]
  change ∃ i j, FreeM.eval (tangentOracle a p)
      (match compare (direction a[mapIdx ccw i0] a[mapIdx ccw (nextIdx i0)] p) 0 with
      | .eq =>
        askEdge ccw i1 >>= fun ord1 =>
          match ord1 != .gt with
          | true =>
            binSearchTransition hn0 ccw false 1 (n - 1) (Nat.clog 2 n) >>= fun iR =>
              pure (some (mapIdx ccw i1, mapIdx ccw iR))
          | false =>
            binSearchTransition hn0 ccw true 1 (n - 1) (Nat.clog 2 n) >>= fun iL =>
              pure (some (mapIdx ccw iL, mapIdx ccw i1))
      | .gt =>
        findOpp hn0 ccw true 0 n (Nat.clog 2 n) >>= fun b =>
          binSearchTransition hn0 ccw true 0 b.val (Nat.clog 2 n) >>= fun iL =>
            binSearchTransition hn0 ccw false b.val (n - b.val) (Nat.clog 2 n) >>= fun iR =>
              pure (some (mapIdx ccw iL, mapIdx ccw iR))
      | .lt =>
        findOpp hn0 ccw false 0 n (Nat.clog 2 n) >>= fun a' =>
          binSearchTransition hn0 ccw false 0 a'.val (Nat.clog 2 n) >>= fun iR =>
            binSearchTransition hn0 ccw true a'.val (n - a'.val) (Nat.clog 2 n) >>= fun iL =>
              pure (some (mapIdx ccw iL, mapIdx ccw iR))) = some (i, j) ∧ a.IsAnswer p i j
  cases hord0 : compare (direction a[mapIdx ccw i0] a[mapIdx ccw (nextIdx i0)] p) 0
  · -- .lt: edgeSign 0 < 0
    have h0_lt : direction a[mapIdx ccw i0] a[mapIdx ccw (nextIdx i0)] p < 0 :=
      compare_zero_eq_lt.mp hord0
    obtain ⟨a0, ha0⟩ := exists_edgeSign_pos hv hp'
    have ha0_pos : 0 < a0.val := by
      by_contra h
      have : a0 = i0 := by ext; dsimp [i0]; omega
      subst this; linarith
    have ha_ex : ∃ b : Nat, 0 < b ∧ b < n ∧
        0 ≤ direction a[mapIdx ccw (finMod hn0 b)]
              a[mapIdx ccw (nextIdx (finMod hn0 b))] p :=
      ⟨a0.val, ha0_pos, a0.isLt, by
        have : finMod hn0 a0.val = a0 := by ext; simp [finMod, Nat.mod_eq_of_lt a0.isLt]
        simpa only [this] using ha0.le⟩
    have hfind := eval_findOpp_neg hn0 a p ccw hv hp' h0_lt (Nat.clog 2 n) 0 n le_rfl
      (by omega) ha_ex
    set a' := FreeM.eval (tangentOracle a p) (findOpp hn0 ccw false 0 n (Nat.clog 2 n))
    have ha'_mod : finMod hn0 a'.val = a' := by ext; simp [finMod, Nat.mod_eq_of_lt a'.isLt]
    have hR := eval_binSearchTransition_right hn0 a p ccw (Nat.clog 2 n) 0 a'.val
      (by omega) (by omega) (by simpa only [hmod0] using h0_lt.le)
      (by simpa only [Nat.zero_add, ha'_mod] using hfind.2)
    have hL := eval_binSearchTransition_left hn0 a p ccw (Nat.clog 2 n) a'.val (n - a'.val)
      (by omega) (by omega) (by simpa only [ha'_mod] using hfind.2)
      (by simpa only [Nat.add_sub_cancel' a'.isLt.le, hmodn] using h0_lt.le)
    simp only [FreeM.eval_bind, FreeM.eval_pure]
    exact ⟨_, _, rfl, isAnswer_of_mapIdx ccw hv hExt hL.1 hL.2 hR.1 hR.2⟩
  · -- .eq: edgeSign 0 = 0
    have h0_eq : direction a[mapIdx ccw i0] a[mapIdx ccw (nextIdx i0)] p = 0 :=
      compare_zero_eq_eq.mp hord0
    simp only [FreeM.eval_bind, askEdge, FreeM.eval_lift, tangentOracle]
    have hprev1 : prevIdx i1 = i0 := by rw [← hnext0, prevIdx_nextIdx]
    have hprev_eq0 : direction a[mapIdx ccw (prevIdx i1)] a[mapIdx ccw i1] p = 0 := by
      simpa only [← hnext0, prevIdx_nextIdx] using h0_eq
    cases hord1 : (compare (direction a[mapIdx ccw i1] a[mapIdx ccw (nextIdx i1)] p) 0 !=
        Ordering.gt)
    · have h1_ge : 0 ≤ direction a[mapIdx ccw i1] a[mapIdx ccw (nextIdx i1)] p := by
        have hcmp : compare (direction a[mapIdx ccw i1] a[mapIdx ccw (nextIdx i1)] p) 0 = .gt := by
          cases hc : compare (direction a[mapIdx ccw i1] a[mapIdx ccw (nextIdx i1)] p) 0
          · rw [hc] at hord1; simp at hord1
          · rw [hc] at hord1; simp at hord1
          · rfl
        exact (compare_zero_eq_gt.mp hcmp).le
      have hL := eval_binSearchTransition_left hn0 a p ccw (Nat.clog 2 n) 1 (n - 1)
        (by omega) (by omega) (by simpa only [hmod1] using h1_ge)
        (by simpa only [show 1 + (n - 1) = n by omega, hmodn, h0_eq] using le_rfl)
      simp only [FreeM.eval_bind, FreeM.eval_pure]
      exact ⟨_, _, rfl, isAnswer_of_mapIdx ccw hv hExt hL.1 hL.2 hprev_eq0.le h1_ge⟩
    · have h1_le : direction a[mapIdx ccw i1] a[mapIdx ccw (nextIdx i1)] p ≤ 0 := by
        by_contra hgt
        have hcmp := compare_zero_eq_gt.mpr (not_le.mp hgt)
        rw [hcmp] at hord1
        simp at hord1
      have hR := eval_binSearchTransition_right hn0 a p ccw (Nat.clog 2 n) 1 (n - 1)
        (by omega) (by omega) (by simpa only [hmod1] using h1_le)
        (by simpa only [show 1 + (n - 1) = n by omega, hmodn, h0_eq] using le_rfl)
      simp only [FreeM.eval_bind, FreeM.eval_pure]
      exact ⟨_, _, rfl, isAnswer_of_mapIdx ccw hv hExt hprev_eq0.ge h1_le hR.1 hR.2⟩
  · -- .gt: edgeSign 0 > 0
    have h0_gt : 0 < direction a[mapIdx ccw i0] a[mapIdx ccw (nextIdx i0)] p :=
      compare_zero_eq_gt.mp hord0
    obtain ⟨b0, hb0⟩ := exists_edgeSign_neg hv p
    have hb0_pos : 0 < b0.val := by
      by_contra h
      have : b0 = i0 := by ext; dsimp [i0]; omega
      subst this; linarith
    have hb_ex : ∃ b : Nat, 0 < b ∧ b < n ∧
        direction a[mapIdx ccw (finMod hn0 b)]
          a[mapIdx ccw (nextIdx (finMod hn0 b))] p ≤ 0 :=
      ⟨b0.val, hb0_pos, b0.isLt, by
        have : finMod hn0 b0.val = b0 := by ext; simp [finMod, Nat.mod_eq_of_lt b0.isLt]
        simpa only [this] using hb0.le⟩
    have hfind := eval_findOpp_pos hn0 a p ccw hv hp' h0_gt (Nat.clog 2 n) 0 n le_rfl
      (by omega) hb_ex
    set b' := FreeM.eval (tangentOracle a p) (findOpp hn0 ccw true 0 n (Nat.clog 2 n))
    have hb'_mod : finMod hn0 b'.val = b' := by ext; simp [finMod, Nat.mod_eq_of_lt b'.isLt]
    have hL := eval_binSearchTransition_left hn0 a p ccw (Nat.clog 2 n) 0 b'.val
      (by omega) (by omega) (by simpa only [hmod0] using h0_gt.le)
      (by simpa only [Nat.zero_add, hb'_mod] using hfind.2)
    have hR := eval_binSearchTransition_right hn0 a p ccw (Nat.clog 2 n) b'.val (n - b'.val)
      (by omega) (by omega) (by simpa only [hb'_mod] using hfind.2)
      (by simpa only [Nat.add_sub_cancel' b'.isLt.le, hmodn] using h0_gt.le)
    simp only [FreeM.eval_bind, FreeM.eval_pure]
    exact ⟨_, _, rfl, isAnswer_of_mapIdx ccw hv hExt hL.1 hL.2 hR.1 hR.2⟩

end Cslib.Algorithms.Lean.Geometry
