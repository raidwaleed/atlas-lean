/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.MinimumCutLinearArrangementPlanarMaxDegreeThree.Spider
public import MathlibExt.Combinatorics.SimpleGraph.Planarity
import CSLibExt.Complexity.NPComplete.FeedbackVertexSetBipartitePlanarMaxDegreeFour.Drawing
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
# Chapter 5. A straight-line drawing of the thickened spider

Each wall is drawn as nested homothetic polygons, ring `r` being the outer ring scaled by
`(r + 1) / W` about the point `(M / 2, 0)` of its frame. In the numbering `i = 2 c + b` of the
vertices of a ring, the outer ring has the vertices `0, ..., M` on the top side of its bounding
rectangle and the others, in mirror order, on its bottom side (`X`, `Y`); the center's wall has a
single bottom vertex, a chain wall has `M - 1` of them. So consecutive indices span a cone from
that point, and every wall edge is a *rung*: it joins the ray of an index `i` to the ray of
`i + 1`. Different cones meet only
along a common ray (`cone_le`), and two rungs of one cone without common vertex are nested, so
rungs that meet share a vertex (`rung`).

The center's wall is at the bottom, with all its ports on its top side. The wall of the `t`-th
vertex of chain `j` is at height `4 (t + 1)` in the `j`-th vertical strip. A port of a top side
sits exactly below the matching port of the bottom side of the next wall of the chain, so every
lane is a vertical segment, and it meets the walls only at its two ends. Hence strokes without
common vertex are disjoint (`spider_clear`), and the public criterion
`FeedbackVertexSetBipartitePlanarMaxDegreeFour.Clear.planar` gives `planar`, proved here for every
graph on `n ≥ 1` vertices whose edges join distinct vertices below `n`. This is a drawing of this
one family; no general planarity criterion is added.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.MinimumCutLinearArrangementPlanarMaxDegreeThree
namespace Internal

open MinimumCutLinearArrangementTwoSubdivisionPlanar
  (Nc Rc ac bc base kk supp cl eW wt dv eu ev)

/-! ### Points around a wall -/

-- The outer rectangle of a wall of width `M`: the vertices `0, ..., M` run along the top side at
-- the abscissas `0, ..., M`, the others back along the bottom side.
private noncomputable def X (M i : ℕ) : ℝ := if i ≤ M then i else 2 * M - i
private noncomputable def Y (M i : ℕ) : ℝ := if i ≤ M then 1 else -1

-- A vanishing sum of nonnegative terms.
private theorem vanish {α β γ A B C : ℝ} (ha : 0 ≤ α) (hb : 0 ≤ β) (hc : 0 ≤ γ) (hs : 0 < α + β)
    (hA : 0 < A) (hB : 0 ≤ B) (hC : 0 < C) (h : α * A + β * B + γ * C = 0) :
    α = 0 ∧ γ = 0 ∧ B = 0 := by
  have h1 := mul_nonneg ha hA.le
  have h2 := mul_nonneg hb hB
  have h3 := mul_nonneg hc hC.le
  have e1 : α = 0 := (mul_eq_zero.mp (by linarith : α * A = 0)).resolve_right hA.ne'
  have e3 : γ = 0 := (mul_eq_zero.mp (by linarith : γ * C = 0)).resolve_right hC.ne'
  refine ⟨e1, e3, (mul_eq_zero.mp (by linarith : β * B = 0)).resolve_left ?_⟩
  rw [e1] at hs; linarith

-- Two cones around the center of a wall meet only along a common ray, and the coordinates of a
-- point in a cone are unique.
private theorem cone_le {M n i j : ℕ} (hM : 2 ≤ M) (h1 : M + 2 ≤ n) (h2 : n ≤ 2 * M) (hij : i ≤ j)
    (hj : j < n) {α β α' β' : ℝ} (ha : 0 ≤ α) (hb : 0 ≤ β) (ha' : 0 ≤ α') (hb' : 0 ≤ β')
    (hs : 0 < α + β) (hs' : 0 < α' + β')
    (hx : α * (X M i - M / 2) + β * (X M ((i + 1) % n) - M / 2) =
      α' * (X M j - M / 2) + β' * (X M ((j + 1) % n) - M / 2))
    (hy : α * Y M i + β * Y M ((i + 1) % n) = α' * Y M j + β' * Y M ((j + 1) % n)) :
    (i = j ∧ α = α' ∧ β = β') ∨ (j = (i + 1) % n ∧ α = 0 ∧ β' = 0 ∧ β = α') ∨
      (i = (j + 1) % n ∧ α' = 0 ∧ β = 0 ∧ β' = α) := by
  have hMr : (2 : ℝ) ≤ M := by exact_mod_cast hM
  have kind : ∀ k < n, (k < M ∧ (k + 1) % n = k + 1 ∧ X M k = k ∧ Y M k = 1 ∧
        X M (k + 1) = k + 1 ∧ Y M (k + 1) = 1) ∨
      (k = M ∧ (k + 1) % n = k + 1 ∧ X M k = k ∧ Y M k = 1 ∧
        X M (k + 1) = M - 1 ∧ Y M (k + 1) = -1) ∨
      ((M < k ∧ k + 1 < n) ∧ (k + 1) % n = k + 1 ∧ X M k = 2 * M - k ∧ Y M k = -1 ∧
        X M (k + 1) = 2 * M - (k + 1) ∧ Y M (k + 1) = -1) ∨
      ((M < k ∧ k + 1 = n) ∧ (k + 1) % n = 0 ∧ X M k = 2 * M - k ∧ Y M k = -1 ∧
        X M 0 = 0 ∧ Y M 0 = 1) := by
    intro k hk
    rcases (show k < M ∨ k = M ∨ (M < k ∧ k + 1 < n) ∨ (M < k ∧ k + 1 = n) by omega) with
      h | h | h | h
    · refine Or.inl ⟨h, Nat.mod_eq_of_lt (by omega), ?_⟩
      simp [X, Y, show k ≤ M by omega, show k + 1 ≤ M by omega]
    · refine Or.inr (Or.inl ⟨h, Nat.mod_eq_of_lt (by omega), ?_⟩)
      subst h
      simp [X, Y]; ring
    · refine Or.inr (Or.inr (Or.inl ⟨h, Nat.mod_eq_of_lt (by omega), ?_⟩))
      simp [X, Y, show ¬ k ≤ M by omega, show ¬ k + 1 ≤ M by omega]
    · refine Or.inr (Or.inr (Or.inr ⟨h, by rw [h.2, Nat.mod_self], ?_⟩))
      simp [X, Y, show ¬ k ≤ M by omega]
  rcases kind i (by omega) with ⟨hi, ei, xi, yi, xi', yi'⟩ | ⟨hi, ei, xi, yi, xi', yi'⟩ |
      ⟨hi, ei, xi, yi, xi', yi'⟩ | ⟨hi, ei, xi, yi, xi', yi'⟩ <;>
    rcases kind j hj with ⟨hj', ej, xj, yj, xj', yj'⟩ | ⟨hj', ej, xj, yj, xj', yj'⟩ |
      ⟨hj', ej, xj, yj, xj', yj'⟩ | ⟨hj', ej, xj, yj, xj', yj'⟩ <;>
    first
    | omega
    | simp only [ei, ej, xi, xj, xi', xj'] at hx
      simp only [ei, ej, yi, yj, yi', yj'] at hy
      rw [ei, ej]
  · -- top, top
    rcases Nat.eq_or_lt_of_le hij with rfl | hlt
    · have e : β = β' := by linear_combination hx - (i - (M : ℝ) / 2) * hy
      exact Or.inl ⟨rfl, by linarith, e⟩
    · have hr : (i : ℝ) + 1 ≤ j := by exact_mod_cast hlt
      obtain ⟨e1, e2, e3⟩ := vanish ha hb hb' hs (A := j - i) (B := j - i - 1) (C := 1)
        (by linarith) (by linarith) one_pos (by linear_combination (j - (M : ℝ) / 2) * hy - hx)
      exact Or.inr (Or.inl ⟨by exact_mod_cast (by linarith : (j : ℝ) = i + 1), e1, e2, by linarith⟩)
  · -- top, right
    subst hj'
    have hr : (i : ℝ) + 1 ≤ j := by exact_mod_cast hi
    obtain ⟨e1, e2, e3⟩ := vanish ha hb hb' hs (A := j - i) (B := j - i - 1) (C := j - 1)
      (by linarith) (by linarith) (by linarith) (by linear_combination ((j : ℝ) / 2) * hy - hx)
    exact Or.inr (Or.inl ⟨by exact_mod_cast (by linarith : (j : ℝ) = i + 1), e1, e2, by linarith⟩)
  · linarith
  · -- top, left
    have hr : (M : ℝ) + 1 ≤ j := by exact_mod_cast hj'.1
    obtain ⟨e1, e2, e3⟩ := vanish hb ha ha' (by linarith) (A := i + 1) (B := i) (C := j - M)
      (by positivity) (by positivity) (by linarith) (by linear_combination hx + ((M : ℝ) / 2) * hy)
    exact Or.inr (Or.inr ⟨by exact_mod_cast e3, e2, e1, by linarith⟩)
  · -- right, right
    subst hi hj'
    have e : β * ((j : ℝ) - 1) = β' * (j - 1) := by linear_combination hx - ((j : ℝ) / 2) * hy
    have e' := mul_right_cancel₀ (by linarith : (j : ℝ) - 1 ≠ 0) e
    exact Or.inl ⟨rfl, by linarith, e'⟩
  · -- right, bottom
    subst hi
    have hr : (i : ℝ) + 1 ≤ j := by exact_mod_cast hj'.1
    obtain ⟨e1, e2, e3⟩ := vanish hb' ha' ha (by linarith) (A := j - i) (B := j - i - 1)
      (C := i - 1) (by linarith) (by linarith) (by linarith)
      (by linear_combination hx + ((i : ℝ) / 2 - 1) * hy)
    exact Or.inr (Or.inl ⟨by exact_mod_cast (by linarith : (j : ℝ) = i + 1), e2, e1, by linarith⟩)
  · -- right, left
    subst hi
    have hr : (i : ℝ) + 1 ≤ j := by exact_mod_cast hj'.1
    have hr2 : (j : ℝ) + 1 ≤ 2 * i := by exact_mod_cast (by omega : j + 1 ≤ 2 * i)
    obtain ⟨e1, e2, e3⟩ := vanish ha hb hb' hs (A := 2 * i - j) (B := j - i - 1) (C := j - i)
      (by linarith) (by linarith) (by linarith)
      (by linear_combination hx + (3 * (i : ℝ) / 2 - j) * hy)
    exact Or.inr (Or.inl ⟨by exact_mod_cast (by linarith : (j : ℝ) = i + 1), e1, e2, by linarith⟩)
  · -- bottom, bottom
    rcases Nat.eq_or_lt_of_le hij with rfl | hlt
    · have e : β = β' := by linear_combination -hx - (3 * (M : ℝ) / 2 - i) * hy
      exact Or.inl ⟨rfl, by linarith, e⟩
    · have hr : (i : ℝ) + 1 ≤ j := by exact_mod_cast hlt
      obtain ⟨e1, e2, e3⟩ := vanish ha hb hb' hs (A := j - i) (B := j - i - 1) (C := 1)
        (by linarith) (by linarith) one_pos
        (by linear_combination hx + (3 * (M : ℝ) / 2 - j) * hy)
      exact Or.inr (Or.inl ⟨by exact_mod_cast (by linarith : (j : ℝ) = i + 1), e1, e2, by linarith⟩)
  · -- bottom, left
    have hr : (i : ℝ) + 1 ≤ j := by exact_mod_cast (by omega : i + 1 ≤ j)
    have hr2 : (M : ℝ) + 1 ≤ j := by exact_mod_cast hj'.1
    obtain ⟨e1, e2, e3⟩ := vanish ha hb hb' hs (A := j - i) (B := j - i - 1) (C := j - M)
      (by linarith) (by linarith) (by linarith)
      (by linear_combination hx + (3 * (M : ℝ) / 2 - j) * hy)
    exact Or.inr (Or.inl ⟨by exact_mod_cast (by linarith : (j : ℝ) = i + 1), e1, e2, by linarith⟩)
  · -- left, left
    obtain rfl : i = j := by omega
    have hr : (M : ℝ) + 1 ≤ i := by exact_mod_cast hj'.1
    have e : β * ((M : ℝ) - i) = β' * (M - i) := by
      linear_combination hx + (3 * (M : ℝ) / 2 - i) * hy
    have e' := mul_right_cancel₀ (by linarith : (M : ℝ) - i ≠ 0) e
    exact Or.inl ⟨rfl, by linarith, e'⟩

-- Two rungs of one wall that meet share a vertex.
private theorem rung {M n i j ra rb ra' rb' : ℕ} (hM : 2 ≤ M) (h1 : M + 2 ≤ n) (h2 : n ≤ 2 * M)
    (hi : i < n) (hj : j < n) {ρ : ℕ → ℝ} (hρ : StrictMono ρ) (hp : ∀ r, 0 < ρ r)
    (hr : rb ≤ ra ∧ ra ≤ rb + 1) (hr' : rb' ≤ ra' ∧ ra' ≤ rb' + 1)
    {t t' : ℝ} (ht : 0 ≤ t ∧ t ≤ 1) (ht' : 0 ≤ t' ∧ t' ≤ 1)
    (hx : (1 - t) * ρ ra * (X M i - M / 2) + t * ρ rb * (X M ((i + 1) % n) - M / 2) =
      (1 - t') * ρ ra' * (X M j - M / 2) + t' * ρ rb' * (X M ((j + 1) % n) - M / 2))
    (hy : (1 - t) * ρ ra * Y M i + t * ρ rb * Y M ((i + 1) % n) =
      (1 - t') * ρ ra' * Y M j + t' * ρ rb' * Y M ((j + 1) % n)) :
    (i = j ∧ ra = ra') ∨ (i = j ∧ rb = rb' ∧ t ≠ 0 ∧ t' ≠ 0) ∨
      (j = (i + 1) % n ∧ rb = ra' ∧ t ≠ 0) ∨ (i = (j + 1) % n ∧ ra = rb' ∧ t' ≠ 0) := by
  have pos : ∀ {s : ℝ} (a b : ℕ), 0 ≤ s ∧ s ≤ 1 →
      0 ≤ (1 - s) * ρ a ∧ 0 ≤ s * ρ b ∧ 0 < (1 - s) * ρ a + s * ρ b := by
    intro s a b hs
    have u := mul_nonneg (sub_nonneg.mpr hs.2) (hp a).le
    have v := mul_nonneg hs.1 (hp b).le
    refine ⟨u, v, ?_⟩
    rcases hs.1.eq_or_lt with h | h
    · rw [← h]; simpa using hp a
    · have := mul_pos h (hp b); linarith
  obtain ⟨p1, p2, p3⟩ := pos ra rb ht
  obtain ⟨q1, q2, q3⟩ := pos ra' rb' ht'
  have key : (i = j ∧ (1 - t) * ρ ra = (1 - t') * ρ ra' ∧ t * ρ rb = t' * ρ rb') ∨
      (j = (i + 1) % n ∧ (1 - t) * ρ ra = 0 ∧ t' * ρ rb' = 0 ∧ t * ρ rb = (1 - t') * ρ ra') ∨
      (i = (j + 1) % n ∧ (1 - t') * ρ ra' = 0 ∧ t * ρ rb = 0 ∧ t' * ρ rb' = (1 - t) * ρ ra) := by
    rcases le_total i j with h | h
    · exact cone_le hM h1 h2 h hj p1 p2 q1 q2 p3 q3 hx hy
    · rcases cone_le hM h1 h2 h hi q1 q2 p1 p2 q3 p3 hx.symm hy.symm with
        ⟨a, b, c⟩ | ⟨a, b, c, d⟩ | ⟨a, b, c, d⟩
      · exact Or.inl ⟨a.symm, b.symm, c.symm⟩
      · exact Or.inr (Or.inr ⟨a, b, c, d⟩)
      · exact Or.inr (Or.inl ⟨a, b, c, d⟩)
  have zero : ∀ {s : ℝ} {a : ℕ}, s * ρ a = 0 → s = 0 := fun h =>
    (mul_eq_zero.mp h).resolve_right (hp _).ne'
  -- in one cone the strictly inner rung is strictly inside
  have inner : ∀ {s s' : ℝ} {a b a' b' : ℕ}, 0 ≤ s ∧ s ≤ 1 → 0 ≤ s' ∧ s' ≤ 1 → a < a' → b < b' →
      (1 - s) * ρ a = (1 - s') * ρ a' → s * ρ b = s' * ρ b' → False := by
    intro s s' a b a' b' hs hs' ha hb e1 e2
    have u : 1 - s' ≤ 1 - s := by
      by_contra h
      have := mul_lt_mul'' (not_le.mp h) (hρ ha) (by linarith) (hp a).le
      linarith
    have v : s' ≤ s := by
      by_contra h
      have := mul_lt_mul'' (not_le.mp h) (hρ hb) hs.1 (hp b).le
      linarith
    obtain rfl : s = s' := by linarith
    have w0 : (1 - s) * (ρ a' - ρ a) = 0 := by linear_combination -e1
    have w1 := (mul_eq_zero.mp w0).resolve_right (sub_pos.mpr (hρ ha)).ne'
    have w2 := mul_left_cancel₀ (by linarith : s ≠ 0) e2
    exact (hρ hb).ne w2
  rcases key with ⟨e, e1, e2⟩ | ⟨e, e1, e2, e3⟩ | ⟨e, e1, e2, e3⟩
  · by_cases ha : ra = ra'
    · exact Or.inl ⟨e, ha⟩
    by_cases hb : rb = rb'
    · refine Or.inr (Or.inl ⟨e, hb, ?_⟩)
      subst hb
      have : t = t' := mul_right_cancel₀ (hp rb).ne' e2
      subst this
      have : t ≠ 0 := by
        rintro rfl
        exact ha (hρ.injective (by simpa using e1))
      exact ⟨this, this⟩
    exfalso
    rcases Nat.lt_or_gt_of_ne ha with h | h
    · exact inner ht ht' h (by omega) e1 e2
    · exact inner ht' ht h (by omega) e1.symm e2.symm
  · have t1 : t = 1 := by linarith [zero e1]
    have t0 := zero e2
    subst t1 t0
    exact Or.inr (Or.inr (Or.inl ⟨e, hρ.injective (by simpa using e3), one_ne_zero⟩))
  · have t1 : t' = 1 := by linarith [zero e1]
    have t0 := zero e2
    subst t1 t0
    exact Or.inr (Or.inr (Or.inr ⟨e, (hρ.injective (by simpa using e3)).symm, one_ne_zero⟩))

-- A rung stays in the outer rectangle.
private theorem box {M n i ra rb : ℕ} {ρ : ℕ → ℝ} (hM : 1 ≤ M) (h2 : n ≤ 2 * M) (hi : i < n)
    (hp : ∀ r, 0 ≤ ρ r) (ha : ρ ra ≤ 1) (hb : ρ rb ≤ 1) {t : ℝ} (ht : 0 ≤ t ∧ t ≤ 1) :
    |(1 - t) * ρ ra * (X M i - M / 2) + t * ρ rb * (X M ((i + 1) % n) - M / 2)| ≤ M / 2 ∧
    |(1 - t) * ρ ra * Y M i + t * ρ rb * Y M ((i + 1) % n)| ≤ 1 := by
  have hX : ∀ k < n, |X M k - M / 2| ≤ M / 2 := by
    intro k hk
    have : (k : ℝ) ≤ 2 * M := by exact_mod_cast (by omega : k ≤ 2 * M)
    unfold X
    split
    · rename_i h
      have h : (k : ℝ) ≤ M := by exact_mod_cast h
      have := Nat.cast_nonneg (α := ℝ) k
      rw [abs_le]; constructor <;> linarith
    · rename_i h
      have h : (M : ℝ) ≤ k := by exact_mod_cast (not_le.mp h).le
      rw [abs_le]; constructor <;> linarith
  have hY : ∀ k, |Y M k| ≤ 1 := by intro k; unfold Y; split <;> simp
  have bd : ∀ {p q B : ℝ}, 0 ≤ B → |p| ≤ B → |q| ≤ B → |(1 - t) * ρ ra * p + t * ρ rb * q| ≤ B := by
    intro p q B hB h1 h2
    have u0 := mul_nonneg (sub_nonneg.mpr ht.2) (hp ra)
    have v0 := mul_nonneg ht.1 (hp rb)
    have u1 := mul_le_of_le_one_right (sub_nonneg.mpr ht.2) ha
    have v1 := mul_le_of_le_one_right ht.1 hb
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul _ p, abs_mul _ q, abs_of_nonneg u0, abs_of_nonneg v0]
    have := mul_le_mul_of_nonneg_left h1 u0
    have := mul_le_mul_of_nonneg_left h2 v0
    nlinarith
  exact ⟨bd (by positivity) (hX _ hi) (hX _ (Nat.mod_lt _ (by omega))),
    bd zero_le_one (hY _) (hY _)⟩

/-! ### The drawing of the thickened spider -/

section Spider

open Finset SimpleGraph

variable (N R : ℕ) (a : ℕ → ℕ → ℕ) (b : ℕ → ℕ) (W S Q : ℕ)

-- The left end, the height and the width of the outer rectangle of wall `u`.
private def ox (u : ℕ) : ℕ := if u = 0 then 0 else 2 * ((u - 1) / cl R * ((Q + 2) * S))

private def oy (u : ℕ) : ℕ := if u = 0 then 0 else 4 * ((u - 1) % cl R + 1)

private def oM (u : ℕ) : ℕ := if u = 0 then 2 * centerTop N S Q + 2 else 2 * chainTop S Q + 2

-- The size of ring `r`.
private noncomputable def rho (r : ℕ) : ℝ := ((r : ℝ) + 1) / W

-- The point of the vertex of index `i = 2 c + b` on ring `r` of wall `u`.
private noncomputable def place (u i r : ℕ) : ℂ :=
  ⟨ox R S Q u + (oM N S Q u : ℝ) / 2 + rho W r * (X (oM N S Q u) i - oM N S Q u / 2),
    oy R u + rho W r * Y (oM N S Q u) i⟩

open Classical in
private noncomputable def q (v : ℕ) : ℂ :=
  if h : ∃ l : ℕ × ℕ × ℕ × ℕ, l.2.1 < (spiderThick N R a b W S Q).L l.1 ∧ l.2.2.1 < W ∧
      l.2.2.2 < 2 ∧ (spiderThick N R a b W S Q).vx l.1 l.2.1 l.2.2.1 l.2.2.2 = v then
    place N R W S Q h.choose.1 (2 * h.choose.2.1 + h.choose.2.2.2) h.choose.2.2.1
  else 0

-- The sizes of the data.
private structure Sizes : Prop where
  N_pos : 1 ≤ N
  cl_pos : 1 ≤ cl R
  W_pos : 1 ≤ W
  S_two : 2 ≤ S
  slots : ∀ j s, s < cl R → 3 * wt a b j s ≤ Q

variable {N R a b W S Q}

private theorem q_vx {u c r β : ℕ} (hc : c < (spiderThick N R a b W S Q).L u) (hr : r < W)
    (hβ : β < 2) : q N R a b W S Q ((spiderThick N R a b W S Q).vx u c r β) =
      place N R W S Q u (2 * c + β) r := by
  have h : ∃ l : ℕ × ℕ × ℕ × ℕ, l.2.1 < (spiderThick N R a b W S Q).L l.1 ∧ l.2.2.1 < W ∧
      l.2.2.2 < 2 ∧ (spiderThick N R a b W S Q).vx l.1 l.2.1 l.2.2.1 l.2.2.2 =
        (spiderThick N R a b W S Q).vx u c r β := ⟨(u, c, r, β), hc, hr, hβ, rfl⟩
  obtain ⟨h1, h2, h3, h4⟩ := h.choose_spec
  obtain ⟨e1, e2, e3, e4⟩ := (spiderThick N R a b W S Q).vx_inj h1 h2 h3 hc hr hβ h4
  unfold q
  rw [dite_eq_left h, e1, e2, e3, e4]

private theorem vx_surj (T : Thick) {v : ℕ} (hv : v < T.size) :
    ∃ u < T.m, ∃ c < T.L u, ∃ r < T.W, ∃ β < 2, T.vx u c r β = v := by
  have main : ∀ m, v < T.off m → ∃ u < m, ∃ c < T.L u, ∃ r < T.W, ∃ β < 2, T.vx u c r β = v := by
    intro m
    induction m with
    | zero => intro h; simp [Thick.off] at h
    | succ m ih =>
      intro h
      by_cases hm : v < T.off m
      · obtain ⟨u, hu, h⟩ := ih hm
        exact ⟨u, by omega, h⟩
      rw [T.off_succ] at h
      have hW : 0 < T.W := by
        rcases Nat.eq_zero_or_pos T.W with h0 | h0
        · simp [h0] at h; omega
        · exact h0
      set d := (v - T.off m) / 2 with hd
      have hlt : d < T.L m * T.W := by
        have e : 2 * T.W * T.L m = 2 * (T.L m * T.W) := by ring
        omega
      refine ⟨m, by omega, d / T.W, Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm] at hlt), d % T.W,
        Nat.mod_lt _ hW, (v - T.off m) % 2, Nat.mod_lt _ two_pos, ?_⟩
      unfold Thick.vx
      rw [Nat.div_add_mod]
      omega
  exact main _ hv

private theorem rho_mono (hW : 1 ≤ W) : StrictMono (rho W) := by
  intro r r' h
  have : (0 : ℝ) < W := by exact_mod_cast hW
  have h : (r : ℝ) < r' := by exact_mod_cast h
  unfold rho
  gcongr

private theorem rho_pos (hW : 1 ≤ W) (r : ℕ) : 0 < rho W r := by
  have : (0 : ℝ) < W := by exact_mod_cast hW
  unfold rho
  positivity

private theorem rho_le {r : ℕ} (hr : r < W) : rho W r ≤ 1 := by
  have : (0 : ℝ) < W := by exact_mod_cast (by omega : 0 < W)
  unfold rho
  rw [div_le_one this]
  exact_mod_cast hr

private theorem rho_last (hW : 1 ≤ W) : rho W (W - 1) = 1 := by
  have : (0 : ℝ) < W := by exact_mod_cast hW
  unfold rho
  rw [Nat.cast_sub hW]
  field_simp
  simp

-- The number of columns against the width of the rectangle.
private theorem shape (u : ℕ) : 2 ≤ oM N S Q u ∧
    oM N S Q u + 2 ≤ 2 * (spiderThick N R a b W S Q).L u ∧
    2 * (spiderThick N R a b W S Q).L u ≤ 2 * oM N S Q u := by
  unfold oM spiderThick
  by_cases h : u = 0 <;> simp only [h, ite_true, ite_false] <;> omega

-- The point `z` lies on a rung of wall `u`: from the vertex of index `i` on ring `ra` to the vertex
-- of index `i + 1` on ring `rb`, at the parameter `t`. The vertices used satisfy `P`.
private def OnWall (N R : ℕ) (a : ℕ → ℕ → ℕ) (b : ℕ → ℕ) (W S Q : ℕ) (z : ℂ) (P : ℕ → Prop)
    (u i ra rb : ℕ) (t : ℝ) : Prop :=
  i < 2 * (spiderThick N R a b W S Q).L u ∧ (rb ≤ ra ∧ ra ≤ rb + 1) ∧ ra < W ∧ (0 ≤ t ∧ t ≤ 1) ∧
  P ((spiderThick N R a b W S Q).vx u (i / 2) ra (i % 2)) ∧
  (t ≠ 0 → P ((spiderThick N R a b W S Q).vx u ((i + 1) % (2 * (spiderThick N R a b W S Q).L u) / 2)
    rb ((i + 1) % (2 * (spiderThick N R a b W S Q).L u) % 2))) ∧
  z.re = ox R S Q u + (oM N S Q u : ℝ) / 2 +
    ((1 - t) * rho W ra * (X (oM N S Q u) i - oM N S Q u / 2) +
    t * rho W rb * (X (oM N S Q u) ((i + 1) % (2 * (spiderThick N R a b W S Q).L u)) -
      oM N S Q u / 2)) ∧
  z.im = oy R u + ((1 - t) * rho W ra * Y (oM N S Q u) i +
    t * rho W rb * Y (oM N S Q u) ((i + 1) % (2 * (spiderThick N R a b W S Q).L u)))

-- The column of the lower end of lane `k` of step `s` of chain `j`.
private def pc (S Q j s k : ℕ) : ℕ := if s = 0 then (j * (Q + 2) + k + 1) * S else (k + 1) * S

-- The point `z` lies on lane `k` of step `s` of chain `j`, whose ends satisfy `P`.
private def OnLane (N R : ℕ) (a : ℕ → ℕ → ℕ) (b : ℕ → ℕ) (W S Q : ℕ) (z : ℂ) (P : ℕ → Prop)
    (j s k : ℕ) : Prop :=
  j < N ∧ s < cl R ∧ k < Q ∧
  P ((spiderThick N R a b W S Q).vx (eu R j s) (pc S Q j s k) (W - 1) 1) ∧
  P ((spiderThick N R a b W S Q).vx (dv R j s) (2 * chainTop S Q + 1 - (k + 1) * S) (W - 1) 1) ∧
  z.re = 2 * ((j * (Q + 2) + k + 1) * S : ℕ) + 1 ∧ (4 * s + 1 : ℝ) ≤ z.im ∧ z.im ≤ 4 * s + 3

private theorem OnWall.box (H : Sizes N R a b W S Q) {z : ℂ} {P : ℕ → Prop} {u i ra rb : ℕ} {t : ℝ}
    (h : OnWall N R a b W S Q z P u i ra rb t) :
    ((ox R S Q u : ℝ) ≤ z.re ∧ z.re ≤ ox R S Q u + oM N S Q u) ∧
      ((oy R u : ℝ) - 1 ≤ z.im ∧ z.im ≤ oy R u + 1) := by
  obtain ⟨hi, hr, hra, ht, -, -, e1, e2⟩ := h
  obtain ⟨s1, s2, s3⟩ := shape (N := N) (R := R) (a := a) (b := b) (W := W) (S := S) (Q := Q) u
  obtain ⟨b1, b2⟩ := Internal.box (by omega) s3 hi (fun r => (rho_pos H.W_pos r).le) (rho_le hra)
    (rho_le (by omega : rb < W)) ht
  rw [abs_le] at b1 b2
  rw [e1, e2]
  exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩

-- Rungs that meet lie on one wall and share a vertex.
private theorem OnWall.meet (H : Sizes N R a b W S Q) {z : ℂ} {P P' : ℕ → Prop}
    {u i ra rb u' i' ra' rb' : ℕ} {t t' : ℝ}
    (h : OnWall N R a b W S Q z P u i ra rb t) (h' : OnWall N R a b W S Q z P' u' i' ra' rb' t') :
    ∃ v, P v ∧ P' v := by
  obtain ⟨⟨x1, x2⟩, y1, y2⟩ := h.box H
  obtain ⟨⟨x1', x2'⟩, y1', y2'⟩ := h'.box H
  have hS := H.S_two
  have eu' : u = u' := by
    have ey : oy R u ≤ oy R u' + 2 := by
      have : (oy R u : ℝ) ≤ oy R u' + 2 := by linarith
      exact_mod_cast this
    have ey' : oy R u' ≤ oy R u + 2 := by
      have : (oy R u' : ℝ) ≤ oy R u + 2 := by linarith
      exact_mod_cast this
    have ex : ox R S Q u ≤ ox R S Q u' + oM N S Q u' := by
      have : (ox R S Q u : ℝ) ≤ ox R S Q u' + oM N S Q u' := by linarith
      exact_mod_cast this
    have ex' : ox R S Q u' ≤ ox R S Q u + oM N S Q u := by
      have : (ox R S Q u' : ℝ) ≤ ox R S Q u + oM N S Q u := by linarith
      exact_mod_cast this
    by_cases hu : u = 0 <;> by_cases hu' : u' = 0
    · omega
    · simp only [oy, hu, hu', ite_true, ite_false] at ey'; omega
    · simp only [oy, hu, hu', ite_true, ite_false] at ey; omega
    · simp only [oy, ox, oM, hu, hu', ite_false, chainTop] at ey ey' ex ex'
      have strip : ∀ x y : ℕ,
          2 * (x * ((Q + 2) * S)) ≤ 2 * (y * ((Q + 2) * S)) + (2 * ((Q + 1) * S) + 2) → x ≤ y := by
        intro x y hxy
        by_contra hlt
        have := Nat.mul_le_mul_right ((Q + 2) * S) (show y + 1 ≤ x by omega)
        have e1 : (y + 1) * ((Q + 2) * S) = y * ((Q + 2) * S) + ((Q + 1) * S + S) := by ring
        omega
      have hj := Nat.le_antisymm (strip _ _ ex) (strip _ _ ex')
      have hs : (u - 1) % cl R = (u' - 1) % cl R := by omega
      have d1 := Nat.div_add_mod (u - 1) (cl R)
      have d2 := Nat.div_add_mod (u' - 1) (cl R)
      rw [hj, hs] at d1
      omega
  subst eu'
  obtain ⟨hi, hr, hra, ht, p1, p2, e1, e2⟩ := h
  obtain ⟨hi', hr', hra', ht', p1', p2', e1', e2'⟩ := h'
  obtain ⟨s1, s2, s3⟩ := shape (N := N) (R := R) (a := a) (b := b) (W := W) (S := S) (Q := Q) u
  rcases rung s1 s2 s3 hi hi' (rho_mono H.W_pos) (rho_pos H.W_pos) hr hr' ht ht'
      (by linarith) (by linarith) with
    ⟨rfl, rfl⟩ | ⟨rfl, rfl, h1, h2⟩ | ⟨rfl, rfl, h1⟩ | ⟨rfl, rfl, h1⟩
  · exact ⟨_, p1, p1'⟩
  · exact ⟨_, p2 h1, p2' h2⟩
  · exact ⟨_, p2 h1, p1'⟩
  · exact ⟨_, p1, p2' h1⟩

/-! ### Lanes -/

private theorem dv_div (hcl : 1 ≤ cl R) {j s : ℕ} (hs : s < cl R) :
    (dv R j s - 1) / cl R = j ∧ (dv R j s - 1) % cl R = s ∧ dv R j s ≠ 0 := by
  have e : dv R j s - 1 = s + cl R * j := by unfold dv; rw [Nat.mul_comm]; omega
  refine ⟨?_, ?_, by unfold dv; omega⟩
  · rw [e, Nat.add_mul_div_left _ _ hcl, Nat.div_eq_of_lt hs, Nat.zero_add]
  · rw [e, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hs]

private theorem slot_le {k : ℕ} (hk : k < Q) : (k + 1) * S + S ≤ chainTop S Q := by
  have := Nat.mul_le_mul_right S (show k + 1 + 1 ≤ Q + 1 by omega)
  unfold chainTop
  linarith [Nat.add_mul (k + 1) 1 S]

private theorem top_place (hW : 1 ≤ W) {u i : ℕ} (hi : i ≤ oM N S Q u) :
    place N R W S Q u i (W - 1) = ⟨ox R S Q u + i, oy R u + 1⟩ := by
  unfold place X Y
  rw [rho_last hW, ite_eq_left hi, ite_eq_left hi]
  congr 1 <;> ring

private theorem bot_place (hW : 1 ≤ W) {u i : ℕ} (hi : oM N S Q u < i) :
    place N R W S Q u i (W - 1) = ⟨ox R S Q u + (2 * oM N S Q u - i), oy R u - 1⟩ := by
  unfold place X Y
  rw [rho_last hW, ite_eq_right (by omega), ite_eq_right (by omega)]
  congr 1 <;> ring

-- The lower end of a lane.
private theorem low_port (H : Sizes N R a b W S Q) {j s k : ℕ} (hj : j < N) (hs : s < cl R)
    (hk : k < Q) : pc S Q j s k < (spiderThick N R a b W S Q).L (eu R j s) ∧
      place N R W S Q (eu R j s) (2 * pc S Q j s k + 1) (W - 1) =
        ⟨2 * ((j * (Q + 2) + k + 1) * S : ℕ) + 1, 4 * s + 1⟩ := by
  have h1 := slot_le (S := S) hk
  have hS := H.S_two
  by_cases h0 : s = 0
  · subst h0
    have hu : eu R j 0 = 0 := by simp [eu]
    have h2 : (j * (Q + 2) + k + 1) * S ≤ centerTop N S Q := by
      unfold centerTop
      refine Nat.mul_le_mul_right S ?_
      have := Nat.mul_le_mul_right (Q + 2) (show j + 1 ≤ N by omega)
      rw [Nat.add_mul] at this
      omega
    rw [hu]
    refine ⟨by simp only [spiderThick, pc, ite_true]; omega, ?_⟩
    rw [top_place H.W_pos (by simp only [oM, pc, ite_true]; omega)]
    simp only [ox, oy, pc, ite_true]
    push_cast
    congr 1 <;> ring
  · have hu : eu R j s = dv R j (s - 1) := by simp [eu, h0]
    obtain ⟨d1, d2, d3⟩ := dv_div H.cl_pos (j := j) (show s - 1 < cl R by omega)
    rw [hu]
    refine ⟨by simp only [spiderThick, pc, h0, d3, ite_false]; omega, ?_⟩
    rw [top_place H.W_pos (by simp only [oM, pc, h0, d3, ite_false]; omega)]
    simp only [ox, oy, pc, h0, d1, d2, d3, ite_false, show s - 1 + 1 = s by omega]
    push_cast
    congr 1; ring

-- The upper end of a lane.
private theorem high_port (H : Sizes N R a b W S Q) {j s k : ℕ} (hs : s < cl R) (hk : k < Q) :
    2 * chainTop S Q + 1 - (k + 1) * S < (spiderThick N R a b W S Q).L (dv R j s) ∧
      place N R W S Q (dv R j s) (2 * (2 * chainTop S Q + 1 - (k + 1) * S) + 1) (W - 1) =
        ⟨2 * ((j * (Q + 2) + k + 1) * S : ℕ) + 1, 4 * s + 3⟩ := by
  have h1 := slot_le (S := S) hk
  have hS := H.S_two
  obtain ⟨d1, d2, d3⟩ := dv_div H.cl_pos (j := j) hs
  refine ⟨by simp only [spiderThick, d3, ite_false]; omega, ?_⟩
  rw [bot_place H.W_pos (by simp only [oM, d3, ite_false]; omega)]
  simp only [ox, oy, oM, d1, d2, d3, ite_false]
  have e : 2 * (2 * chainTop S Q + 1 - (k + 1) * S) + 1 =
      4 * chainTop S Q + 3 - 2 * ((k + 1) * S) := by omega
  rw [e, Nat.cast_sub (by omega)]
  push_cast
  congr 1 <;> ring

-- A lane end is a point of its wall.
private theorem port_onWall (hW : 1 ≤ W) {z : ℂ} {P : ℕ → Prop} {u c : ℕ}
    (hc : c < (spiderThick N R a b W S Q).L u)
    (hP : P ((spiderThick N R a b W S Q).vx u c (W - 1) 1))
    (hz : z = place N R W S Q u (2 * c + 1) (W - 1)) :
    OnWall N R a b W S Q z P u (2 * c + 1) (W - 1) (W - 1) 0 := by
  refine ⟨by omega, ⟨le_rfl, by omega⟩, by omega, ⟨le_rfl, zero_le_one⟩, ?_,
    fun h => absurd rfl h, ?_, ?_⟩
  · rwa [show (2 * c + 1) / 2 = c by omega, show (2 * c + 1) % 2 = 1 by omega]
  · rw [hz]; simp [place]
  · rw [hz]; simp [place]

private theorem OnLane.low (H : Sizes N R a b W S Q) {z : ℂ} {P : ℕ → Prop} {j s k : ℕ}
    (h : OnLane N R a b W S Q z P j s k) (hz : z.im = 4 * s + 1) :
    ∃ u i ra rb t, OnWall N R a b W S Q z P u i ra rb t := by
  obtain ⟨hj, hs, hk, p1, -, e, -⟩ := h
  obtain ⟨l1, l2⟩ := low_port H hj hs hk
  exact ⟨_, _, _, _, _, port_onWall H.W_pos l1 p1 (by rw [l2]; exact Complex.ext e hz)⟩

private theorem OnLane.high (H : Sizes N R a b W S Q) {z : ℂ} {P : ℕ → Prop} {j s k : ℕ}
    (h : OnLane N R a b W S Q z P j s k) (hz : z.im = 4 * s + 3) :
    ∃ u i ra rb t, OnWall N R a b W S Q z P u i ra rb t := by
  obtain ⟨hj, hs, hk, -, p2, e, -⟩ := h
  obtain ⟨l1, l2⟩ := high_port H (j := j) hs hk
  exact ⟨_, _, _, _, _, port_onWall H.W_pos l1 p2 (by rw [l2]; exact Complex.ext e hz)⟩

-- A lane meets a wall only at one of its ends.
private theorem OnLane.wall (H : Sizes N R a b W S Q) {z : ℂ} {P P' : ℕ → Prop} {j s k : ℕ}
    (h : OnLane N R a b W S Q z P j s k) {u i ra rb : ℕ} {t : ℝ}
    (h' : OnWall N R a b W S Q z P' u i ra rb t) : ∃ v, P v ∧ P' v := by
  obtain ⟨-, y1, y2⟩ := h'.box H
  have l1 := h.2.2.2.2.2.2.1
  have l2 := h.2.2.2.2.2.2.2
  have ends : z.im = 4 * s + 1 ∨ z.im = 4 * s + 3 := by
    have c1 : oy R u ≤ 4 * s + 4 := by
      have : (oy R u : ℝ) ≤ 4 * s + 4 := by linarith
      exact_mod_cast this
    have c2 : 4 * s ≤ oy R u := by
      have : (4 * s : ℝ) ≤ oy R u := by linarith
      exact_mod_cast this
    obtain ⟨w, hw⟩ : ∃ w, oy R u = 4 * w := by
      unfold oy; split
      exacts [⟨0, rfl⟩, ⟨_, rfl⟩]
    have c3 : oy R u = 4 * s ∨ oy R u = 4 * s + 4 := by omega
    rcases c3 with c3 | c3 <;> rw [c3] at y1 y2 <;> push_cast at y1 y2
    · left; linarith
    · right; linarith
  rcases ends with e | e
  · obtain ⟨_, _, _, _, _, h2⟩ := h.low H e
    exact h2.meet H h'
  · obtain ⟨_, _, _, _, _, h2⟩ := h.high H e
    exact h2.meet H h'

private theorem OnLane.meet (H : Sizes N R a b W S Q) {z : ℂ} {P P' : ℕ → Prop} {j s k j' s' k' : ℕ}
    (h : OnLane N R a b W S Q z P j s k) (h' : OnLane N R a b W S Q z P' j' s' k') :
    ∃ v, P v ∧ P' v := by
  obtain ⟨-, -, hk, p1, -, e, y1, y2⟩ := h
  obtain ⟨-, -, hk', p1', -, e', y1', y2'⟩ := h'
  have c1 : s ≤ s' := by
    have : (4 * s + 1 : ℝ) ≤ 4 * s' + 3 := by linarith
    have : 4 * s + 1 ≤ 4 * s' + 3 := by exact_mod_cast this
    omega
  have c2 : s' ≤ s := by
    have : (4 * s' + 1 : ℝ) ≤ 4 * s + 3 := by linarith
    have : 4 * s' + 1 ≤ 4 * s + 3 := by exact_mod_cast this
    omega
  obtain rfl := Nat.le_antisymm c1 c2
  have e2 : (j * (Q + 2) + k + 1) * S = (j' * (Q + 2) + k' + 1) * S := by
    have : (((j * (Q + 2) + k + 1) * S : ℕ) : ℝ) = ((j' * (Q + 2) + k' + 1) * S : ℕ) := by linarith
    exact_mod_cast this
  have e3 := Nat.eq_of_mul_eq_mul_right (by have := H.S_two; omega) e2
  have ej : j = j' := by
    rcases Nat.lt_trichotomy j j' with h | h | h
    · have := Nat.mul_le_mul_right (Q + 2) (show j + 1 ≤ j' by omega)
      rw [Nat.add_mul] at this; omega
    · exact h
    · have := Nat.mul_le_mul_right (Q + 2) (show j' + 1 ≤ j by omega)
      rw [Nat.add_mul] at this; omega
  subst ej
  obtain rfl : k = k' := by omega
  exact ⟨_, p1, p1'⟩

/-! ### Every edge is a rung or a lane -/

private theorem seg {p r z : ℂ} (h : z ∈ segment ℝ p r) : ∃ t : ℝ, (0 ≤ t ∧ t ≤ 1) ∧
    z.re = (1 - t) * p.re + t * r.re ∧ z.im = (1 - t) * p.im + t * r.im := by
  rw [segment_eq_image] at h
  obtain ⟨t, ht, rfl⟩ := h
  exact ⟨t, ht, by simp, by simp⟩

private theorem flatMap_range {α : Type*} (f : ℕ → ℕ → α) {c : ℕ} (hc : 0 < c) (N : ℕ) :
    ((List.range N).flatMap fun j => (List.range c).map (f j)) =
      (List.range (N * c)).map fun i => f (i / c) (i % c) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [List.range_succ, List.flatMap_append, ih, Nat.add_mul, one_mul, List.range_add,
      List.map_append, List.map_map]
    congr 1
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    refine List.map_congr_left fun s hs => ?_
    have hs := List.mem_range.mp hs
    rw [Function.comp_apply, Nat.mul_comm N c, Nat.mul_add_div hc, Nat.div_eq_of_lt hs,
      Nat.add_zero, Nat.mul_add_mod, Nat.mod_eq_of_lt hs]

private abbrev Hit (N R : ℕ) (a : ℕ → ℕ → ℕ) (b : ℕ → ℕ) (W S Q : ℕ) (z : ℂ) (P : ℕ → Prop) :
    Prop :=
  (∃ u i ra rb t, OnWall N R a b W S Q z P u i ra rb t) ∨ ∃ j s k, OnLane N R a b W S Q z P j s k

private theorem edge_hit (H : Sizes N R a b W S Q) {x y : ℕ}
    (he : (x, y) ∈ (spiderThick N R a b W S Q).edges) {z : ℂ} {P : ℕ → Prop} (hx : P x) (hy : P y)
    (hz : z ∈ segment ℝ (q N R a b W S Q x) (q N R a b W S Q y)) : Hit N R a b W S Q z P := by
  obtain ⟨t, ht, e1, e2⟩ := seg hz
  unfold Thick.edges at he
  rw [List.mem_append, List.mem_append] at he
  rcases he with (he | he) | he
  · simp only [Thick.ringEdges, List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil,
      or_false, Prod.mk.injEq] at he
    obtain ⟨u, hu, c, hc, r, hr, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := he
    · rw [q_vx hc hr two_pos, q_vx hc hr one_lt_two] at e1 e2
      have m1 : (2 * c + 1) % (2 * (spiderThick N R a b W S Q).L u) = 2 * c + 1 :=
        Nat.mod_eq_of_lt (by omega)
      refine Or.inl ⟨u, 2 * c, r, r, t, by omega, ⟨le_rfl, by omega⟩, hr, ht, ?_, fun _ => ?_,
        ?_, ?_⟩
      · rwa [show 2 * c / 2 = c by omega, show 2 * c % 2 = 0 by omega]
      · rwa [m1, show (2 * c + 1) / 2 = c by omega, show (2 * c + 1) % 2 = 1 by omega]
      · rw [m1, e1]; simp only [place, Nat.add_zero]; ring
      · rw [m1, e2]; simp only [place, Nat.add_zero]; ring
    · have hc' : (c + 1) % (spiderThick N R a b W S Q).L u < (spiderThick N R a b W S Q).L u :=
        Nat.mod_lt _ (by omega)
      rw [q_vx hc hr one_lt_two, q_vx hc' hr two_pos] at e1 e2
      have m1 : (2 * c + 1 + 1) % (2 * (spiderThick N R a b W S Q).L u) =
          2 * ((c + 1) % (spiderThick N R a b W S Q).L u) := by
        rw [show 2 * c + 1 + 1 = 2 * (c + 1) by ring, Nat.mul_mod_mul_left]
      refine Or.inl ⟨u, 2 * c + 1, r, r, t, by omega, ⟨le_rfl, by omega⟩, hr, ht, ?_,
        fun _ => ?_, ?_, ?_⟩
      · rwa [show (2 * c + 1) / 2 = c by omega, show (2 * c + 1) % 2 = 1 by omega]
      · rwa [m1, Nat.mul_div_cancel_left _ two_pos, Nat.mul_mod_right]
      · rw [m1, e1]; simp only [place, Nat.add_zero]; ring
      · rw [m1, e2]; simp only [place, Nat.add_zero]; ring
  · simp only [Thick.radialEdges, List.mem_flatMap, List.mem_range, List.mem_map,
      Prod.mk.injEq] at he
    obtain ⟨u, hu, c, hc, r, hr, rfl, rfl⟩ := he
    have hr' : r + 1 < W := by change r < W - 1 at hr; omega
    rw [q_vx hc (by omega) one_lt_two, q_vx hc hr' two_pos] at e1 e2
    have m1 : (2 * c + 1) % (2 * (spiderThick N R a b W S Q).L u) = 2 * c + 1 :=
      Nat.mod_eq_of_lt (by omega)
    refine Or.inl ⟨u, 2 * c, r + 1, r, 1 - t, by omega, ⟨by omega, le_rfl⟩, hr',
      ⟨by linarith, by linarith⟩, ?_, fun _ => ?_, ?_, ?_⟩
    · rwa [show 2 * c / 2 = c by omega, show 2 * c % 2 = 0 by omega]
    · rwa [m1, show (2 * c + 1) / 2 = c by omega, show (2 * c + 1) % 2 = 1 by omega]
    · rw [m1, e1]; simp only [place, Nat.add_zero]; ring
    · rw [m1, e2]; simp only [place, Nat.add_zero]; ring
  · simp only [Thick.laneEdges, List.mem_flatMap, List.mem_range, List.mem_map, Prod.mk.injEq] at he
    obtain ⟨⟨e, i⟩, hp, k, hk, rfl, rfl⟩ := he
    have hE : (spiderThick N R a b W S Q).E = (List.range (N * cl R)).map fun i =>
        (eu R (i / cl R) (i % cl R), ev R (i / cl R) (i % cl R), wt a b (i / cl R) (i % cl R)) :=
      flatMap_range _ H.cl_pos N
    rw [List.mem_zipIdx_iff_getElem?, hE] at hp
    obtain ⟨hi, rfl⟩ : i < N * cl R ∧ (eu R (i / cl R) (i % cl R), ev R (i / cl R) (i % cl R),
        wt a b (i / cl R) (i % cl R)) = e := by
      simp only [List.getElem?_map, Option.map_eq_some_iff, List.getElem?_eq_some_iff,
        List.length_range, List.getElem_range] at hp
      obtain ⟨_, ⟨h, rfl⟩, h'⟩ := hp
      exact ⟨h, h'⟩
    have hs := Nat.mod_lt i H.cl_pos
    have hj : i / cl R < N := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm] at hi)
    have hkQ : k < Q := lt_of_lt_of_le hk (H.slots _ _ hs)
    have hW : W - 1 < W := by have := H.W_pos; omega
    obtain ⟨l1, l2⟩ := low_port H hj hs hkQ
    obtain ⟨l3, l4⟩ := high_port H (j := i / cl R) hs hkQ
    have x1 := q_vx l1 hW one_lt_two
    have x2 := q_vx l3 hW one_lt_two
    rw [l2] at x1
    rw [l4] at x2
    change z.re = (1 - t) * (q N R a b W S Q ((spiderThick N R a b W S Q).vx (eu R _ _)
      (pc S Q _ _ _) (W - 1) 1)).re + t * (q N R a b W S Q ((spiderThick N R a b W S Q).vx
        (dv R _ _) (2 * chainTop S Q + 1 - (k + 1) * S) (W - 1) 1)).re at e1
    change z.im = (1 - t) * (q N R a b W S Q ((spiderThick N R a b W S Q).vx (eu R _ _)
      (pc S Q _ _ _) (W - 1) 1)).im + t * (q N R a b W S Q ((spiderThick N R a b W S Q).vx
        (dv R _ _) (2 * chainTop S Q + 1 - (k + 1) * S) (W - 1) 1)).im at e2
    rw [x1, x2] at e1 e2
    refine Or.inr ⟨i / cl R, i % cl R, k, hj, hs, hkQ, hx, hy, ?_, ?_, ?_⟩
    · rw [e1]; ring
    · rw [e2]; dsimp only; linarith [ht.1]
    · rw [e2]; dsimp only; linarith [ht.2]

open FeedbackVertexSetBipartitePlanarMaxDegreeFour in
private theorem spider_clear (H : Sizes N R a b W S Q) :
    Clear (V := Fin (spiderThick N R a b W S Q).size)
      (fun x y => ((x : ℕ), (y : ℕ)) ∈ (spiderThick N R a b W S Q).edges)
      (fun x => q N R a b W S Q x) := by
  have hit : ∀ {x y : Fin (spiderThick N R a b W S Q).size},
      Stroke (V := Fin (spiderThick N R a b W S Q).size)
        (fun x y => ((x : ℕ), (y : ℕ)) ∈ (spiderThick N R a b W S Q).edges) x y → ∀ {z : ℂ},
      z ∈ segment ℝ (q N R a b W S Q x) (q N R a b W S Q y) →
      Hit N R a b W S Q z fun v => v = x ∨ v = y := by
    rintro x y (rfl | h | h) z hz
    · obtain ⟨u, hu, c, hc, r, hr, β, hβ, hv⟩ := vx_surj _ x.2
      rw [segment_same, Set.mem_singleton_iff, ← hv, q_vx hc hr hβ] at hz
      refine Or.inl ⟨u, 2 * c + β, r, r, 0, by omega, ⟨le_rfl, by omega⟩, hr, ⟨le_rfl, zero_le_one⟩,
        Or.inl ?_, fun h => absurd rfl h, ?_, ?_⟩
      · rw [← hv, show (2 * c + β) / 2 = c by omega, show (2 * c + β) % 2 = β by omega]
      · rw [hz]; simp [place]
      · rw [hz]; simp [place]
    · exact edge_hit H h (Or.inl rfl) (Or.inr rfl) hz
    · rw [segment_symm] at hz
      exact edge_hit H h (Or.inr rfl) (Or.inl rfl) hz
  intro x y x' y' h h' n1 n2 n3 n4
  rw [Set.disjoint_left]
  intro z hz hz'
  have common : ∃ v : ℕ, (v = x ∨ v = y) ∧ (v = x' ∨ v = y') := by
    rcases hit h hz with ⟨_, _, _, _, _, w⟩ | ⟨_, _, _, l⟩ <;>
      rcases hit h' hz' with ⟨_, _, _, _, _, w'⟩ | ⟨_, _, _, l'⟩
    · exact w.meet H w'
    · obtain ⟨v, p, p'⟩ := l'.wall H w
      exact ⟨v, p', p⟩
    · exact l.wall H w'
    · exact l.meet H l'
  obtain ⟨v, rfl | rfl, h | h⟩ := common
  · exact n1 (Fin.ext h)
  · exact n2 (Fin.ext h)
  · exact n3 (Fin.ext h)
  · exact n4 (Fin.ext h)

end Spider

-- The weights of a graph's spider fit in the slots.
private theorem graph_sizes (n : ℕ) (es : List (ℕ × ℕ)) (hn : 1 ≤ n) :
    Sizes (Nc n es) (Rc n es) (ac n es) (bc n es) (3 * graphK n es + 1) (9 * graphK n es + 6)
      (3 * (bc n es 0 + ac n es 0 0)) := by
  have hR : 2 ≤ Rc n es := by unfold Rc; omega
  have kk3 : ∀ i, kk n es i ≤ 3 := by
    intro i; unfold kk supp; split_ifs <;> simp
  have hbase : ∀ i j, base n es i j ≤ 17 := by
    intro i j
    have h1 : (supp n es i).count j ≤ kk n es i := List.count_le_length
    have h2 := kk3 i
    unfold base
    split_ifs <;> omega
  have hb0 : 88 * Rc n es ≤ bc n es 0 := by
    have h1 : 4 ≤ Nc n es / 2 := by unfold Nc; omega
    have h2 := Nat.mul_le_mul_right (Rc n es) h1
    unfold bc
    rw [Nat.sub_zero]
    omega
  have ha0 : 22 * Rc n es ≤ ac n es 0 0 := by unfold ac; omega
  have ha : ∀ i j, ac n es i j ≤ 17 + 22 * (Rc n es - i) := by
    intro i j
    have := hbase i j
    unfold ac; omega
  refine ⟨by unfold Nc; omega, by unfold cl; omega, by omega, by omega, fun j s hs => ?_⟩
  refine Nat.mul_le_mul_left 3 ?_
  unfold cl at hs
  unfold wt eW
  split_ifs with h0 h1
  · have := ha 0 j; omega
  · have := ha ((s + 1) / 2) j; omega
  · have := ha (s / 2) 0; omega

-- The thickened spider of a graph is planar.
theorem planar (n : ℕ) (es : List (ℕ × ℕ)) (hn : 1 ≤ n)
    (hes : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) :
    (Cslib.Complexity.Karp.edgeGraph (graphThick n es).size (graphThick n es).edges).IsPlanar := by
  -- the drawing needs no condition on the edges of the graph
  have _ := hes
  refine (spider_clear (graph_sizes n es hn)).planar fun x y h => ?_
  exact Or.inr ((SimpleGraph.fromRel_adj _ _ _).mp h).2

end Internal
end MetaMathlibExt.Complexity.NPComplete.MinimumCutLinearArrangementPlanarMaxDegreeThree
