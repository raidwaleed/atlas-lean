/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Geometry.Euclidean.Sphere.Basic

import Mathlib.Analysis.InnerProductSpace.TwoDim
import Mathlib.Tactic.LinearCombination

/-!
# The butterfly theorem

Through the midpoint `M` of a chord `PQ` of a circle in a Euclidean plane draw two chords `AB`
and `CD`, such that the lines `AB`, `CD` and `PQ` are pairwise distinct. If the line `AD` meets
the line `PQ` at `X` and the line `BC` meets it at `Y`, then `M` is the midpoint of `XY`. The
statement is for full lines, so `X` and `Y` may lie outside the segment `PQ`.

The proof is by coordinates. Put the origin at `M`, take `u = Q -ᵥ M`, and give each point `Z`
the coordinates `⟪u, Z -ᵥ M⟫` and `o.areaForm u (Z -ᵥ M)`, for an orientation `o` of the plane.
The circle becomes `x² + y² - 2 q y = ‖u‖⁴` for a constant `q`. On a chord through the origin
the coordinate vectors of its ends are `a` and `s a` with `s (a₁² + a₂²) = -‖u‖⁴`, and then the
abscissae of `X` and `Y` add up to zero, while their ordinates are zero.

## References

* [R. A. Johnson, *Modern Geometry* (§105, pp. 78–79)][johnson1929modern] (not read; unverified).
-/

public section

open EuclideanGeometry Module
open scoped RealInnerProductSpace

namespace EuclideanGeometry.Sphere

/-- The algebraic core: coordinates of the chord ends and of the two points on `PQ`. -/
private theorem butterfly_algebra {L q a₁ a₂ b₁ b₂ c₁ c₂ d₁ d₂ x y l k m n : ℝ} (hL : L ≠ 0)
    (ha : a₁ ^ 2 + a₂ ^ 2 - 2 * q * a₂ = L ^ 2) (hb : b₁ ^ 2 + b₂ ^ 2 - 2 * q * b₂ = L ^ 2)
    (hc : c₁ ^ 2 + c₂ ^ 2 - 2 * q * c₂ = L ^ 2) (hd : d₁ ^ 2 + d₂ ^ 2 - 2 * q * d₂ = L ^ 2)
    (hab₁ : a₁ + l * (b₁ - a₁) = 0) (hab₂ : a₂ + l * (b₂ - a₂) = 0)
    (hcd₁ : c₁ + k * (d₁ - c₁) = 0) (hcd₂ : c₂ + k * (d₂ - c₂) = 0)
    (hx₁ : a₁ + m * (d₁ - a₁) = x) (hx₂ : a₂ + m * (d₂ - a₂) = 0)
    (hy₁ : b₁ + n * (c₁ - b₁) = y) (hy₂ : b₂ + n * (c₂ - b₂) = 0)
    (hdet : a₁ * c₂ - a₂ * c₁ ≠ 0) : x + y = 0 := by
  have hL2 : L ^ 2 ≠ 0 := pow_ne_zero 2 hL
  -- `B` and `D` are the second points of the chords through the origin
  have hl : l ≠ 0 := by
    rintro rfl
    have h1 : a₁ = 0 := by linear_combination hab₁
    have h2 : a₂ = 0 := by linear_combination hab₂
    subst h1 h2
    exact hL2 (by linear_combination -ha)
  have hk : k ≠ 0 := by
    rintro rfl
    have h1 : c₁ = 0 := by linear_combination hcd₁
    have h2 : c₂ = 0 := by linear_combination hcd₂
    subst h1 h2
    exact hL2 (by linear_combination -hc)
  set s := (l - 1) / l with hs
  set t := (k - 1) / k with ht
  have hb₁ : b₁ = s * a₁ := by
    rw [hs, div_mul_eq_mul_div, eq_div_iff hl]; linear_combination hab₁
  have hb₂ : b₂ = s * a₂ := by
    rw [hs, div_mul_eq_mul_div, eq_div_iff hl]; linear_combination hab₂
  have hd₁ : d₁ = t * c₁ := by
    rw [ht, div_mul_eq_mul_div, eq_div_iff hk]; linear_combination hcd₁
  have hd₂ : d₂ = t * c₂ := by
    rw [ht, div_mul_eq_mul_div, eq_div_iff hk]; linear_combination hcd₂
  have hs1 : s - 1 ≠ 0 := by
    rw [hs, div_sub_one hl]; simp [hl]
  have ht1 : t - 1 ≠ 0 := by
    rw [ht, div_sub_one hk]; simp [hk]
  clear_value s t
  subst hb₁ hb₂ hd₁ hd₂
  -- the product of the two roots of the chord equation
  have hsN : s * (a₁ ^ 2 + a₂ ^ 2) = -L ^ 2 := by
    have h : (s - 1) * ((s + 1) * (a₁ ^ 2 + a₂ ^ 2) - 2 * q * a₂) = 0 := by
      linear_combination hb - ha
    have h' := (mul_eq_zero.1 h).resolve_left hs1
    linear_combination h' - ha
  have htN : t * (c₁ ^ 2 + c₂ ^ 2) = -L ^ 2 := by
    have h : (t - 1) * ((t + 1) * (c₁ ^ 2 + c₂ ^ 2) - 2 * q * c₂) = 0 := by
      linear_combination hd - hc
    have h' := (mul_eq_zero.1 h).resolve_left ht1
    linear_combination h' - hc
  have hs0 : s ≠ 0 := by rintro rfl; exact hL2 (by linear_combination hsN)
  have ht0 : t ≠ 0 := by rintro rfl; exact hL2 (by linear_combination htN)
  have hNa : a₁ ^ 2 + a₂ ^ 2 ≠ 0 := by
    intro h; rw [h, mul_zero] at hsN; exact hL2 (by linear_combination hsN)
  have hNc : c₁ ^ 2 + c₂ ^ 2 ≠ 0 := by
    intro h; rw [h, mul_zero] at htN; exact hL2 (by linear_combination htN)
  have hT : t * c₂ - a₂ ≠ 0 := by
    intro hT
    have h1 : a₂ = 0 := by linear_combination hx₂ - m * hT
    have h2 : t * c₂ = 0 := by linear_combination hT + h1
    have h3 : c₂ = 0 := (mul_eq_zero.1 h2).resolve_left ht0
    exact hdet (by rw [h1, h3]; ring)
  have hS : c₂ - s * a₂ ≠ 0 := by
    intro hS
    have h1 : s * a₂ = 0 := by linear_combination hy₂ - n * hS
    have h2 : a₂ = 0 := (mul_eq_zero.1 h1).resolve_left hs0
    have h3 : c₂ = 0 := by linear_combination hS + h1
    exact hdet (by rw [h2, h3]; ring)
  have ex : x * (t * c₂ - a₂) = t * (a₁ * c₂ - a₂ * c₁) := by
    linear_combination (-(t * c₂ - a₂)) * hx₁ + (t * c₁ - a₁) * hx₂
  have ey : y * (c₂ - s * a₂) = s * (a₁ * c₂ - a₂ * c₁) := by
    linear_combination (-(c₂ - s * a₂)) * hy₁ + (c₁ - s * a₁) * hy₂
  have key : (x + y) * (t * c₂ - a₂) * (c₂ - s * a₂) * (a₁ ^ 2 + a₂ ^ 2) *
      (c₁ ^ 2 + c₂ ^ 2) = 0 := by
    linear_combination ((c₂ - s * a₂) * (a₁ ^ 2 + a₂ ^ 2) * (c₁ ^ 2 + c₂ ^ 2)) * ex +
      ((t * c₂ - a₂) * (a₁ ^ 2 + a₂ ^ 2) * (c₁ ^ 2 + c₂ ^ 2)) * ey +
      (a₁ * c₂ - a₂ * c₁) * (((a₁ ^ 2 + a₂ ^ 2) * c₂ - (c₂ - a₂) * L ^ 2) * htN +
        ((c₂ - a₂) * (t * (c₁ ^ 2 + c₂ ^ 2)) - (c₁ ^ 2 + c₂ ^ 2) * a₂) * hsN +
        L ^ 2 * (-c₂ * ha + a₂ * hc))
  simpa [hT, hS, hNa, hNc] using key

variable {V Pt : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [MetricSpace Pt] [NormedAddTorsor V Pt]

/-- A vector is determined by its inner-product and area-form coordinates relative to a nonzero
`u`. -/
private theorem eq_of_coords [Fact (finrank ℝ V = 2)] (o : Orientation ℝ V (Fin 2)) {u v w : V}
    (hu : u ≠ 0) (h₁ : ⟪u, v⟫ = ⟪u, w⟫) (h₂ : o.areaForm u v = o.areaForm u w) : v = w := by
  have h := o.inner_sq_add_areaForm_sq u (v - w)
  rw [inner_sub_right, map_sub, h₁, h₂, sub_self, sub_self] at h
  have hu2 : ‖u‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 hu)
  have h' : ‖v - w‖ ^ 2 = 0 := by
    rcases mul_eq_zero.1 (by linear_combination -h : ‖u‖ ^ 2 * ‖v - w‖ ^ 2 = 0) with h | h
    · exact absurd h hu2
    · exact h
  exact sub_eq_zero.1 (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h'))

/-- The coordinates of a point on a line through two points. -/
private theorem coords_of_mem_line [Fact (finrank ℝ V = 2)] (o : Orientation ℝ V (Fin 2)) (u : V)
    {A D Z M : Pt} (h : Z ∈ line[ℝ, A, D]) : ∃ μ : ℝ,
    ⟪u, A -ᵥ M⟫ + μ * (⟪u, D -ᵥ M⟫ - ⟪u, A -ᵥ M⟫) = ⟪u, Z -ᵥ M⟫ ∧
    o.areaForm u (A -ᵥ M) + μ * (o.areaForm u (D -ᵥ M) - o.areaForm u (A -ᵥ M)) =
      o.areaForm u (Z -ᵥ M) := by
  obtain ⟨μ, rfl⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.1 h
  have hv : AffineMap.lineMap A D μ -ᵥ M = (A -ᵥ M) + μ • ((D -ᵥ M) - (A -ᵥ M)) := by
    rw [AffineMap.lineMap_apply, vadd_vsub_assoc, vsub_sub_vsub_cancel_right, add_comm]
  refine ⟨μ, ?_, ?_⟩
  · rw [hv, inner_add_right, inner_smul_right, inner_sub_right]
  · rw [hv, map_add, map_smul, map_sub, smul_eq_mul]

/-- **Butterfly theorem.** Let `ω` be a circle in a Euclidean plane, modelled as a sphere in a
metric affine space over a two-dimensional real inner product space. Let `P ≠ Q` be points of `ω`
and let `M` be the midpoint of the chord `PQ`. Let `A, B, C, D` be points of `ω` with `A ≠ B`,
`C ≠ D`, such that `M` lies on the lines `AB` and `CD` and the lines `AB`, `CD` and `PQ` are
pairwise distinct. If `X` is a common point of the lines `AD` and `PQ` and `Y` is a common point
of the lines `BC` and `PQ`, then `M` is the midpoint of `XY`.

Lines are affine spans `line[ℝ, A, B]`. The points `X` and `Y` may lie outside the segment `PQ`.
A `Sphere` may have any real radius; containing `P ≠ Q` makes the radius of `ω` positive.
The hypotheses `A ≠ B`, `C ≠ D`, `AB ≠ PQ` and `CD ≠ PQ` are kept from the statement but the
proof does not use them: `A ≠ B` and `C ≠ D` follow from `M` lying on those lines, since `M` is
not on `ω`, and the conclusion also holds when `AB` or `CD` is the line `PQ`.

Source: [R. A. Johnson, *Modern Geometry* (§105, pp. 78–79)][johnson1929modern]
(not read; unverified); Y. Zhao, *Cyclic quadrilaterals: the big picture*, Winter Camp 2009
notes, <https://yufeizhao.com/olympiad/cyclic_quad.pdf> (Section 9, Problem 6 (b))
(not read; unverified); A. Bogomolny, *The butterfly theorem*, Cut the Knot,
<https://www.cut-the-knot.org/pythagoras/Butterfly.shtml> (not read; unverified);
*Butterfly theorem*, Wikipedia, <https://en.wikipedia.org/wiki/Butterfly_theorem>
(not read; unverified). -/
theorem butterfly_theorem [Fact (finrank ℝ V = 2)] (ω : Sphere Pt) {P Q A B C D X Y : Pt}
    (hP : P ∈ ω) (hQ : Q ∈ ω) (hPQ : P ≠ Q)
    (hA : A ∈ ω) (hB : B ∈ ω) (hC : C ∈ ω) (hD : D ∈ ω) (_hAB : A ≠ B) (_hCD : C ≠ D)
    (hMAB : midpoint ℝ P Q ∈ line[ℝ, A, B]) (hMCD : midpoint ℝ P Q ∈ line[ℝ, C, D])
    (hABCD : line[ℝ, A, B] ≠ line[ℝ, C, D]) (_hABPQ : line[ℝ, A, B] ≠ line[ℝ, P, Q])
    (_hCDPQ : line[ℝ, C, D] ≠ line[ℝ, P, Q])
    (hXAD : X ∈ line[ℝ, A, D]) (hXPQ : X ∈ line[ℝ, P, Q])
    (hYBC : Y ∈ line[ℝ, B, C]) (hYPQ : Y ∈ line[ℝ, P, Q]) :
    midpoint ℝ X Y = midpoint ℝ P Q := by
  set M := midpoint ℝ P Q with hM
  have : FiniteDimensional ℝ V := .of_fact_finrank_eq_two
  let o : Orientation ℝ V (Fin 2) := (Module.finBasisOfFinrankEq ℝ V Fact.out).orientation
  set u : V := Q -ᵥ M with hu
  have hPu : P -ᵥ M = -u := by
    rw [hu, hM, left_vsub_midpoint, right_vsub_midpoint, ← smul_neg, neg_vsub_eq_vsub_rev]
  have hu0 : u ≠ 0 := by
    intro h
    apply hPQ
    have h2 : P -ᵥ M = Q -ᵥ M := by rw [hPu, ← hu, h, neg_zero]
    exact vsub_left_cancel h2
  set L : ℝ := ‖u‖ ^ 2 with hL
  have hL0 : L ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 hu0)
  -- the circle in the coordinates `⟪u, ·⟫` and `o.areaForm u ·` centred at `M`
  have circ : ∀ Z ∈ ω, (⟪u, Z -ᵥ M⟫ - ⟪u, ω.center -ᵥ M⟫) ^ 2 +
      (o.areaForm u (Z -ᵥ M) - o.areaForm u (ω.center -ᵥ M)) ^ 2 = L * ω.radius ^ 2 := by
    intro Z hZ
    have h1 : ‖Z -ᵥ M - (ω.center -ᵥ M)‖ = ω.radius := by
      rw [vsub_sub_vsub_cancel_right, ← dist_eq_norm_vsub V]; exact mem_sphere.1 hZ
    have h := o.inner_sq_add_areaForm_sq u (Z -ᵥ M - (ω.center -ᵥ M))
    rw [h1, inner_sub_right, map_sub] at h
    exact h
  have hP₁ : ⟪u, P -ᵥ M⟫ = -L := by rw [hPu, inner_neg_right, real_inner_self_eq_norm_sq]
  have hP₂ : o.areaForm u (P -ᵥ M) = 0 := by rw [hPu, map_neg, o.areaForm_apply_self, neg_zero]
  have hQ₁ : ⟪u, Q -ᵥ M⟫ = L := real_inner_self_eq_norm_sq u
  have hQ₂ : o.areaForm u (Q -ᵥ M) = 0 := o.areaForm_apply_self u
  have hcP := circ P hP
  have hcQ := circ Q hQ
  rw [hP₁, hP₂] at hcP
  rw [hQ₁, hQ₂] at hcQ
  have hq₁ : ⟪u, ω.center -ᵥ M⟫ = 0 := by
    have h : (4 * L) * ⟪u, ω.center -ᵥ M⟫ = 0 := by linear_combination hcP - hcQ
    exact (mul_eq_zero.1 h).resolve_left (mul_ne_zero four_ne_zero hL0)
  have circ' : ∀ Z ∈ ω, ⟪u, Z -ᵥ M⟫ ^ 2 + o.areaForm u (Z -ᵥ M) ^ 2 -
      2 * o.areaForm u (ω.center -ᵥ M) * o.areaForm u (Z -ᵥ M) = L ^ 2 := by
    intro Z hZ
    have h := circ Z hZ
    rw [hq₁] at h hcQ
    linear_combination h - hcQ
  have hMM₁ : ⟪u, M -ᵥ M⟫ = 0 := by rw [vsub_self, inner_zero_right]
  have hMM₂ : o.areaForm u (M -ᵥ M) = 0 := by rw [vsub_self, map_zero]
  -- `M` is not on the circle
  have hne : ∀ Z ∈ ω, Z ≠ M := by
    intro Z hZ h
    have h' := circ' Z hZ
    rw [h, hMM₁, hMM₂] at h'
    exact pow_ne_zero 2 hL0 (by linear_combination -h')
  obtain ⟨l, hl₁, hl₂⟩ := coords_of_mem_line o u (M := M) hMAB
  obtain ⟨k, hk₁, hk₂⟩ := coords_of_mem_line o u (M := M) hMCD
  obtain ⟨m, hm₁, hm₂⟩ := coords_of_mem_line o u (M := M) hXAD
  obtain ⟨n, hn₁, hn₂⟩ := coords_of_mem_line o u (M := M) hYBC
  obtain ⟨ν₁, -, hX₂⟩ := coords_of_mem_line o u (M := M) hXPQ
  obtain ⟨ν₂, -, hY₂⟩ := coords_of_mem_line o u (M := M) hYPQ
  rw [hMM₁] at hl₁ hk₁
  rw [hMM₂] at hl₂ hk₂
  rw [hP₂, hQ₂, sub_zero, mul_zero, add_zero] at hX₂ hY₂
  rw [← hX₂] at hm₂
  rw [← hY₂] at hn₂
  -- the chords `AB` and `CD` are not parallel
  have hdet : ⟪u, A -ᵥ M⟫ * o.areaForm u (C -ᵥ M) - o.areaForm u (A -ᵥ M) * ⟪u, C -ᵥ M⟫ ≠ 0 := by
    intro h0
    apply hABCD
    have hAM := hne A hA
    have hCM := hne C hC
    have hNa : ⟪u, A -ᵥ M⟫ ^ 2 + o.areaForm u (A -ᵥ M) ^ 2 ≠ 0 := by
      intro h
      obtain ⟨h1, h2⟩ := (add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).1 h
      replace h1 := pow_eq_zero_iff two_ne_zero |>.1 h1
      replace h2 := pow_eq_zero_iff two_ne_zero |>.1 h2
      apply hAM
      apply vsub_left_cancel (p := M)
      apply eq_of_coords o hu0
      · rw [h1, vsub_self, inner_zero_right]
      · rw [h2, vsub_self, map_zero]
    set r := (⟪u, A -ᵥ M⟫ * ⟪u, C -ᵥ M⟫ + o.areaForm u (A -ᵥ M) * o.areaForm u (C -ᵥ M)) /
      (⟪u, A -ᵥ M⟫ ^ 2 + o.areaForm u (A -ᵥ M) ^ 2) with hr
    have hvec : r • (A -ᵥ M) = C -ᵥ M := by
      apply eq_of_coords o hu0
      · rw [inner_smul_right, hr, div_mul_eq_mul_div, div_eq_iff hNa]
        linear_combination o.areaForm u (A -ᵥ M) * h0
      · rw [map_smul, smul_eq_mul, hr, div_mul_eq_mul_div, div_eq_iff hNa]
        linear_combination -⟪u, A -ᵥ M⟫ * h0
    have hCmem : C ∈ line[ℝ, A, M] := by
      rw [← vsub_vadd C M, vadd_right_mem_affineSpan_pair]
      exact ⟨r, hvec⟩
    have h1 : line[ℝ, A, M] = line[ℝ, A, B] := affineSpan_pair_eq_of_right_mem_of_ne hMAB hAM.symm
    have h2 : line[ℝ, C, M] = line[ℝ, C, D] := affineSpan_pair_eq_of_right_mem_of_ne hMCD hCM.symm
    have h3 : line[ℝ, C, M] = line[ℝ, A, M] :=
      affineSpan_pair_eq_of_mem_of_mem_of_ne hCmem (right_mem_affineSpan_pair ℝ A M) hCM
    rw [← h1, ← h3, h2]
  have key := butterfly_algebra hL0 (circ' A hA) (circ' B hB) (circ' C hC) (circ' D hD)
    hl₁ hl₂ hk₁ hk₂ hm₁ hm₂ hn₁ hn₂ hdet
  rw [midpoint_eq_iff, AffineEquiv.pointReflection_apply, eq_comm, eq_vadd_iff_vsub_eq]
  apply eq_of_coords o hu0
  · rw [← neg_vsub_eq_vsub_rev X M, inner_neg_right]
    linear_combination key
  · rw [← neg_vsub_eq_vsub_rev X M, map_neg, ← hX₂, ← hY₂, neg_zero]

end EuclideanGeometry.Sphere
