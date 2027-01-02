/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.MetricSpace.IsometricSMul
public import MathlibExt.Topology.MetricSpace.GeodesicSpace
public import MathlibExt.Topology.MetricSpace.GromovHyperbolic
public import MathlibExt.Topology.MetricSpace.RealTree
import Mathlib.Dynamics.FixedPoints.Topology
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Axes, minimal subtrees and tripod points in real trees

Part 1 of the proof that hyperbolic groups are equationally Noetherian starts with the geometry
used in `exists_limitAction` (StableLimitAction). To pass from shortening to finite tests it
assembles data on simplicial trees (`step_of_action`, FiniteTreeCore).
The map in HyperbolicLimitCriterion ends with `factorsThroughLimit_of_treePieces`: for finitely
generated sources and hyperbolic targets it reduces factorization to a tree decomposition.
-/

@[expose] public section

open Set

namespace Metric

variable {X : Type*} [MetricSpace X]

-- A real tree is geodesic and `0`-hyperbolic. This is the same notion as `IsMetricTree` in
-- ComplexHyperbolicPlaneFourTreesOWR761Problem005, expressed with the metric API to avoid
-- importing that problem's complex analysis.
def IsRealTree (X : Type*) [MetricSpace X] : Prop :=
  IsGeodesicSpace X ∧ IsDeltaHyperbolic X 0

-- **Points between two points.** In a geodesic space, for `0 ≤ t ≤ d(x, y)` there is a point
-- between `x` and `y` at distance `t` from `x`.
theorem IsGeodesicSpace.exists_between (hX : IsGeodesicSpace X) (x y : X) {t : ℝ} (ht₀ : 0 ≤ t)
    (ht : t ≤ dist x y) : ∃ z, dist x z = t ∧ dist x z + dist z y = dist x y := by
  obtain ⟨z, h1, h2⟩ := hX.exists_dist_eq_dist_eq x y ht₀ ht
  exact ⟨z, h1, by rw [h1, h2]; ring⟩

namespace IsRealTree

variable {H : Type*} [Group H] [MulAction H X] [IsIsometricSMul H X]

-- **A criterion for fixed points.** Let a group act by isometries on a real tree. If `d(x, g² x) ≤
-- d(x, g x)` for some point `x`, then `g` fixes a point.
private theorem exists_smul_eq_of_dist_sq_le (hT : IsRealTree X) (g : H) (x : X)
    (h : dist x ((g ^ 2) • x) ≤ dist x (g • x)) : ∃ m : X, g • m = m := by
  set a := dist x (g • x) with ha
  have ha0 : 0 ≤ a := dist_nonneg
  obtain ⟨m, hm, hmx⟩ := hT.1.exists_between (g • x) x (t := a / 2) (by linarith)
    (by rw [dist_comm]; linarith)
  refine ⟨m, ?_⟩
  have hg2 : (g ^ 2) • x = g • g • x := by rw [pow_two, mul_smul]
  have hgxx : dist (g • x) x = a := by rw [dist_comm]
  have hxm : dist x m = a / 2 := by rw [dist_comm]; linarith
  -- `g • m` lies between `g • x` and `g² • x`, at distance `a / 2` from `g • x`.
  have hgm : dist (g • x) (g • m) = a / 2 := by
    rw [dist_smul, hxm]
  have hgmx : dist (g • x) (g • m) + dist (g • m) (g • g • x) = dist (g • x) (g • g • x) := by
    rw [dist_smul, dist_smul, dist_smul, hxm, dist_comm m (g • x), hm, ← ha]
    ring
  have hprod : a / 2 ≤ gromovProduct (g • x) x (g • g • x) := by
    rw [gromovProduct_eq, ← hg2]
    have : dist (g • x) ((g ^ 2) • x) = a := by
      rw [hg2, dist_smul]
    rw [this, dist_comm (g • x) x]
    linarith
  have hmprod : gromovProduct (g • x) m x = a / 2 := by
    rw [gromovProduct_eq_of_dist_add_dist_eq hmx, hm]
  have hgmprod : gromovProduct (g • x) (g • m) x = a / 2 := by
    rw [gromovProduct_eq_of_dist_le hT.2 hgmx (by rw [hgm, gromovProduct_comm]; exact hprod),
      hgm]
  exact eq_of_le_gromovProduct hT.2 (w := g • x) (y := x) hgm hm hgmprod.ge hmprod.ge

end IsRealTree

-- Betweenness passes to a point between an intermediate point and the last endpoint.
theorem dist_add_dist_eq_trans' {x m p c : X} (hm : dist x m + dist m p = dist x p)
    (hp : dist x p + dist p c = dist x c) : dist m p + dist p c = dist m c := by
  have h1 := dist_triangle m p c
  have h2 := dist_triangle x m c
  linarith

namespace IsRealTree

variable {H : Type*} [Group H] [MulAction H X] [IsIsometricSMul H X]

-- **Points on a segment.** In a real tree, two points between `x` and `y` are at distance the
-- difference of their distances to `x`.
theorem dist_eq_of_between_of_between (hT : IsRealTree X) {x y p c : X}
    (hp : dist x p + dist p y = dist x y) (hc : dist x c + dist c y = dist x y)
    (hpc : dist x p ≤ dist x c) : dist x p + dist p c = dist x c := by
  obtain ⟨q, hq, hqc⟩ := hT.1.exists_between x c dist_nonneg hpc
  have hqy : dist x q + dist q y = dist x y := dist_add_dist_eq_trans hqc hc
  have : q = p := eq_of_dist_add_dist_eq hT.2 hqy hp (by rw [hq])
  rw [← this]
  exact hqc

-- **Axis points of isometries without fixed points.** Let `g` act on a real tree without fixed
-- point and let `x` be a point. With `a = d(x, g x)` and `e = d(x, g² x) - a`, we have `e > 0` and
-- there is a point `p` between `x` and `g x` with `d(p, g p) = e` and `d(p, g² p) = 2 e`.
theorem exists_axis_point (hT : IsRealTree X) {g : H} (hg : ∀ y : X, g • y ≠ y) (x : X) :
    0 < dist x ((g ^ 2) • x) - dist x (g • x) ∧ ∃ p : X,
      dist p (g • p) = dist x ((g ^ 2) • x) - dist x (g • x) ∧
      dist p ((g ^ 2) • p) = 2 * (dist x ((g ^ 2) • x) - dist x (g • x)) ∧
      dist x p + dist p (g • x) = dist x (g • x) := by
  have hg2 : ∀ y : X, (g ^ 2) • y = g • g • y := fun y => by rw [pow_two, mul_smul]
  have he : 0 < dist x ((g ^ 2) • x) - dist x (g • x) := by
    by_contra hcon
    obtain ⟨m, hm⟩ := hT.exists_smul_eq_of_dist_sq_le g x (by linarith)
    exact hg m hm
  refine ⟨he, ?_⟩
  set a := dist x (g • x) with ha
  set e := dist x ((g ^ 2) • x) - a with he'
  rw [hg2] at he'
  -- the median of `x`, `g x`, `g² x`
  obtain ⟨c, hcprod, hcx, hcgg, hcmid⟩ := hT.2.exists_median hT.1 (g • x) x (g • g • x)
  have hprod : gromovProduct (g • x) x (g • g • x) = (a - e) / 2 := by
    rw [gromovProduct_eq, dist_smul, dist_comm (g • x) x]
    rw [he']
    ring
  rw [hprod] at hcprod
  -- `p = g⁻¹ c`
  set p := g⁻¹ • c with hp
  have hgp : g • p = c := smul_inv_smul g c
  -- `p` lies between `x` and `g x` at distance `(a - e) / 2` from `x`
  have hpx : dist x p = (a - e) / 2 := by
    rw [← dist_smul g, hgp, hcprod]
  have hpbet : dist x p + dist p (g • x) = a := by
    have h1 : dist (g • x) c = dist x p := by rw [← hgp, dist_smul]
    have h2 : dist c (g • g • x) = dist p (g • x) := by rw [← hgp, dist_smul]
    have h3 : dist (g • x) (g • g • x) = a := by rw [dist_smul]
    rw [h1, h2, h3] at hcgg
    exact hcgg
  have hgxx : dist (g • x) x = a := by rw [dist_comm]
  have hxc : dist x c = (a + e) / 2 := by
    rw [hgxx, hcprod, dist_comm c x] at hcx
    linarith
  have hcbet : dist x c + dist c (g • x) = a := by
    rw [hgxx, dist_comm c x, dist_comm (g • x) c] at hcx
    linarith
  have hpc := hT.dist_eq_of_between_of_between hpbet hcbet (by rw [hpx, hxc]; linarith)
  have hdpc : dist p c = e := by rw [hpx, hxc] at hpc; linarith
  -- `g c` lies between `g x` and `g² x`
  have hgc1 : dist (g • x) (g • c) = (a + e) / 2 := by rw [dist_smul, hxc]
  have hgc2 : dist (g • x) (g • c) + dist (g • c) (g • g • x) = a := by
    rw [dist_smul, dist_smul, dist_comm x c, dist_comm c (g • x)]
    linarith
  have hgx2 : dist (g • x) (g • g • x) = a := by rw [dist_smul]
  -- `c` lies between `g x` and `g c`
  have hcgc := hT.dist_eq_of_between_of_between (x := g • x) (y := g • g • x) (p := c)
    (c := g • c) hcgg (by rw [hgx2]; exact hgc2)
    (by rw [hcprod, hgc1]; linarith)
  have hdcgc : dist c (g • c) = e := by rw [hcprod, hgc1] at hcgc; linarith
  -- `c` lies between `p` and `g² x`, and `g c` between `c` and `g² x`
  have e1 : dist p c + dist c (g • g • x) = dist p (g • g • x) :=
    dist_add_dist_eq_trans' hpc hcmid
  have e2 : dist c (g • c) + dist (g • c) (g • g • x) = dist c (g • g • x) :=
    dist_add_dist_eq_trans' hcgc (by rw [hgx2]; exact hgc2)
  have e3 : dist p (g • c) = dist p c + dist c (g • c) := by
    have t1 := dist_triangle p c (g • c)
    have t2 := dist_triangle p (g • c) (g • g • x)
    linarith
  refine ⟨p, ?_, ?_, hpbet⟩
  · rw [hgp, hdpc]
  · rw [hg2, hgp, e3, hdpc, hdcgc]
    ring

-- `distance_across_overlap` is a local copy of the private `dist_eq_of_concat` in RealTree.
private theorem distance_across_overlap (h : IsDeltaHyperbolic X 0) {u p q c : X}
    (hu : gromovProduct p u q = 0) (hc : gromovProduct q p c = 0) (hp : 0 < dist p q) :
    dist u c = dist u p + dist p q + dist q c := by
  have hcross := h.four_point p u c q
  rw [hu, sub_zero, min_le_iff] at hcross
  rw [gromovProduct_eq, dist_comm q p] at hc
  rcases hcross with huc | hcq
  · have hnonneg := gromovProduct_nonneg p u c
    rw [gromovProduct_eq, dist_comm p u] at huc hnonneg
    linarith
  · rw [gromovProduct_eq, dist_comm c q] at hcq
    linarith

-- **Orbits along an axis.** If `d(p, g p) = e > 0` and `d(p, g² p) = 2 e` for an isometry `g`
-- of a real tree, then `d(p, gⁿ p) = n e` for every `n`.
theorem dist_pow_smul_of_axis (hT : IsRealTree X) {g : H} {p : X} {e : ℝ} (he : 0 < e)
    (h1 : dist p (g • p) = e) (h2 : dist p ((g ^ 2) • p) = 2 * e) :
    ∀ n : ℕ, dist p ((g ^ n) • p) = n * e := by
  have gp : ∀ (n : ℕ) (y : X), (g ^ (n + 1)) • y = (g ^ n) • g • y := fun n y => by
    rw [pow_succ, mul_smul]
  -- consecutive orbit points are at distance `e`, and each is between its neighbours
  have hcons : ∀ n : ℕ, dist ((g ^ n) • p) ((g ^ (n + 1)) • p) = e := fun n => by
    rw [gp, dist_smul, h1]
  have hmid : ∀ n : ℕ, gromovProduct ((g ^ (n + 1)) • p) ((g ^ n) • p) ((g ^ (n + 2)) • p) = 0 :=
    fun n => by
      have e1 : (g ^ (n + 1)) • p = (g ^ n) • g • p := gp n p
      have e2 : (g ^ (n + 2)) • p = (g ^ n) • (g ^ 2) • p := by rw [pow_add, mul_smul]
      rw [e1, e2]
      simp only [gromovProduct_eq, dist_smul]
      have a1 : dist (g • p) p = e := by rw [dist_comm, h1]
      have a2 : dist (g • p) ((g ^ 2) • p) = e := by rw [pow_two, mul_smul, dist_smul, h1]
      rw [a1, a2, h2]
      ring
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n, ih with
    | 0, _ => simp
    | 1, _ => simp [h1]
    | m + 2, ih =>
      have hm := ih m (by omega)
      have hm1 := ih (m + 1) (by omega)
      have hcat := distance_across_overlap hT.2 (u := p) (p := (g ^ m) • p)
        (q := (g ^ (m + 1)) • p) (c := (g ^ (m + 2)) • p)
        (by
          rw [gromovProduct_eq, dist_comm ((g ^ m) • p) p, hm, hcons m, hm1]
          push_cast
          ring)
        (hmid m) (by rw [hcons m]; exact he)
      rw [hcat, hm, hcons m]
      have : dist ((g ^ (m + 1)) • p) ((g ^ (m + 2)) • p) = e := hcons (m + 1)
      rw [this]
      push_cast
      ring

-- **Translation length.** An isometry `g` of a real tree without fixed point has a translation
-- length `ℓ > 0`: some point `p` has `d(p, gⁿ p) = n ℓ` for all `n`, every point is moved by at
-- least `ℓ`, and `d(y, g² y) = d(y, g y) + ℓ` for every point `y`.
theorem exists_translationLength (hT : IsRealTree X) {g : H} (hg : ∀ y : X, g • y ≠ y)
    [Nonempty X] : ∃ ℓ : ℝ, 0 < ℓ ∧ (∃ p : X, ∀ n : ℕ, dist p ((g ^ n) • p) = n * ℓ) ∧
      (∀ y : X, ℓ ≤ dist y (g • y)) ∧
      ∀ y : X, dist y ((g ^ 2) • y) = dist y (g • y) + ℓ := by
  obtain ⟨x⟩ := ‹Nonempty X›
  -- the excess at a point and an axis point for it
  have axis : ∀ y : X, ∃ p : X, ∀ n : ℕ, dist p ((g ^ n) • p) =
      n * (dist y ((g ^ 2) • y) - dist y (g • y)) := fun y => by
    obtain ⟨he, p, h1, h2, -⟩ := hT.exists_axis_point hg y
    exact ⟨p, hT.dist_pow_smul_of_axis he h1 h2⟩
  have hpos : ∀ y : X, 0 < dist y ((g ^ 2) • y) - dist y (g • y) := fun y =>
    (hT.exists_axis_point hg y).1
  -- the excess does not depend on the point
  have hconst : ∀ y : X, dist y ((g ^ 2) • y) - dist y (g • y) =
      dist x ((g ^ 2) • x) - dist x (g • x) := by
    intro y
    obtain ⟨p, hp⟩ := axis x
    obtain ⟨q, hq⟩ := axis y
    set e := dist x ((g ^ 2) • x) - dist x (g • x)
    set f := dist y ((g ^ 2) • y) - dist y (g • y)
    have bound : ∀ n : ℕ, |(n : ℝ) * e - n * f| ≤ 2 * dist p q := by
      intro n
      rw [← hp n, ← hq n, abs_le]
      have t1 := dist_triangle4 p q ((g ^ n) • q) ((g ^ n) • p)
      have t2 := dist_triangle4 q p ((g ^ n) • p) ((g ^ n) • q)
      have s1 : dist ((g ^ n) • q) ((g ^ n) • p) = dist p q := by rw [dist_smul, dist_comm]
      have s2 : dist ((g ^ n) • p) ((g ^ n) • q) = dist p q := by rw [dist_smul]
      have s3 : dist q p = dist p q := dist_comm q p
      constructor <;> linarith
    by_contra hne
    have hd : 0 < |e - f| := abs_pos.2 (sub_ne_zero.2 (Ne.symm hne))
    obtain ⟨n, hn⟩ := exists_nat_gt (2 * dist p q / |e - f|)
    have := bound n
    rw [← mul_sub, abs_mul, Nat.abs_cast] at this
    rw [div_lt_iff₀ hd] at hn
    linarith
  refine ⟨dist x ((g ^ 2) • x) - dist x (g • x), hpos x, axis x, fun y => ?_, fun y => ?_⟩
  · rw [← hconst y]
    have := dist_triangle y (g • y) ((g ^ 2) • y)
    have h2 : dist (g • y) ((g ^ 2) • y) = dist y (g • y) := by
      rw [pow_two, mul_smul, dist_smul]
    linarith
  · linarith [hconst y]

-- **Segments of a real tree are convex.** If `y` and `z` lie between `a` and `b`, every point
-- between `y` and `z` lies between `a` and `b`.
theorem between_of_between_of_between (hT : IsRealTree X) {a b y z w : X}
    (hy : dist a y + dist y b = dist a b) (hz : dist a z + dist z b = dist a b)
    (hw : dist y w + dist w z = dist y z) : dist a w + dist w b = dist a b := by
  rcases le_total (dist a y) (dist a z) with h | h
  · have h1 := hT.dist_eq_of_between_of_between hy hz h
    have h2 : dist a w + dist w z = dist a z := by
      have := dist_triangle a w z
      have := dist_triangle a y w
      linarith
    exact dist_add_dist_eq_trans h2 hz
  · have h1 := hT.dist_eq_of_between_of_between hz hy h
    have h2 : dist a w + dist w y = dist a y := by
      have := dist_triangle a w y
      have := dist_triangle a z w
      rw [dist_comm z w] at *
      rw [dist_comm y w, dist_comm y z] at hw
      linarith
    exact dist_add_dist_eq_trans h2 hy

-- **The axis through a point.** The points between `g⁻ⁿ • p` and `gⁿ • p` for some `n`.
def axis (g : H) (p : X) : Set X :=
  {y | ∃ n : ℕ, dist ((g ^ n)⁻¹ • p) y + dist y ((g ^ n) • p) =
    dist ((g ^ n)⁻¹ • p) ((g ^ n) • p)}

section Axis

variable {g : H} {p : X} {ℓ : ℝ}

private theorem dist_inv_pow_smul_pow_smul (hp : ∀ n : ℕ, dist p ((g ^ n) • p) = n * ℓ) (m n : ℕ) :
    dist ((g ^ m)⁻¹ • p) ((g ^ n) • p) = (m + n) * ℓ := by
  rw [← dist_smul (g ^ m), smul_inv_smul, ← mul_smul, ← pow_add, hp]
  push_cast
  ring

private theorem dist_inv_pow_smul_inv_pow_smul (hp : ∀ n : ℕ, dist p
    ((g ^ n) • p) = n * ℓ) {m n : ℕ}
    (hmn : m ≤ n) : dist ((g ^ n)⁻¹ • p) ((g ^ m)⁻¹ • p) = (n - m) * ℓ := by
  rw [← dist_smul (g ^ n), smul_inv_smul]
  have : (g ^ n) • (g ^ m)⁻¹ • p = (g ^ (n - m)) • p := by
    rw [← mul_smul]
    congr 1
    rw [← Nat.sub_add_cancel hmn, pow_add, mul_assoc, mul_inv_cancel, mul_one,
      Nat.add_sub_cancel]
  rw [this, hp, Nat.cast_sub hmn]

private theorem dist_pow_smul_pow_smul (hp : ∀ n : ℕ, dist p ((g ^ n) • p) = n * ℓ) {m n : ℕ}
    (hmn : m ≤ n) : dist ((g ^ m) • p) ((g ^ n) • p) = (n - m) * ℓ := by
  have : (g ^ n) • p = (g ^ m) • (g ^ (n - m)) • p := by
    rw [← mul_smul, ← pow_add, Nat.add_sub_cancel' hmn]
  rw [this, dist_smul, hp, Nat.cast_sub hmn]

-- For an isometry of a real tree with `d(p, gⁿ p) = n ℓ` for all natural `n`, the segments `[g⁻ⁿ
-- p, gⁿ p]` are nested.
theorem mem_segment_of_le (hT : IsRealTree X) (hp : ∀ n : ℕ, dist p ((g ^ n) • p) = n * ℓ)
    {m n : ℕ} (hmn : m ≤ n) {y : X}
    (hy : dist ((g ^ m)⁻¹ • p) y + dist y ((g ^ m) • p) =
      dist ((g ^ m)⁻¹ • p) ((g ^ m) • p)) :
    dist ((g ^ n)⁻¹ • p) y + dist y ((g ^ n) • p) = dist ((g ^ n)⁻¹ • p) ((g ^ n) • p) := by
  refine hT.between_of_between_of_between ?_ ?_ hy
  · rw [dist_inv_pow_smul_inv_pow_smul hp hmn, dist_inv_pow_smul_pow_smul hp,
      dist_inv_pow_smul_pow_smul hp]
    ring
  · rw [dist_inv_pow_smul_pow_smul hp, dist_pow_smul_pow_smul hp hmn,
      dist_inv_pow_smul_pow_smul hp]
    ring

-- For an isometry of a real tree with `d(p, gⁿ p) = n ℓ` for all natural `n`, the axis through
-- `p` is convex.
theorem isConvexSubtree_axis (hT : IsRealTree X) (hp : ∀ n : ℕ, dist p ((g ^ n) • p) = n * ℓ) :
    IsConvexSubtree (axis g p) := by
  rintro y z w ⟨m, hm⟩ ⟨n, hn⟩ hw
  refine ⟨max m n, hT.between_of_between_of_between ?_ ?_ hw⟩
  · exact hT.mem_segment_of_le hp (le_max_left m n) hm
  · exact hT.mem_segment_of_le hp (le_max_right m n) hn

omit [IsIsometricSMul H X] in
-- Orbit points lie on the axis.
theorem pow_smul_mem_axis (n : ℕ) : (g ^ n) • p ∈ axis g p ∧ (g ^ n)⁻¹ • p ∈ axis g p :=
  ⟨⟨n, by rw [dist_self, add_zero]⟩, ⟨n, by rw [dist_self, zero_add]⟩⟩

omit [IsIsometricSMul H X] in
-- **Axes lie in invariant subtrees.** A convex set invariant under `g` and `g⁻¹` that contains
-- `p` contains the axis through `p`.
theorem axis_subset {C : Set X} (hC : IsConvexSubtree C)
    (hg : ∀ y ∈ C, g • y ∈ C) (hg' : ∀ y ∈ C, g⁻¹ • y ∈ C) (hpC : p ∈ C) : axis g p ⊆ C := by
  have h1 : ∀ n : ℕ, (g ^ n) • p ∈ C := by
    intro n
    induction n with
    | zero => simpa using hpC
    | succ n ih => rw [pow_succ', mul_smul]; exact hg _ ih
  have h2 : ∀ n : ℕ, (g ^ n)⁻¹ • p ∈ C := by
    intro n
    induction n with
    | zero => simpa using hpC
    | succ n ih => rw [pow_succ, mul_inv_rev, mul_smul]; exact hg' _ ih
  rintro y ⟨n, hn⟩
  exact hC (h2 n) (h1 n) hn

-- **Points of minimal displacement lie on the axis.** Let `ℓ > 0`, let `p` satisfy
-- `d(p, gⁿ p) = n ℓ` for all `n`, and let `q` satisfy `d(q, g q) = ℓ`. Then `q` lies on the axis
-- through `p`.
theorem mem_axis_of_dist_eq (hT : IsRealTree X) (hℓ : 0 < ℓ)
    (hp : ∀ n : ℕ, dist p ((g ^ n) • p) = n * ℓ) {q : X} (hq : dist q (g • q) = ℓ) :
    q ∈ axis g p := by
  obtain ⟨n, hn⟩ := exists_nat_gt ((2 * dist p q + ℓ) / ℓ)
  rw [div_lt_iff₀ hℓ] at hn
  set a := (g ^ n)⁻¹ • p with ha
  set b := (g ^ n) • p with hb
  have hab : dist a b = 2 * n * ℓ := by
    rw [dist_inv_pow_smul_pow_smul hp]; ring
  have hcomm : (g ^ n) * g = g * (g ^ n) := (Commute.self_pow g n).eq.symm
  have hap : dist a p = n * ℓ := by
    rw [ha, ← dist_smul (g ^ n), smul_inv_smul, hp]
  have hbp : dist p b = n * ℓ := hp n
  have haga : dist a (g • a) = ℓ := by
    rw [← dist_smul (g ^ n), ha, smul_inv_smul, ← mul_smul, ← mul_smul]
    have : g ^ n * g * (g ^ n)⁻¹ = g := by rw [hcomm, mul_assoc, mul_inv_cancel, mul_one]
    rw [this]
    simpa using hp 1
  have hbgb : dist b (g • b) = ℓ := by
    rw [hb, ← mul_smul, ← hcomm, mul_smul, dist_smul]
    simpa using hp 1
  -- the median of `q`, `a`, `b`
  obtain ⟨c, hqc, hcqa, hcqb, hcab⟩ := hT.2.exists_median hT.1 q a b
  have hs : dist q c ≤ dist q p := by
    rw [hqc, gromovProduct_eq]
    have t1 := dist_triangle q p a
    have t2 := dist_triangle q p b
    have hpab : dist a p + dist p b = dist a b := by rw [hap, hbp, hab]; ring
    rw [dist_comm p a] at t1
    linarith
  have hta : ℓ < dist a c := by
    have t := dist_triangle a q p
    have e1 : dist a c = dist q a - dist q c := by rw [dist_comm a c]; linarith
    rw [e1, dist_comm q a]
    rw [hap] at t
    linarith [dist_comm q p]
  have htb : ℓ < dist c b := by
    have t := dist_triangle p q b
    have e1 : dist c b = dist q b - dist q c := by linarith
    rw [e1]
    rw [hbp] at t
    linarith [dist_comm q p]
  -- images under `g`
  have hgagb : dist (g • a) (g • b) = 2 * n * ℓ := by rw [dist_smul, hab]
  have hagb : dist a (g • b) = (2 * n + 1) * ℓ := by
    have : g • b = (g ^ (n + 1)) • p := by rw [hb, ← mul_smul, pow_succ']
    rw [this, dist_inv_pow_smul_pow_smul hp]; push_cast; ring
  have i1 : dist a (g • a) + dist (g • a) (g • b) = dist a (g • b) := by
    rw [haga, hgagb, hagb]; ring
  have hgc : dist (g • a) (g • c) + dist (g • c) (g • b) = dist (g • a) (g • b) := by
    rw [dist_smul, dist_smul, dist_smul]; exact hcab
  have i2 : dist a (g • a) + dist (g • a) (g • c) = dist a (g • c) := by
    have t1 := dist_triangle a (g • a) (g • c)
    have t2 := dist_triangle a (g • c) (g • b)
    linarith
  have i4 : dist a (g • c) + dist (g • c) (g • b) = dist a (g • b) := by linarith
  have i3 : dist a b + dist b (g • b) = dist a (g • b) := by
    rw [hab, hbgb, hagb]; ring
  have hagc : dist a (g • c) = ℓ + dist a c := by rw [← i2, haga, dist_smul]
  have i5 : dist a (g • c) + dist (g • c) b = dist a b := by
    have := hT.dist_eq_of_between_of_between (x := a) (y := g • b) (p := g • c) (c := b) i4 i3
      (by rw [hagc]; linarith)
    exact this
  have i6 : dist a c + dist c (g • c) = dist a (g • c) :=
    hT.dist_eq_of_between_of_between (x := a) (y := b) (p := c) (c := g • c) hcab i5
      (by rw [hagc]; linarith)
  have hcgc : dist c (g • c) = ℓ := by linarith
  -- `c` lies between `q` and `g c`
  have i7 : gromovProduct c q (g • c) = 0 := by
    have hcb' : dist c (g • c) + dist (g • c) b = dist c b := dist_add_dist_eq_trans' i6 i5
    rw [gromovProduct_eq]
    have t1 := dist_triangle q c (g • c)
    have t2 := dist_triangle q (g • c) b
    rw [dist_comm c q]
    linarith
  -- `g c` lies between `c` and `g q`
  have i8 : gromovProduct (g • c) c (g • q) = 0 := by
    have hga_c : dist a (g • a) + dist (g • a) c = dist a c :=
      hT.dist_eq_of_between_of_between (x := a) (y := g • c) (p := g • a) (c := c) i2 i6
        (by rw [haga]; linarith)
    have hgac : dist (g • a) c + dist c (g • c) = dist (g • a) (g • c) :=
      dist_add_dist_eq_trans' hga_c i6
    have hm : dist (g • q) (g • c) + dist (g • c) (g • a) = dist (g • q) (g • a) := by
      rw [dist_smul, dist_smul, dist_smul]; exact hcqa
    rw [gromovProduct_eq]
    have t2 := dist_triangle (g • q) c (g • a)
    have t3 := dist_triangle (g • q) (g • c) c
    have c1 := dist_comm c (g • q)
    have c2 := dist_comm c (g • a)
    have c3 := dist_comm (g • c) c
    have c4 := dist_comm (g • c) (g • q)
    have c5 := dist_comm (g • c) (g • a)
    linarith
  have hcat := distance_across_overlap hT.2 (u := q) (p := c) (q := g • c) (c := g • q) i7 i8
    (by rw [hcgc]; exact hℓ)
  rw [hq, hcgc, dist_smul, dist_comm c q] at hcat
  have hs0 : dist q c = 0 := by linarith
  rw [dist_eq_zero.1 hs0]
  exact ⟨n, hcab⟩

-- **The minimal invariant subtree.** Let a group act by isometries on a real tree with an
-- element fixing no point. The intersection of all nonempty convex invariant subsets is nonempty,
-- convex and invariant; it is therefore the smallest nonempty convex invariant subset.
theorem exists_minimal_subtree (hT : IsRealTree X) [Nonempty X] {g₀ : H}
    (hg₀ : ∀ y : X, g₀ • y ≠ y) :
    let C₀ := ⋂₀ {C : Set X | C.Nonempty ∧ IsConvexSubtree C ∧ ∀ h : H, ∀ y ∈ C, h • y ∈ C}
    C₀.Nonempty ∧ IsConvexSubtree C₀ ∧ (∀ h : H, ∀ y ∈ C₀, h • y ∈ C₀) := by
  intro C₀
  obtain ⟨ℓ, hℓ, ⟨p, hp⟩, hmin, hsq⟩ := hT.exists_translationLength hg₀
  refine ⟨⟨p, ?_⟩, ?_, ?_⟩
  · rintro C ⟨⟨y, hy⟩, hcv, hinv⟩
    obtain ⟨he, q, hq1, hq2, hq3⟩ := hT.exists_axis_point hg₀ y
    have hqC : q ∈ C := hcv hy (hinv g₀ y hy) hq3
    have hexc : dist y ((g₀ ^ 2) • y) - dist y (g₀ • y) = ℓ := by linarith [hsq y]
    rw [hexc] at hq1 hq2
    have hqax := hT.dist_pow_smul_of_axis hℓ hq1 hq2
    have hpax : p ∈ axis g₀ q :=
      hT.mem_axis_of_dist_eq hℓ hqax (by simpa using hp 1)
    exact axis_subset hcv (hinv g₀) (hinv g₀⁻¹) hqC hpax
  · intro y z w hy hz hw C hC
    exact hC.2.1 (hy C hC) (hz C hC) hw
  · intro h y hy C hC
    exact hC.2.2 h y (hy C hC)

end Axis

-- In an isometric action on a real tree, if `g` fixes two distinct points `f`, `u` of the
-- segment from `f` to `e` but moves `e`, then `f`, `e`, `g • e` span a nondegenerate tripod.
theorem exists_tripod_of_smul_ne (hT : IsRealTree X) {f u e : X}
    (hfe : dist f u + dist u e = dist f e) (hfu : 0 < dist f u) {g : H}
    (hgf : g • f = f) (hgu : g • u = u) (hne : g • e ≠ e) :
    ∃ m : X, gromovProduct m f e = 0 ∧ gromovProduct m e (g • e) = 0 ∧
      gromovProduct m f (g • e) = 0 ∧ 0 < dist m f ∧ 0 < dist m e ∧ 0 < dist m (g • e) := by
  have h0 := hT.2
  have hfge : dist f u + dist u (g • e) = dist f (g • e) := by
    rw [← hgf, ← hgu, dist_smul, dist_smul, dist_smul]
    exact hfe
  have hd : dist f (g • e) = dist f e := by rw [← hgf, dist_smul, hgf]
  obtain ⟨m, hm, hm1, hm2, hm3⟩ := hT.2.exists_median hT.1 f e (g • e)
  have hum : dist f u ≤ dist f m := by
    rw [hm]
    have h4 := h0.four_point f e u (g • e)
    rw [gromovProduct_comm f e u, gromovProduct_eq_of_dist_add_dist_eq hfe,
      gromovProduct_eq_of_dist_add_dist_eq hfge, min_self, sub_zero] at h4
    exact h4
  have hfm : 0 < dist m f := by rw [dist_comm]; linarith
  have hme : 0 < dist m e := by
    by_contra h'
    push Not at h'
    have hme0 : m = e := dist_le_zero.1 h'
    rw [hme0] at hm2
    have : dist e (g • e) = 0 := by linarith
    exact hne (dist_eq_zero.1 this).symm
  have hmge : 0 < dist m (g • e) := by
    by_contra h'
    push Not at h'
    have hme0 : m = g • e := dist_le_zero.1 h'
    rw [hme0] at hm1
    have : dist (g • e) e = 0 := by linarith
    exact hne (dist_eq_zero.1 this)
  have g1 : gromovProduct m f e = 0 := by
    rw [gromovProduct_eq, dist_comm m f]; linarith
  have g2 : gromovProduct m e (g • e) = 0 := by
    rw [gromovProduct_eq, dist_comm m e]; linarith
  have g3 : gromovProduct m f (g • e) = 0 := by
    rw [gromovProduct_eq, dist_comm m f]; linarith
  exact ⟨m, g1, g2, g3, hfm, hme, hmge⟩

end IsRealTree

end Metric
