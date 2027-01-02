/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Abel
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Topology.MetricSpace.Pseudo.Constructions
import Mathlib.Topology.MetricSpace.Pseudo.Pi
import Mathlib.Tactic.Ring
import Mathlib.Topology.MetricSpace.Bounded

/-!
# A grid linking invariant for a loop and a band

Use the difference of points on the loop and the band as a map to punctured four-space.
The cochain on four samples tests height at the first sample and takes successive differences
of three sign tests along the three edges. Its coboundary vanishes wherever one coordinate
has fixed sign. Triangulating only the parameter prisms therefore suffices: there is no need
to approximate either image by chains in an ambient lattice.
-/

@[expose] public noncomputable section

namespace MathlibExt.Geometry.InscribedRectangles.Linking

open Set Finset Filter Metric

/-- Three spatial coordinates followed by a height. -/
abbrev Space := Fin 4 → ℝ

/-- Indicator of a negative coordinate, with ties assigned to the nonnegative side. -/
def cut (v : Space) (i : Fin 4) : ℤ := if v i < 0 then 1 else 0

/-- The integer three-cochain for crossings of the negative height ray. -/
def crossing (a b c d : Space) : ℤ :=
  cut a 3 * (cut b 0 - cut a 0) * (cut c 1 - cut b 1) * (cut d 2 - cut c 2)

variable {A : Type}

/-- Integer functions on ordered pairs of vertices. -/
abbrev C₁ (X : Type) := X → X → ℤ

/-- Integer functions on ordered triples of vertices. -/
abbrev C₂ (X : Type) := X → X → X → ℤ

/-- Integer functions on ordered quadruples of vertices. -/
abbrev C₃ (X : Type) := X → X → X → X → ℤ

private def d₁ (u : C₁ A) (a b c : A) : ℤ := u b c - u a c + u a b

private def d₂ (u : C₂ A) (a b c d : A) : ℤ := u b c d - u a c d + u a b d - u a b c

private def d₃ (u : C₃ A) (a b c d e : A) : ℤ :=
  u b c d e - u a c d e + u a b d e - u a b c e + u a b c d

/-- Pull the crossing cochain back to an arbitrary set of vertices. -/
def pull (f : A → Space) : C₃ A := fun a b c d ↦ crossing (f a) (f b) (f c) (f d)

/-- Sum over the three oriented tetrahedra of each triangular prism on `[0,n]`. -/
def sweep₃ (n : ℕ) (u : C₃ (ℕ × A)) : C₂ A := fun a b c ↦
  ∑ i ∈ range n, (u (i, a) (i+1, a) (i+1, b) (i+1, c) -
    u (i, a) (i, b) (i+1, b) (i+1, c) + u (i, a) (i, b) (i, c) (i+1, c))

/-- Sum over the two oriented triangles of each square on `[0,n]`. -/
def sweep₂ (n : ℕ) (u : C₂ (ℕ × A)) : C₁ A := fun a b ↦
  ∑ i ∈ range n, (u (i, a) (i+1, a) (i+1, b) - u (i, a) (i, b) (i+1, b))

private def sweep₁ (n : ℕ) (u : C₁ (ℕ × A)) (a : A) : ℤ :=
  ∑ i ∈ range n, u (i, a) (i+1, a)

private def edge (i : ℕ) : Set ℕ := {i, i+1}

private def Fixed (f : A → Space) (S : Set A) : Prop :=
  ∃ t, ∀ a ∈ S, ∀ b ∈ S, cut (f a) t = cut (f b) t

private lemma closed {f : A → Space} {S : Set A} (h : Fixed f S)
    {a b c d e : A} (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (hd : d ∈ S) (he : e ∈ S) :
    d₃ (pull f) a b c d e = 0 := by
  rw [show d₃ (pull f) a b c d e = (cut (f b) 3 - cut (f a) 3) *
    (cut (f c) 0 - cut (f b) 0) * (cut (f d) 1 - cut (f c) 1) *
    (cut (f e) 2 - cut (f d) 2) by unfold d₃ pull crossing; ring]
  obtain ⟨i, hi⟩ := h
  have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  rcases this with rfl | rfl | rfl | rfl
  · rw [hi c hc b hb, sub_self, mul_zero, zero_mul, zero_mul]
  · rw [hi d hd c hc, sub_self, mul_zero, zero_mul]
  · rw [hi e he d hd, sub_self, mul_zero]
  · rw [hi b hb a ha, sub_self, zero_mul, zero_mul, zero_mul]

private lemma sweep₃_boundary (f : ℕ × A → Space) (n : ℕ) (S : Set A)
    (h : ∀ i < n, Fixed f (edge i ×ˢ S))
    ⦃a b c d : A⦄ (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (hd : d ∈ S) :
    d₂ (sweep₃ n (pull f)) a b c d =
      crossing (f (n, a)) (f (n, b)) (f (n, c)) (f (n, d)) -
      crossing (f (0, a)) (f (0, b)) (f (0, c)) (f (0, d)) := by
  let g := fun i ↦ pull f (i,a) (i,b) (i,c) (i,d)
  change _ = g n - g 0
  rw [← sum_range_sub g n]
  simp only [d₂, sweep₃, ← sum_sub_distrib, ← sum_add_distrib]
  apply sum_congr rfl
  intro i hi
  have hs := h i (mem_range.mp hi)
  have lo : ∀ {x}, x ∈ S → (i, x) ∈ edge i ×ˢ S := fun hx ↦ ⟨by simp [edge], hx⟩
  have up : ∀ {x}, x ∈ S → (i+1, x) ∈ edge i ×ˢ S := fun hx ↦ ⟨by simp [edge], hx⟩
  have h₀ := closed hs (lo ha) (up ha) (up hb) (up hc) (up hd)
  have h₁ := closed hs (lo ha) (lo hb) (up hb) (up hc) (up hd)
  have h₂ := closed hs (lo ha) (lo hb) (lo hc) (up hc) (up hd)
  have h₃ := closed hs (lo ha) (lo hb) (lo hc) (lo hd) (up hd)
  unfold d₃ at h₀ h₁ h₂ h₃
  dsimp only [g]
  linear_combination -h₀ + h₁ - h₂ + h₃

private lemma sweep₂_boundary (u : C₂ (ℕ × A)) (n : ℕ) (a b c : A) :
    d₁ (sweep₂ n u) a b c = u (n,a) (n,b) (n,c) - u (0,a) (0,b) (0,c) -
      sweep₃ n (d₂ u) a b c := by
  rw [← sum_range_sub (fun i ↦ u (i,a) (i,b) (i,c)) n]
  simp only [d₁, sweep₂, sweep₃, ← sum_sub_distrib, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  unfold d₂
  abel

private lemma sweep₁_boundary (u : C₁ (ℕ × A)) (n : ℕ) (a b : A) :
    sweep₁ n u b - sweep₁ n u a = u (n,a) (n,b) - u (0,a) (0,b) - sweep₂ n (d₁ u) a b := by
  rw [← sum_range_sub (fun i ↦ u (i,a) (i,b)) n]
  simp only [sweep₁, sweep₂, ← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  unfold d₁
  abel

private lemma band_boundary (f : ℕ × ℕ × A → Space) (n m : ℕ) (S : Set A)
    (h : ∀ i < n, ∀ j < m + m, Fixed f (edge i ×ˢ edge j ×ˢ S))
    (hbase : ∀ j, ∀ x ∈ S, 0 ≤ f (0, j, x) 3)
    (hside : ∀ i, ∀ x ∈ S, f (i, m + m, x) = f (i, 0, x))
    (htop : ∀ j, ∀ x ∈ S, f (n, m + j, x) = f (n, j, x))
    ⦃a b c : A⦄ (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) :
    2 ∣ d₁ (sweep₂ (m+m) (sweep₃ n (pull f))) a b c := by
  rw [sweep₂_boundary]
  have hs : sweep₃ n (pull f) (m+m,a) (m+m,b) (m+m,c) =
      sweep₃ n (pull f) (0,a) (0,b) (0,c) := by
    simp only [sweep₃, pull, hside _ _ ha, hside _ _ hb, hside _ _ hc]
  rw [hs, sub_self, zero_sub, dvd_neg]
  -- The height gate kills the near face. The far face traverses the core twice.
  have ht : sweep₃ (m+m) (d₂ (sweep₃ n (pull f))) a b c =
      sweep₃ (m+m) (pull (fun p ↦ f (n,p))) a b c := by
    apply sum_congr rfl
    intro j hj
    have hh := sweep₃_boundary f n (edge j ×ˢ S) (fun i hi ↦ h i hi j (mem_range.mp hj))
    have lo : ∀ {x}, x ∈ S → (j, x) ∈ edge j ×ˢ S := fun hx ↦ ⟨by simp [edge], hx⟩
    have up : ∀ {x}, x ∈ S → (j+1, x) ∈ edge j ×ˢ S := fun hx ↦ ⟨by simp [edge], hx⟩
    rw [hh (lo ha) (up ha) (up hb) (up hc), hh (lo ha) (lo hb) (up hb) (up hc),
      hh (lo ha) (lo hb) (lo hc) (up hc)]
    have hz : cut (f (0,j,a)) 3 = 0 := ite_eq_right (not_lt.mpr (hbase j a ha))
    simp only [pull, crossing, hz, zero_mul, sub_zero]
  rw [ht]
  unfold sweep₃
  rw [sum_range_add]
  simp only [Nat.add_assoc, pull, htop _ _ ha, htop _ _ hb, htop _ _ hc]
  rw [← two_mul]
  exact dvd_mul_right _ _

private abbrev Grid := ℕ × ℕ × ℕ × ℕ

private def gridLink (f : Grid → Space) (n m l t : ℕ) : ℤ :=
  sweep₁ l (sweep₂ (m+m) (sweep₃ n (pull f))) t

private lemma prism_invariant (f : Grid → Space) (n m l r : ℕ)
    (h : ∀ i < n, ∀ j < m + m, ∀ k < l, ∀ t < r,
      Fixed f (edge i ×ˢ edge j ×ˢ edge k ×ˢ edge t))
    (hbase : ∀ j k t, 0 ≤ f (0, j, k, t) 3)
    (hside : ∀ i k t, f (i, m + m, k, t) = f (i, 0, k, t))
    (htop : ∀ j k t, f (n, m + j, k, t) = f (n, j, k, t))
    (hloop : ∀ i j t, f (i, j, l, t) = f (i, j, 0, t)) :
    (gridLink f n m l r : ZMod 2) = gridLink f n m l 0 := by
  rw [← sub_eq_zero, ← Int.cast_sub, ZMod.intCast_zmod_eq_zero_iff_dvd,
    ← sum_range_sub (gridLink f n m l) r]
  apply dvd_sum
  intro t ht
  let v := sweep₂ (m+m) (sweep₃ n (pull f))
  have hs : v (l,t) (l,t+1) = v (0,t) (0,t+1) := by
    simp only [v, sweep₂, sweep₃, pull, hloop]
  change 2 ∣ sweep₁ l v (t+1) - sweep₁ l v t
  rw [sweep₁_boundary, hs, sub_self, zero_sub, dvd_neg]
  apply dvd_sum
  intro k hk
  have hb := band_boundary f n m (edge k ×ˢ edge t)
    (fun i hi j hj ↦ h i hi j hj k (mem_range.mp hk) t (mem_range.mp ht))
    (fun j x _ ↦ hbase j x.1 x.2) (fun i x _ ↦ hside i x.1 x.2)
    (fun j x _ ↦ htop j x.1 x.2)
  apply dvd_sub <;> apply hb <;> simp [edge]

/-- Parameter order: band depth, band angle, loop angle, time. -/
abbrev Parameters := ℝ × ℝ × ℝ × ℝ

/-- Unit cube of simultaneous parameters. -/
def box : Set Parameters := Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1

private def sample (n : ℕ) (p : Grid) : Parameters :=
  (p.1 / (n : ℝ), p.2.1 / ((n+n : ℕ) : ℝ), p.2.2.1 / (n : ℝ), p.2.2.2 / (n : ℝ))

/-- If `i < n` and `j` is either endpoint of edge `i`, then `j / n` lies in the unit interval. -/
private lemma sample_mem {i j n : ℕ} (hi : i < n) (hj : j ∈ edge i) :
    (j : ℝ) / n ∈ Set.Icc (0 : ℝ) 1 := by
  have h : j ≤ n := by rcases (show j = i ∨ j = i+1 from hj) with rfl | rfl <;> omega
  exact ⟨div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _),
    div_le_one_of_le₀ (Nat.cast_le.mpr h) (Nat.cast_nonneg _)⟩

/-- Adjacent sample indices have distance at most `1/n` after rescaling by `n`. -/
theorem sample_near {i j n : ℕ} (hj : j = i ∨ j = i + 1) :
    dist ((j : ℝ) / n) ((i : ℝ) / n) ≤ 1 / (n : ℝ) := by
  have h : 0 ≤ 1 / (n : ℝ) := div_nonneg zero_le_one (Nat.cast_nonneg _)
  rcases (show j = i ∨ j = i + 1 from hj) with rfl | rfl
  · rwa [dist_self]
  · rw [Real.dist_eq, Nat.cast_add, Nat.cast_one, add_div, add_sub_cancel_left, abs_of_nonneg h]

private lemma fine_grid (F : Parameters → Space) (hF : ContinuousOn F box)
    (hne : ∀ p ∈ box, F p ≠ 0) :
    ∀ᶠ n : ℕ in atTop, ∀ i < n, ∀ j < n+n, ∀ k < n, ∀ t < n,
      Fixed (F ∘ sample n) (edge i ×ˢ edge j ×ˢ edge k ×ˢ edge t) := by
  have hc : IsCompact box := isCompact_Icc.prod
    (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc))
  -- Work in the parameter box: each point has a neighborhood with one constant cut.
  choose a ha using fun p hp ↦ Function.ne_iff.mp (hne p hp)
  let U := fun p hp ↦ {q | cut (F q) (a p hp) = cut (F p) (a p hp)}
  have hu : ∀ p hp, U p hp ∈ nhdsWithin p box := by
    intro p hp
    have h := tendsto_pi_nhds.mp (hF p hp) (a p hp)
    rcases (show F p (a p hp) ≠ 0 from ha p hp).lt_or_gt with hs | hs
    · exact (h.eventually_lt_const hs).mono fun q hq ↦ by simp [cut, hs, hq]
    · exact (h.eventually_const_lt hs).mono fun q hq ↦ by simp [cut, hs.not_gt, hq.not_gt]
  -- Take a Lebesgue number of the form `1 / N` for closed balls, matching the grid bound.
  obtain ⟨N, hN, cover⟩ :=
    uniformity_basis_dist_le_inv_nat_pos.lebesgue_number_lemma_nhdsWithin' hc hu
  filter_upwards [eventually_ge_atTop N] with n hn i hi j hj k hk t ht
  have mem : MapsTo (sample n) (edge i ×ˢ edge j ×ˢ edge k ×ˢ edge t) box :=
    fun _ h ↦ ⟨sample_mem hi h.1, sample_mem hj h.2.1, sample_mem hk h.2.2.1,
      sample_mem ht h.2.2.2⟩
  obtain ⟨p, hp⟩ := cover _ (mem (x := (i,j,k,t)) (by simp [edge]))
  have near {u v m : ℕ} (hv : v ∈ edge u) (hm : N ≤ m) :
      dist ((v : ℝ) / m) ((u : ℝ) / m) ≤ 1 / (N : ℝ) :=
    (sample_near hv).trans (one_div_le_one_div_of_le (Nat.cast_pos.mpr hN) (Nat.cast_le.mpr hm))
  have he : MapsTo (sample n) (edge i ×ˢ edge j ×ˢ edge k ×ˢ edge t) (U p p.2) := by
    intro x hx
    refine hp ⟨?_, mem hx⟩
    change dist (sample n x) (sample n (i,j,k,t)) ≤ 1 / (N : ℝ)
    simp only [sample, Prod.dist_eq, max_le_iff]
    exact ⟨near hx.1 hn, near hx.2.1 (hn.trans (Nat.le_add_right n n)),
      near hx.2.2.1 hn, near hx.2.2.2 hn⟩
  exact ⟨a p p.2, fun _ hx _ hy ↦ (he hx).trans (he hy).symm⟩

/-- The mod-two crossing sum on a grid of `n` depth, `2n` band angle and `n` loop angle
intervals, for a difference map in that order. -/
def link (n : ℕ) (D : ℝ × ℝ × ℝ → Space) : ZMod 2 :=
  Int.cast (∑ k ∈ range n, sweep₂ (n+n) (sweep₃ n (pull (fun p : ℕ × ℕ × ℕ ↦
    D (p.1 / (n : ℝ), p.2.1 / ((n+n : ℕ) : ℝ), p.2.2 / (n : ℝ))))) k (k+1))

/-- For a continuous nonzero difference on the unit cube, the endpoint linking sums agree
on every sufficiently fine grid if both angles close, the far band edge repeats after half
a turn, and the loop is no lower than the near band edge. The seam identities and near-edge
inequality are imposed for all real parameters. -/
private theorem eventually_link_eq (F : Parameters → Space) (hF : ContinuousOn F box)
    (hne : ∀ p ∈ box, F p ≠ 0)
    (hbase : ∀ b a t, 0 ≤ F (0, b, a, t) 3)
    (hside : ∀ u a t, F (u, 1, a, t) = F (u, 0, a, t))
    (htop : ∀ b a t, F (1, 1 / 2 + b, a, t) = F (1, b, a, t))
    (hloop : ∀ u b t, F (u, b, 1, t) = F (u, b, 0, t)) :
    ∀ᶠ n : ℕ in atTop, link n (fun p ↦ F (p.1,p.2.1,p.2.2,1)) =
      link n (fun p ↦ F (p.1,p.2.1,p.2.2,0)) := by
  filter_upwards [fine_grid F hF hne, eventually_gt_atTop 0] with n hn hn'
  have hn0 : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn').ne'
  have hn2 : ((n+n : ℕ) : ℝ) ≠ 0 := (Nat.cast_pos.mpr (show 0 < n+n by omega)).ne'
  have half (j : ℕ) : ((n+j : ℕ) : ℝ) / ((n+n : ℕ) : ℝ) =
      1/2 + (j : ℝ) / ((n+n : ℕ) : ℝ) := by
    rw [Nat.cast_add, add_div, show (n : ℝ) / ((n+n : ℕ) : ℝ) = 1/2 by
      rw [div_eq_div_iff hn2 (by norm_num), Nat.cast_add]; ring]
  have he := prism_invariant (F ∘ sample n) n n n n hn
    (by intro j k t; simp only [Function.comp_apply, sample, Nat.cast_zero, zero_div];
        exact hbase _ _ _)
    (by intro i k t; simp only [Function.comp_apply, sample, div_self hn2, Nat.cast_zero,
          zero_div, hside])
    (by intro j k t; simp only [Function.comp_apply, sample, div_self hn0, half, htop])
    (by intro i j t; simp only [Function.comp_apply, sample, div_self hn0, Nat.cast_zero,
          zero_div, hloop])
  have hs (t : ℕ) : (gridLink (F ∘ sample n) n n n t : ZMod 2) =
      link n (fun p ↦ F (p.1,p.2.1,p.2.2,(t : ℝ) / n)) := rfl
  rwa [hs n, hs 0, div_self hn0, Nat.cast_zero, zero_div] at he

/-- A continuous family of bands, with real phase, depth and angle, respectively.
The angle endpoints agree. The depth-zero edge has height zero, while the depth-one edge
has positive height and repeats after half an angular period. -/
structure Bands where
  point : ℝ → ℝ → ℝ → Space
  continuous : Continuous (fun p : ℝ × ℝ × ℝ ↦ point p.1 p.2.1 p.2.2)
  seam : ∀ z u, point z u 1 = point z u 0
  twice : ∀ z b, point z 1 (1 / 2 + b) = point z 1 b
  base : ∀ z b, point z 0 b 3 = 0
  high : ∀ z b, 0 < point z 1 b 3

/-- Link one trip around the far core at phase `x` with the full band at phase `y`. -/
def Bands.linking (B : Bands) (n : ℕ) (x y : ℝ) : ZMod 2 :=
  link n (fun p ↦ B.point x 1 (p.2.2 / 2) - B.point y p.1 p.2.1)

/-- Simultaneously rotating two phases by `s` preserves their linking sum for all
sufficiently large grid sizes, provided the first core avoids the second band throughout. -/
theorem Bands.joint_rotation (B : Bands) (x y s : ℝ)
    (h : ∀ t ∈ Icc (0 : ℝ) 1, ∀ u ∈ Icc (0 : ℝ) 1, ∀ b ∈ Icc (0 : ℝ) 1,
      ∀ a ∈ Icc (0 : ℝ) 1, B.point (x + t * s) 1 (a / 2) ≠ B.point (y + t * s) u b) :
    ∀ᶠ n : ℕ in atTop, B.linking n (x+s) (y+s) = B.linking n x y := by
  let F : Parameters → Space := fun p ↦ B.point (x + p.2.2.2*s) 1 (p.2.2.1 / 2) -
    B.point (y + p.2.2.2*s) p.1 p.2.1
  have hF : Continuous F :=
    (B.continuous.comp (show Continuous (fun p : Parameters ↦
      (x + p.2.2.2*s, (1 : ℝ), p.2.2.1 / 2)) by fun_prop)).sub
    (B.continuous.comp (show Continuous (fun p : Parameters ↦
      (y + p.2.2.2*s, p.1, p.2.1)) by fun_prop))
  have he := eventually_link_eq F hF.continuousOn
    (fun p hp ↦ sub_ne_zero.mpr (h _ hp.2.2.2 _ hp.1 _ hp.2.1 _ hp.2.2.1))
    (by intro b a t; simp only [F, Pi.sub_apply, B.base, sub_zero]; exact (B.high _ _).le)
    (by intro u a t; simp only [F, B.seam])
    (by intro b a t; simp only [F, B.twice])
    (by intro u b t; dsimp only [F]; rw [zero_div, ← add_zero ((1:ℝ)/2), B.twice])
  simpa only [F, zero_mul, add_zero, one_mul, Bands.linking] using he

end MathlibExt.Geometry.InscribedRectangles.Linking
