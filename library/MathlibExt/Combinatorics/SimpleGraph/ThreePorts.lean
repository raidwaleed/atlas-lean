/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.SimpleGraph.PlanarGrid.Fan
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Three ports around a small triangle

A port connects to the two corners opposite the other ports. Separate each port from the
triangle by the line of its two corners, and separate the fans of any two ports by a line
through their common corner. The three port directions need not surround the origin.
-/

noncomputable section

namespace SimpleGraph.ThreePorts

open SimpleGraph SimpleGraph.PlanarGrid Filter Topology
open MathlibExt.GraphTheory.OpenGardenProblem46634Wanted.Jung renaming ori' → turn

private abbrev Form := Point →ₗ[ℝ] ℝ

private def axis (u v : ℝ) : Form :=
  u • LinearMap.fst ℝ ℝ ℝ + v • LinearMap.snd ℝ ℝ ℝ

private theorem axis_apply (u v : ℝ) (p : Point) : axis u v p = u * p.1 + v * p.2 := rfl

-- Lower-case x is the corner not adjacent to port a, and likewise for b,y and c,z.
private def Face (a x y z : Point) : Prop :=
  ∃ l : Form, l y = l z ∧ l x < l y ∧ l y < l a

private def Split (a b x y z : Point) : Prop :=
  ∃ l : Form, 0 < l a ∧ 0 < l y ∧ l b < 0 ∧ l x < 0 ∧ l z = 0

private structure Layout (a b c x y z : Point) : Prop where
  fa : Face a x y z
  fb : Face b y z x
  fc : Face c z x y
  ab : Split a b x y z
  bc : Split b c y z x
  ca : Split c a z x y

variable {a b c x y z : Point}

private theorem Face.swap (h : Face a x y z) : Face a x z y := by
  obtain ⟨l, e, h, k⟩ := h
  exact ⟨l, e.symm, h.trans_eq e, e.symm.trans_lt k⟩

private theorem Split.swap (h : Split a b x y z) : Split b a y x z := by
  obtain ⟨l, h, k, u, v, e⟩ := h
  exact ⟨-l, by simpa, by simpa, by simpa, by simpa, by simp [e]⟩

private theorem Layout.rot (h : Layout a b c x y z) : Layout b c a y z x :=
  ⟨h.fb, h.fc, h.fa, h.bc, h.ca, h.ab⟩

private theorem Layout.swap (h : Layout a b c x y z) : Layout b a c y x z :=
  ⟨h.fb.swap, h.fa.swap, h.fc.swap, h.ab.swap, h.ca.swap, h.bc.swap⟩

private theorem Face.back (g : Point →ₗ[ℝ] Point) (h : Face (g a) (g x) (g y) (g z)) :
    Face a x y z := by
  obtain ⟨l, hl⟩ := h
  exact ⟨l.comp g, hl⟩

private theorem Split.back (g : Point →ₗ[ℝ] Point) (h : Split (g a) (g b) (g x) (g y) (g z)) :
    Split a b x y z := by
  obtain ⟨l, hl⟩ := h
  exact ⟨l.comp g, hl⟩

private theorem Layout.back (g : Point →ₗ[ℝ] Point)
    (h : Layout (g a) (g b) (g c) (g x) (g y) (g z)) : Layout a b c x y z :=
  ⟨h.fa.back g, h.fb.back g, h.fc.back g, h.ab.back g, h.bc.back g, h.ca.back g⟩

private def Room (a b c : Point) : Prop :=
  ∃ x y z : Point, ∀ᶠ t in 𝓝[>] (0 : ℝ), Layout a b c (t • x) (t • y) (t • z)

private theorem Room.rot (h : Room a b c) : Room b c a := by
  obtain ⟨x, y, z, ht⟩ := h
  exact ⟨y, z, x, ht.mono fun _ h => h.rot⟩

private theorem Room.swap (h : Room a b c) : Room b a c := by
  obtain ⟨x, y, z, ht⟩ := h
  exact ⟨y, x, z, ht.mono fun _ h => h.swap⟩

private theorem Room.back (g : Point →ₗ[ℝ] Point) (hg : Function.Surjective g)
    (h : Room (g a) (g b) (g c)) : Room a b c := by
  obtain ⟨x, y, z, ht⟩ := h
  obtain ⟨x, rfl⟩ := hg x
  obtain ⟨y, rfl⟩ := hg y
  obtain ⟨z, rfl⟩ := hg z
  refine ⟨x, y, z, ht.mono fun t h => Layout.back g ?_⟩
  simpa only [map_smul] using h

private theorem around {u v w : ℝ} (hu : 0 < u) (hv : 0 < v) (hw : 0 < w) :
    Room (u, 0) (0, v) (-w, -w) := by
  refine ⟨(-1, 0), (0, -1), (1, 1), ?_⟩
  filter_upwards [self_mem_nhdsWithin, eventually_lt_nhds hu |>.filter_mono nhdsWithin_le_nhds,
    eventually_lt_nhds hv |>.filter_mono nhdsWithin_le_nhds,
    eventually_lt_nhds hw |>.filter_mono nhdsWithin_le_nhds] with t ht htu htv htw
  change 0 < t at ht
  refine ⟨⟨axis 2 (-1), ?_⟩, ⟨axis (-1) 2, ?_⟩, ⟨axis (-1) (-1), ?_⟩,
    ⟨axis 1 (-1), ?_⟩, ⟨axis 0 1, ?_⟩, ⟨axis (-1) 0, ?_⟩⟩
  all_goals
    simp only [map_smul, smul_eq_mul, axis_apply]
    repeat' first | apply And.intro | linarith

private theorem fan {u v w : ℝ} (hu : 0 < u) (hv : 0 < v) (hw : 0 < w) :
    Room (-u, u) (0, v) (w, w) := by
  refine ⟨(1, 2), (0, -2), (-1, 2), ?_⟩
  have hv' : 0 < v / 2 := by positivity
  filter_upwards [self_mem_nhdsWithin, eventually_lt_nhds hu |>.filter_mono nhdsWithin_le_nhds,
    eventually_lt_nhds hv' |>.filter_mono nhdsWithin_le_nhds,
    eventually_lt_nhds hw |>.filter_mono nhdsWithin_le_nhds] with t ht htu htv htw
  change 0 < t at ht
  refine ⟨⟨axis (-4) (-1), ?_⟩, ⟨axis 0 1, ?_⟩, ⟨axis 4 (-1), ?_⟩,
    ⟨axis (-2) (-1), ?_⟩, ⟨axis (-2) 1, ?_⟩, ⟨axis 1 0, ?_⟩⟩
  all_goals
    simp only [map_smul, smul_eq_mul, axis_apply]
    repeat' first | apply And.intro | linarith

-- Prescribe the images of two independent directions, also independent in the model.
private theorem frame {u v : Point} (h : det2 a b ≠ 0) (k : det2 u v ≠ 0) :
    ∃ g : Point →ₗ[ℝ] Point, Function.Surjective g ∧ g a = u ∧ g b = v := by
  let l := (det2 a b)⁻¹ • axis b.2 (-b.1)
  let r := (det2 a b)⁻¹ • axis (-a.2) a.1
  let g := l.smulRight u + r.smulRight v
  have e (p : Point) : g p = (l p) • u + (r p) • v := rfl
  have ga : g a = u := by
    have hl : l a = 1 := by
      simp only [l, LinearMap.smul_apply, smul_eq_mul, axis_apply]
      rw [show b.2 * a.1 + -b.1 * a.2 = det2 a b by unfold det2; ring]
      exact inv_mul_cancel₀ h
    have hr : r a = 0 := by simp [r, axis_apply, mul_comm]
    rw [e, hl, hr, zero_smul, one_smul, add_zero]
  have gb : g b = v := by
    have hl : l b = 0 := by simp [l, axis_apply, mul_comm]
    have hr : r b = 1 := by
      simp only [r, LinearMap.smul_apply, smul_eq_mul, axis_apply]
      rw [show -a.2 * b.1 + a.1 * b.2 = det2 a b by unfold det2; ring]
      exact inv_mul_cancel₀ h
    rw [e, hl, hr, zero_smul, one_smul, zero_add]
  refine ⟨g, fun p => ?_, ga, gb⟩
  have hu : turn 0 u v ≠ 0 := by simpa [turn, det2] using k
  refine ⟨left 0 u v p • a + right 0 u v p • b, ?_⟩
  rw [map_add, map_smul, map_smul, ga, gb]
  simpa using resolve hu p

private theorem fan_of_sum (hab : det2 a b ≠ 0) {p q : ℝ} (hp : 0 < p) (hq : 0 < q)
    (e : p • a + q • b = c) : Room a b c := by
  let u := (2 * p)⁻¹
  let v := (2 * q)⁻¹
  have hu : 0 < u := by unfold u; positivity
  have hv : 0 < v := by unfold v; positivity
  have h : det2 (-u, u) (v, v) ≠ 0 := by
    simp only [det2]
    nlinarith [mul_pos hu hv]
  obtain ⟨g, hg, ga, gb⟩ := frame hab h
  apply Room.back g hg
  have gc : g c = (0, 1) := by
    rw [← e, map_add, map_smul, map_smul, ga, gb]
    ext <;> simp [u, v] <;> field_simp <;> ring
  rw [ga, gb, gc]
  exact (fan hu zero_lt_one hv).swap.rot

private theorem around_of_sum (hab : det2 a b ≠ 0) {p q : ℝ} (hp : p < 0) (hq : q < 0)
    (e : p • a + q • b = c) : Room a b c := by
  let u := (-p)⁻¹
  let v := (-q)⁻¹
  have hu : 0 < u := inv_pos.mpr (neg_pos.mpr hp)
  have hv : 0 < v := inv_pos.mpr (neg_pos.mpr hq)
  have h : det2 (u, 0) (0, v) ≠ 0 := by simpa [det2] using (mul_pos hu hv).ne'
  obtain ⟨g, hg, ga, gb⟩ := frame hab h
  apply Room.back g hg
  have gc : g c = (-1, -1) := by
    rw [← e, map_add, map_smul, map_smul, ga, gb]
    ext <;> simp [u, v, hp.ne, hq.ne]
  rw [ga, gb, gc]
  exact around hu hv zero_lt_one

-- The original drawing is in general position, so no pair of directions is parallel.
private theorem room (hab : det2 a b ≠ 0) (hac : det2 a c ≠ 0) (hbc : det2 b c ≠ 0) :
    Room a b c := by
  obtain ⟨p, q, hpq⟩ : ∃ p q : ℝ, p • a + q • b = c := by
    have h : turn 0 a b ≠ 0 := by simpa [turn, det2] using hab
    exact ⟨left 0 a b c, right 0 a b c, by simpa using resolve h c⟩
  have hp : p ≠ 0 := by
    rintro rfl
    apply hbc
    rw [← hpq, zero_smul, zero_add]
    simp only [det2, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring
  have hq : q ≠ 0 := by
    rintro rfl
    apply hac
    rw [← hpq, zero_smul, add_zero]
    simp only [det2, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring
  rcases hp.lt_or_gt with hp' | hp' <;> rcases hq.lt_or_gt with hq' | hq'
  · exact around_of_sum hab hp' hq' hpq
  · have h : (-p / q) • a + (1 / q) • c = b := by
      rw [← hpq, smul_add, smul_smul, smul_smul, ← add_assoc, ← add_smul]
      rw [show -p / q + 1 / q * p = 0 by ring, one_div, inv_mul_cancel₀ hq]
      simp
    exact (fan_of_sum hac (div_pos (neg_pos.mpr hp') hq') (one_div_pos.mpr hq') h).swap.rot
  · have h : (-q / p) • b + (1 / p) • c = a := by
      rw [← hpq, add_comm (p • a), smul_add, smul_smul, smul_smul, ← add_assoc, ← add_smul]
      rw [show -q / p + 1 / p * q = 0 by ring, one_div, inv_mul_cancel₀ hp]
      simp
    exact (fan_of_sum hbc (div_pos (neg_pos.mpr hq') hp') (one_div_pos.mpr hp') h).rot.rot
  · exact fan_of_sum hab hp' hq' hpq

private theorem between {p : Point} (h : p ∈ Segment a b) (l : Form) :
    ∃ t ∈ Set.Icc (0 : ℝ) 1, l p = (1 - t) * l a + t * l b ∧
      (t = 0 → p = a) ∧ (t = 1 → p = b) := by
  obtain ⟨t, ht, rfl⟩ := segment_iff.mp h
  refine ⟨t, ht, ?_, ?_, ?_⟩
  · simp only [mix, ray, map_add, map_smul, map_sub, smul_eq_mul]
    ring
  · rintro rfl
    simp [mix, ray]
  · rintro rfl
    simp [mix, ray]

private theorem nonpos {p : Point} {l : Form} (h : p ∈ Segment a b)
    (ha : l a ≤ 0) (hb : l b ≤ 0) : l p ≤ 0 := by
  obtain ⟨t, ⟨ht, ht'⟩, e, _⟩ := between h l
  rw [e]
  exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ht') ha)
    (mul_nonpos_of_nonneg_of_nonpos ht hb)

private theorem pos {p : Point} {l : Form} (h : p ∈ Segment a b)
    (ha : 0 < l a) (hb : 0 < l b) : 0 < l p := by
  obtain ⟨t, ⟨ht, ht'⟩, e, _⟩ := between h l
  rw [e]
  rcases ht.eq_or_lt with he | he
  · simpa [← he] using ha
  exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ht') ha.le) (mul_pos he hb)

-- Up to permutation, these are all pairs of edges with no common vertex.
private def Tests (a b x y z : Point) : Prop :=
  Disjoint (Segment a y) (Segment x z) ∧
  Disjoint (Segment a y) (Segment b x) ∧ Disjoint (Segment a y) (Segment b z)

private theorem Layout.tests (h : Layout a b c x y z) : Tests a b x y z := by
  obtain ⟨l, eq, hx, ha⟩ := h.fa
  obtain ⟨g, ga, gy, gb, gx, gz⟩ := h.ab
  refine ⟨Set.disjoint_left.mpr ?_, Set.disjoint_left.mpr ?_, Set.disjoint_left.mpr ?_⟩
  · intro p i j
    obtain ⟨s, ⟨_, hs⟩, ep, _, es⟩ := between i l
    obtain ⟨t, ⟨_, ht⟩, fp, _, et⟩ := between j l
    rw [← eq] at fp
    have hs' : s = 1 := by
      by_contra ne
      linarith [mul_pos (sub_pos.mpr (lt_of_le_of_ne hs ne)) (sub_pos.mpr ha),
        mul_nonneg (sub_nonneg.mpr ht) (sub_nonneg.mpr hx.le)]
    have ht' : t = 1 := by
      by_contra ne
      rw [es hs'] at fp
      linarith [mul_pos (sub_pos.mpr (lt_of_le_of_ne ht ne)) (sub_pos.mpr hx)]
    exact (gy.ne' ((congrArg g ((es hs').symm.trans (et ht'))).trans gz))
  · exact fun _ i j => (pos i ga gy).not_ge (nonpos j gb.le gx.le)
  · exact fun _ i j => (pos i ga gy).not_ge (nonpos j gb.le gz.le)

/-- **Three ports and a small triangle.** Let `s` consist of three labels with fixed port
positions `p i` in the plane. Suppose every pair of port vectors is independent. There are
corner vectors `q i` such that, for all sufficiently small positive `t`, the following pairs
of closed segments are disjoint for every ordering `i,j,k` of the labels. The spoke from
`p i` to `t • q j` misses the opposite triangle edge and both spokes at `p j`. Together
these tests separate all edges without a common endpoint when each port is joined to the
two corners with different labels. -/
public theorem small_triangle {ι : Type*} (s : Finset ι) (hs : s.card = 3) (p : ι → Point)
    (hp : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → det2 (p i) (p j) ≠ 0) :
    ∃ q : ι → Point, ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ i ∈ s, ∀ j ∈ s, ∀ k ∈ s,
      i ≠ j → i ≠ k → j ≠ k →
      Disjoint (Segment (p i) (t • q j)) (Segment (t • q i) (t • q k)) ∧
      Disjoint (Segment (p i) (t • q j)) (Segment (p j) (t • q i)) ∧
      Disjoint (Segment (p i) (t • q j)) (Segment (p j) (t • q k)) := by
  classical
  obtain ⟨i, j, k, ij, ik, jk, rfl⟩ := Finset.card_eq_three.mp hs
  obtain ⟨x, y, z, ht⟩ := room (hp i (by simp) j (by simp) ij)
    (hp i (by simp) k (by simp) ik) (hp j (by simp) k (by simp) jk)
  let q (u : ι) := if u = i then x else if u = j then y else z
  refine ⟨q, ?_⟩
  filter_upwards [ht] with t h
  intro a ha b hb c hc ab ac bc
  have h' : Layout (p i) (p j) (p k) (t • q i) (t • q j) (t • q k) := by
    simpa [q, ij.symm, ik.symm, jk.symm] using h
  have hh : Layout (p a) (p b) (p c) (t • q a) (t • q b) (t • q c) := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb hc
    have h₁ := h'.rot
    have h₂ := h₁.rot
    have h₃ := h'.swap
    have h₄ := h₁.swap
    have h₅ := h₂.swap
    grind
  exact hh.tests

end SimpleGraph.ThreePorts
