/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Geometry.PlanarConvexHullShared
public import Cslib.Algorithms.Lean.TimeM
public import Mathlib.Analysis.Convex.Combination

import Mathlib.Data.List.Rotate
import Mathlib.Data.List.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Sorting by planar convex hulls

Parabola lifts are hull vertices, and counterclockwise hull cycles starting at the least
coordinate project to the strictly sorted input. Rotating an arbitrary valid cycle gives the
same sorted output. The reported cost includes the stipulated charge of eight times the input
length.

## Main results

* `Cslib.Algorithms.Lean.Geometry.leastXIdx` selects a least-coordinate index.
* `Cslib.Algorithms.Lean.Geometry.rotateToLeastX` rotates the hull output to that index.
* `Cslib.Algorithms.Lean.Geometry.hullOutputToSorted` rotates and projects the hull output.
* `Cslib.Algorithms.Lean.Geometry.sortViaHull` performs the reduction and charges its overhead.
* `Cslib.Algorithms.Lean.Geometry.IsHullCycle` specifies the counterclockwise vertex cycle.
* `Cslib.Algorithms.Lean.Geometry.sortingReducesToPlanarConvexHull` proves the vertex,
  minimum-first ordering, existence and cost claims for at least three distinct input reals.

## References

D. G. Kirkpatrick and R. Seidel, "The ultimate planar convex hull
algorithm?", SIAM Journal on Computing 15(1) (1986), 287–299, §1 (Shamos's
observation), https://doi.org/10.1137/0215021; D. M. Mount, CMSC 754:
Computational Geometry, Spring 2020, Lecture 3,
https://www.cs.umd.edu/class/spring2020/cmsc754/Lects/cmsc754-spring2020-lects.pdf.
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.Geometry

/-- Index of the first point attaining the least `x`-coordinate of a hull cycle. -/
noncomputable def leastXIdx (cyc : List (ℝ × ℝ)) : ℕ := by
  classical
  exact
    let x0 : ℝ := ((cyc.map Prod.fst).min?).getD 0
    cyc.findIdx (fun p => decide (p.1 = x0))

/-- Rotate a cyclic hull listing left so it starts at its least-`x` point. -/
noncomputable def rotateToLeastX (cyc : List (ℝ × ℝ)) : List (ℝ × ℝ) :=
  cyc.rotate (leastXIdx cyc)

/-- Post-processing of a hull cycle: rotate to the least-`x` vertex, project to `x`. -/
noncomputable def hullOutputToSorted (cyc : List (ℝ × ℝ)) : List ℝ :=
  (rotateToLeastX cyc).map Prod.fst

/-- Sorting by convex hull: lift the input to the parabola, run the hull algorithm,
rotate its cyclic output to the least-`x` vertex and project to `x`-coordinates.

The cost model charges `8 * xs.length` in addition to the time reported by the hull call. This is a
stipulated overhead, not a count of operations performed by the list functions. -/
noncomputable def sortViaHull (hullAlg : List (ℝ × ℝ) → TimeM ℕ (List (ℝ × ℝ)))
    (xs : List ℝ) : TimeM ℕ (List ℝ) :=
  let pts := xs.map fun x => (x, x ^ 2)
  let res := hullAlg pts
  ⟨hullOutputToSorted res.ret, res.time + 8 * xs.length⟩

/-- A valid hull-algorithm output for vertices `V` with hull `K`: a duplicate-free
counterclockwise vertex cycle covering `V`. Each consecutive edge and the closing
edge (reached by folding the head back under the tail) keeps `K` on its left,
matching the `planarConvexHull` boundary specification. -/
def IsHullCycle (V : Finset (ℝ × ℝ)) (K : Set (ℝ × ℝ)) (cyc : List (ℝ × ℝ)) : Prop :=
  cyc.Nodup ∧ cyc.toFinset = V ∧
  ∀ u v, (u, v) ∈ cyc.zip (cyc.tail ++ cyc.head?.toList) →
    ∀ p ∈ K, 0 ≤ planarTurn u v p

private lemma turn_lift (x y z : ℝ) :
    planarTurn (x, x ^ 2) (y, y ^ 2) (z, z ^ 2) =
      (y - x) * (z - x) * (z - y) := by
  simp [planarTurn, Matrix.det_fin_two]
  ring

private lemma lifted_vertices (xs : List ℝ) :
    planarHullVertices (xs.map fun x => (x, x ^ 2)).toFinset =
      (xs.map fun x => (x, x ^ 2)).toFinset := by
  classical
  ext p
  simp only [planarHullVertices, Finset.mem_filter, and_iff_left_iff_imp]
  intro hp
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hp)
  intro h
  have hc : Convex ℝ {p : ℝ × ℝ | -x ^ 2 < p.2 - 2 * x * p.1} :=
    convex_halfSpace_gt (f := fun p : ℝ × ℝ => p.2 - 2 * x * p.1)
      { map_add := by intros; simp; ring
        map_smul := by intros; simp; ring } _
  have hs : (↑((xs.map fun x => (x, x ^ 2)).toFinset.erase (x, x ^ 2)) :
      Set (ℝ × ℝ)) ⊆ {p : ℝ × ℝ | -x ^ 2 < p.2 - 2 * x * p.1} := by
    intro q hq
    obtain ⟨hne, hq⟩ := Finset.mem_erase.mp hq
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hq)
    have hxy : y ≠ x := by intro he; subst y; exact hne rfl
    have := sq_pos_of_ne_zero (sub_ne_zero.mpr hxy)
    change -x ^ 2 < y ^ 2 - 2 * x * y
    nlinarith
  have := convexHull_min hs hc h
  change -x ^ 2 < x ^ 2 - 2 * x * x at this
  nlinarith

private lemma cyclic_zip (l : List (ℝ × ℝ)) :
    l.zip (l.tail ++ l.head?.toList) = l.zip (l.rotate 1) := by
  cases l <;> simp

private lemma cycle_rotate (V : Finset (ℝ × ℝ)) (K : Set (ℝ × ℝ))
    (l : List (ℝ × ℝ)) (k : ℕ) (h : IsHullCycle V K l) :
    IsHullCycle V K (l.rotate k) := by
  classical
  refine ⟨List.nodup_rotate.mpr h.1, ?_, ?_⟩
  · have he : (l.rotate k).toFinset = l.toFinset := by ext p; simp
    exact he.trans h.2.1
  · intro u v huv p hp
    apply h.2.2 u v _ p hp
    rw [cyclic_zip] at huv ⊢
    have he : (l.zip (l.rotate 1)).rotate k =
        (l.rotate k).zip ((l.rotate k).rotate 1) := by
      rw [List.zip_eq_zipWith, List.zip_eq_zipWith,
        List.zipWith_rotate_distrib _ _ _ _ (by simp)]
      simp [List.rotate_rotate, Nat.add_comm]
    rw [← he] at huv
    exact List.mem_rotate.mp huv

private lemma cycle_pairwise (xs : List ℝ) (out : List (ℝ × ℝ)) (a : ℝ × ℝ)
    (ha : a ∈ (xs.map fun x => (x, x ^ 2)).toFinset)
    (hmin : ∀ p ∈ (xs.map fun x => (x, x ^ 2)).toFinset, a.1 ≤ p.1)
    (hhead : out.head? = some a)
    (hc : IsHullCycle (xs.map fun x => (x, x ^ 2)).toFinset
      (convexHull ℝ (↑(xs.map fun x => (x, x ^ 2)).toFinset : Set (ℝ × ℝ))) out) :
    out.Pairwise (fun p q => p.1 < q.1) := by
  classical
  obtain ⟨x, hx, hax⟩ := List.mem_map.mp (List.mem_toFinset.mp ha)
  have shape : ∀ p ∈ out, p.2 = p.1 ^ 2 := by
    intro p hp
    have : p ∈ (xs.map fun x => (x, x ^ 2)).toFinset := by
      rw [← hc.2.1]; exact List.mem_toFinset.mpr hp
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp this)
    rfl
  apply List.IsChain.pairwise
  rw [List.isChain_iff_getElem]
  intro i hi
  have hi' : i < out.length := by omega
  let u := out[i]
  let v := out[i + 1]
  have hu : u ∈ out := List.getElem_mem hi'
  have hvout : v ∈ out := List.getElem_mem hi
  have huvne : u ≠ v := fun h => absurd (hc.1.getElem_inj_iff.mp h) (by omega)
  have hlen : 0 < out.length := by omega
  have ha0 : out[0] = a := by
    simpa [List.head?_eq_getElem?, List.getElem?_eq_getElem hlen] using hhead
  have havne : a ≠ v := by
    rw [← ha0]
    exact fun h => absurd (hc.1.getElem_inj_iff.mp h) (by omega)
  have xne (p : ℝ × ℝ) (hp : p.2 = p.1 ^ 2) (hne : p ≠ v) : p.1 ≠ v.1 := fun he =>
    hne (Prod.ext he (by rw [hp, shape v hvout, he]))
  have hxne := xne u (shape u hu) huvne
  have ashape : a.2 = a.1 ^ 2 := by rw [← hax]
  have hxv : a.1 < v.1 := lt_of_le_of_ne
    (hmin _ (hc.2.1 ▸ List.mem_toFinset.mpr hvout)) (xne a ashape havne)
  have huv : (u, v) ∈ out.zip (out.tail ++ out.head?.toList) := by
    rw [cyclic_zip]
    have hi'' : i < (out.zip (out.rotate 1)).length := by simpa using hi'
    simpa only [List.getElem_zip, List.getElem_rotate, Nat.mod_eq_of_lt hi] using
      List.getElem_mem hi''
  have ht := hc.2.2 u v huv a (subset_convexHull ℝ _ ha)
  have he : planarTurn u v a = (v.1 - u.1) * (a.1 - u.1) * (a.1 - v.1) := by
    conv_lhs => rw [← Prod.eta u, ← Prod.eta v, ← Prod.eta a]
    rw [shape u hu, shape v hvout]
    rw [ashape, turn_lift]
  rw [he] at ht
  rcases lt_or_gt_of_ne hxne with h | h
  · exact h
  · have h1 : v.1 - u.1 < 0 := sub_neg.mpr h
    have h2 : a.1 - u.1 < 0 := sub_neg.mpr (hxv.trans h)
    have h3 : a.1 - v.1 < 0 := sub_neg.mpr hxv
    have : (v.1 - u.1) * (a.1 - u.1) * (a.1 - v.1) < 0 :=
      mul_neg_of_pos_of_neg (mul_pos_of_neg_of_neg h1 h2) h3
    linarith

private lemma cycle_projection (xs : List ℝ) (hn : xs.Nodup)
    (out : List (ℝ × ℝ))
    (hcover : out.toFinset = (xs.map fun x => (x, x ^ 2)).toFinset)
    (hp : out.Pairwise (fun p q => p.1 < q.1)) :
    out.map Prod.fst = xs.mergeSort (· ≤ ·) := by
  classical
  have hmap : (out.map Prod.fst).Pairwise (· < ·) := List.pairwise_map.mpr hp
  have hm : ∀ x, x ∈ out.map Prod.fst ↔ x ∈ xs := by
    intro x
    constructor
    · intro hx
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
      have : p ∈ (xs.map fun x => (x, x ^ 2)).toFinset := by
        rw [← hcover]; exact List.mem_toFinset.mpr hp
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp this)
      exact hy
    · intro hx
      have : (x, x ^ 2) ∈ out.toFinset := by
        rw [hcover]; exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨x, hx, rfl⟩)
      exact List.mem_map.mpr ⟨(x, x ^ 2), List.mem_toFinset.mp this, rfl⟩
  have hperm : (out.map Prod.fst).Perm xs :=
    (List.perm_ext_iff_of_nodup hmap.nodup hn).mpr hm
  exact List.Perm.eq_of_pairwise (fun _ _ _ _ hab hba => le_antisymm hab hba)
    (hmap.imp fun h => h.le) (List.pairwise_mergeSort' (· ≤ ·) xs)
    (hperm.trans (List.mergeSort_perm xs (· ≤ ·)).symm)

private lemma hull_turn_nonneg (P : Finset (ℝ × ℝ)) (u v : ℝ × ℝ)
    (h : ∀ p ∈ P, 0 ≤ planarTurn u v p) :
    ∀ p ∈ convexHull ℝ (↑P : Set (ℝ × ℝ)), 0 ≤ planarTurn u v p := by
  let f := fun p : ℝ × ℝ => (v.1 - u.1) * p.2 - (v.2 - u.2) * p.1
  have he : ∀ p, planarTurn u v p = f p - f u := by
    intro p
    simp [planarTurn, Matrix.det_fin_two, f]
    ring
  have hc : Convex ℝ {p : ℝ × ℝ | f u ≤ f p} :=
    convex_halfSpace_ge (f := f)
      { map_add := by intros; simp [f]; ring
        map_smul := by intros; simp [f]; ring } _
  have hs : (↑P : Set (ℝ × ℝ)) ⊆ {p : ℝ × ℝ | f u ≤ f p} := by
    intro p hp
    have := h p hp
    rw [he] at this
    exact sub_nonneg.mp this
  intro p hp
  rw [he]
  exact sub_nonneg.mpr (convexHull_min hs hc hp)

private lemma sorted_strict (xs : List ℝ) (hn : xs.Nodup) :
    (xs.mergeSort (· ≤ ·)).Pairwise (· < ·) := by
  have hp := List.pairwise_mergeSort' (· ≤ ·) xs
  have hd := (List.mergeSort_perm xs (· ≤ ·)).nodup_iff.mpr hn
  have hh := hp.and hd
  exact hh.imp fun h => lt_of_le_of_ne h.1 h.2

private lemma sorted_get_le (s : List ℝ) (hp : s.Pairwise (· < ·))
    (i j : ℕ) (hi : i < s.length) (hj : j < s.length) (hij : i ≤ j) :
    s[i] ≤ s[j] := by
  obtain h | rfl := lt_or_eq_of_le hij
  · exact (hp.rel_getElem_of_lt hi hj h).le
  · exact le_rfl

private lemma sorted_cycle (s : List ℝ) (hp : s.Pairwise (· < ·)) :
    IsHullCycle (s.map fun x => (x, x ^ 2)).toFinset
      (convexHull ℝ (↑(s.map fun x => (x, x ^ 2)).toFinset : Set (ℝ × ℝ)))
      (s.map fun x => (x, x ^ 2)) := by
  classical
  refine ⟨(List.nodup_map_iff (fun x y h => congrArg Prod.fst h)).mpr hp.nodup, rfl, ?_⟩
  intro u v huv
  rw [cyclic_zip] at huv
  obtain ⟨i, hi, he⟩ := List.getElem_of_mem huv
  have his : i < s.length := by simpa using hi
  have hlen : 0 < s.length := Nat.zero_le i |>.trans_lt his
  have hin : (i + 1) % s.length < s.length := Nat.mod_lt _ hlen
  rw [List.getElem_zip] at he
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
  simp only [List.getElem_map, List.getElem_rotate, List.length_map]
  apply hull_turn_nonneg
  intro p hpm
  obtain ⟨z, hz, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hpm)
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hz
  rw [turn_lift]
  by_cases hi1 : i + 1 < s.length
  · simp only [Nat.mod_eq_of_lt hi1]
    have hxy : 0 ≤ s[i + 1] - s[i] :=
      sub_nonneg.mpr (sorted_get_le s hp i (i + 1) his hi1 (by omega))
    by_cases hji : j ≤ i
    · have hzx := sorted_get_le s hp j i hj his hji
      have hzy := sorted_get_le s hp j (i + 1) hj hi1 (by omega)
      exact mul_nonneg_of_nonpos_of_nonpos
        (mul_nonpos_of_nonneg_of_nonpos hxy (sub_nonpos.mpr hzx)) (sub_nonpos.mpr hzy)
    · have hzx := sorted_get_le s hp i j his hj (by omega)
      have hzy := sorted_get_le s hp (i + 1) j hi1 hj (by omega)
      exact mul_nonneg (mul_nonneg hxy (sub_nonneg.mpr hzx)) (sub_nonneg.mpr hzy)
  · have hil : i + 1 = s.length := by omega
    simp only [hil, Nat.mod_self]
    have h0 : 0 < s.length := hlen
    have hxy := sorted_get_le s hp 0 i h0 his (by omega)
    have hzx := sorted_get_le s hp j i hj his (by omega)
    have hzy := sorted_get_le s hp 0 j h0 hj (by omega)
    exact mul_nonneg (mul_nonneg_of_nonpos_of_nonpos
      (sub_nonpos.mpr hxy) (sub_nonpos.mpr hzx)) (sub_nonneg.mpr hzy)

private lemma rotate_minimum (out : List (ℝ × ℝ)) (hn : out ≠ []) :
    ∃ a, a ∈ out ∧ (∀ p ∈ out, a.1 ≤ p.1) ∧
      (rotateToLeastX out).head? = some a := by
  classical
  cases hm : (out.map Prod.fst).min? with
  | none =>
    have := List.min?_eq_none_iff.mp hm
    exact False.elim (hn (List.map_eq_nil_iff.mp this))
  | some x =>
    obtain ⟨hx, hmin⟩ := List.min?_eq_some_iff.mp hm
    obtain ⟨a, ha, hax⟩ := List.mem_map.mp hx
    have hex : ∃ p ∈ out, decide (p.1 = x) = true :=
      ⟨a, ha, by simpa using hax⟩
    have hi : leastXIdx out < out.length := by
      simpa [leastXIdx, hm] using List.findIdx_lt_length_of_exists hex
    refine ⟨out[leastXIdx out], List.getElem_mem hi, ?_, ?_⟩
    · have he : (out[leastXIdx out]).1 = x := by
        simpa [leastXIdx, hm] using (List.findIdx_getElem (w :=
          List.findIdx_lt_length_of_exists hex))
      intro p hp
      rw [he]
      exact hmin p.1 (List.mem_map.mpr ⟨p, hp, rfl⟩)
    · simpa only [rotateToLeastX, List.getElem?_eq_getElem hi] using (List.head?_rotate hi)

open Classical in
/-- **Sorting reduces to the planar convex hull problem.** Let `xs` list `n ≥ 3`
distinct real numbers and let `pts` lift each `x` to `(x, x ^ 2)` on the parabola.
Every lifted point is a vertex of the convex hull `K` of the lifted set. Every
counterclockwise vertex cycle starting at the least-`x` vertex lists the points in
strictly increasing `x`, hence projects to the sorted input; such a listing exists.
If the hull call returns a valid cycle and reports cost at most `T(n)`, then `sortViaHull` returns
the sorted input with reported cost at most `T(n) + 8 * n`. The sources describe the linear-overhead
reduction; the constant `8` is the charge chosen here.

Sources: D. G. Kirkpatrick and R. Seidel, "The ultimate planar convex hull
algorithm?", SIAM Journal on Computing 15(1) (1986), 287–299, §1 (Shamos's
observation), https://doi.org/10.1137/0215021; D. M. Mount, CMSC 754:
Computational Geometry, Spring 2020, Lecture 3,
https://www.cs.umd.edu/class/spring2020/cmsc754/Lects/cmsc754-spring2020-lects.pdf. -/
public theorem sortingReducesToPlanarConvexHull (xs : List ℝ) (n : ℕ)
    (hcard : xs.toFinset.card = n) (hn : 3 ≤ n)
    (hnodup : xs.Nodup) :
    let pts := xs.map fun x => (x, x ^ 2)
    let P := pts.toFinset
    let V := planarHullVertices P
    let K := convexHull ℝ (↑P : Set (ℝ × ℝ))
    let sorted := xs.mergeSort (· ≤ ·)
    V = P ∧
    (∀ (out : List (ℝ × ℝ)) (a : ℝ × ℝ),
      a ∈ V → (∀ p ∈ V, a.1 ≤ p.1) →
      out.head? = some a → IsHullCycle V K out →
      out.Pairwise (fun p q => p.1 < q.1) ∧ out.map Prod.fst = sorted) ∧
    (∃ (out : List (ℝ × ℝ)) (a : ℝ × ℝ),
      a ∈ V ∧ (∀ p ∈ V, a.1 ≤ p.1) ∧
      out.head? = some a ∧ IsHullCycle V K out ∧ out.length = n) ∧
    ∀ (hullAlg : List (ℝ × ℝ) → TimeM ℕ (List (ℝ × ℝ))) (T : ℕ → ℕ),
      IsHullCycle V K (hullAlg pts).ret → (hullAlg pts).time ≤ T n →
      let s := sortViaHull hullAlg xs
      s.ret = sorted ∧ s.time ≤ T n + 8 * n
    := by
  dsimp only
  rw [lifted_vertices xs]
  have hlen : xs.length = n := (List.toFinset_card_of_nodup hnodup).symm.trans hcard
  have hcorr : ∀ (out : List (ℝ × ℝ)) (a : ℝ × ℝ),
      a ∈ (xs.map fun x => (x, x ^ 2)).toFinset →
      (∀ p ∈ (xs.map fun x => (x, x ^ 2)).toFinset, a.1 ≤ p.1) →
      out.head? = some a →
      IsHullCycle (xs.map fun x => (x, x ^ 2)).toFinset
        (convexHull ℝ (↑(xs.map fun x => (x, x ^ 2)).toFinset : Set (ℝ × ℝ))) out →
      out.Pairwise (fun p q => p.1 < q.1) ∧ out.map Prod.fst = xs.mergeSort (· ≤ ·) := by
    intro out a ha hm hh hc
    have hp := cycle_pairwise xs out a ha hm hh hc
    exact ⟨hp, cycle_projection xs hnodup out hc.2.1 hp⟩
  refine ⟨rfl, hcorr, ?_, ?_⟩
  · let s := xs.mergeSort (· ≤ ·)
    have hs : s.Pairwise (· < ·) := sorted_strict xs hnodup
    have hsl : s.length = n := (List.length_mergeSort xs).trans hlen
    have hcover : (s.map fun x => (x, x ^ 2)).toFinset =
        (xs.map fun x => (x, x ^ 2)).toFinset := by
      ext p
      simpa only [List.mem_toFinset] using
        ((List.mergeSort_perm xs (· ≤ ·)).map (fun x => (x, x ^ 2))).mem_iff (a := p)
    have hc := sorted_cycle s hs
    rw [hcover] at hc
    cases he : s with
    | nil => simp [he] at hsl; omega
    | cons x tail =>
      have hx : x ∈ s := by simp [he]
      have hxm : ∀ y ∈ s, x ≤ y := by
        intro y hy
        rw [he] at hy hs
        rcases List.mem_cons.mp hy with rfl | hy
        · exact le_rfl
        · exact (List.pairwise_cons.mp hs).1 y hy |>.le
      refine ⟨s.map (fun x => (x, x ^ 2)), (x, x ^ 2), ?_, ?_, ?_, hc, ?_⟩
      · rw [← hcover]; exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨x, hx, rfl⟩)
      · intro p hp
        rw [← hcover] at hp
        obtain ⟨y, hy, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hp)
        exact hxm y hy
      · simp [he]
      · simpa using hsl
  · intro hullAlg T hc ht
    have hnonempty : (hullAlg (xs.map fun x => (x, x ^ 2))).ret ≠ [] := by
      intro he
      have hx : xs = [] := by simpa [he] using hc.2.1.symm
      simp [hx] at hlen
      omega
    obtain ⟨a, ha, hm, hh⟩ := rotate_minimum _ hnonempty
    have hrot := cycle_rotate _ _ _ (leastXIdx (hullAlg (xs.map fun x => (x, x ^ 2))).ret) hc
    have heq := (hcorr _ a (hc.2.1 ▸ List.mem_toFinset.mpr ha)
      (fun p hp => hm p (List.mem_toFinset.mp (hc.2.1 ▸ hp))) hh hrot).2
    change hullOutputToSorted _ = _ ∧ _ + 8 * xs.length ≤ T n + 8 * n
    exact ⟨heq, by simpa only [hlen] using Nat.add_le_add_right ht (8 * n)⟩

end Cslib.Algorithms.Lean.Geometry
