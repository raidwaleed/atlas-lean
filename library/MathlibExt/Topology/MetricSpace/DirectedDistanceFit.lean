/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.MetricSpace.Pseudo.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Metrizable.Uniformity

/-!
# Fitting a pseudometric to directed pair costs

Symmetry couples the measurements in the two directions. The triangle inequality adds a
constraint from every finite chain, not only from a direct trip and its reverse.
-/

public section

open Set
open scoped NNReal

namespace Metric

variable {X : Type*}

/-- **Cost of a finite chain with specified intermediate vertices.**
Given real pair costs $w(x,y)$, this sums the costs of the successive edges from $x$ through
an ordered list of intermediate vertices to $y$. The empty list gives the single direct edge
of cost $w(x,y)$, including when $x=y$.

Source: defined here for the metric approximation problem derived from Jiří Lebl,
*Basic Analysis I*, v6.3, §7.1, Exercise 7.1.4, p. 262, https://www.jirka.org/ra/. -/
private def chainCost (w : X → X → ℝ) (x : X) (l : List X) (y : X) : ℝ :=
  l.foldr (fun a f b ↦ w b a + f a) (fun b ↦ w b y) x

private lemma cost_cons (w : X → X → ℝ) (x a : X) (l : List X) (y : X) :
    chainCost w x (a :: l) y = w x a + chainCost w a l y := rfl

private lemma dist_le_cost (d : PseudoMetricSpace X) {w : X → X → ℝ} {e : ℝ}
    (h : ∀ x y, d.dist x y ≤ w x y + e) (x y : X) (l : List X) :
    d.dist x y ≤ chainCost w x l y + (l.length + 1 : ℝ) * e := by
  induction l generalizing x with
  | nil => simpa [chainCost] using h x y
  | cons a l ih =>
    rw [cost_cons, List.length_cons, Nat.cast_succ]
    linarith [d.dist_triangle x a y, h x a, ih a]

/-- **Finite-chain criterion for fitting a directed table by a pseudometric.**
Let $t$ be a nonnegative real cost table with zero diagonal on a set $X$, and fix $e\ge0$.
Write $w(x,y)=\min(t(x,y),t(y,x))$. A pseudometric differs from $t$ by at most $e$ on every
ordered pair if and only if, along every chain from $x$ to $y$ with $m$ edges ($m\ge1$),
$t(x,y)$ is at most the sum of the $w$-costs along the chain plus $(m+1)e$.

Source: derived here. Jiří Lebl, *Basic Analysis I*, v6.3, §7.1, Exercise 7.1.4, p. 262,
https://www.jirka.org/ra/, asks whether the stated directed walking times themselves form a
metric, not how to approximate a general table. -/
theorem exists_pseudometric_fit_iff_chain (t : X → X → ℝ) (ht : ∀ x y, 0 ≤ t x y)
    (h0 : ∀ x, t x x = 0) {e : ℝ} (he : 0 ≤ e) :
    let chainCost := fun (w : X → X → ℝ) (x : X) (l : List X) (y : X) ↦
      l.foldr (fun a f b ↦ w b a + f a) (fun b ↦ w b y) x
    (∃ d : PseudoMetricSpace X, ∀ x y, |d.dist x y - t x y| ≤ e) ↔
      ∀ x y l, t x y ≤ chainCost (fun a b ↦ min (t a b) (t b a)) x l y +
        (l.length + 2 : ℝ) * e := by
  classical
  let w (a b : X) := min (t a b) (t b a)
  constructor
  · rintro ⟨d, hd⟩ x y l
    have hb (a b : X) : d.dist a b ≤ w a b + e := by
      have ha := (abs_sub_le_iff.mp (hd a b)).1
      have hb := (abs_sub_le_iff.mp (hd b a)).1
      rw [d.dist_comm b a] at hb
      rw [← min_add_add_right]
      exact le_min (by linarith) (by linarith)
    change t x y ≤ chainCost w x l y + _
    linarith [dist_le_cost d hb x y l, (abs_sub_le_iff.mp (hd x y)).2]
  · intro h
    let D (a b : X) : ℝ≥0 :=
      if a = b then 0 else .mk (w a b + e) (add_nonneg (le_min (ht ..) (ht ..)) he)
    -- Steps from a point to itself cost nothing in `D`; the others form a chain that `h` bounds.
    have key (y : X) (l : List X) : ∀ x c, (x = y → c ≤ 0) →
        (∀ m, c ≤ chainCost w x m y + (m.length + 1 : ℝ) * e) →
        c ≤ (((x :: l).zipWith D (l ++ [y])).sum : ℝ≥0) := by
      induction l with
      | nil =>
        intro x c hc hm
        by_cases hxy : x = y
        · simpa [D, hxy] using hc hxy
        · simpa [D, hxy, chainCost] using hm []
      | cons a l ih =>
        intro x c hc hm
        rcases eq_or_ne x a with rfl | hxa
        · simpa [D] using ih x c hc hm
        · simpa [D, hxa, add_comm] using ih a (c - (w x a + e))
            (by rintro rfl; simpa [chainCost] using hm []) fun m ↦ by
              have := hm (a :: m)
              rw [cost_cons, List.length_cons, Nat.cast_succ] at this
              linarith
    refine ⟨.ofPreNNDist D (by simp [D]) (by simp [D, w, eq_comm, min_comm]), fun x y ↦ ?_⟩
    refine abs_sub_le_iff.mpr ⟨sub_le_iff_le_add'.mpr
      ((PseudoMetricSpace.dist_ofPreNNDist_le D _ _ x y).trans ?_), sub_le_comm.mp ?_⟩
    · by_cases hxy : x = y
      · simp [D, hxy, h0, he]
      · simp [D, hxy, w]
    · rw [PseudoMetricSpace.dist_ofPreNNDist, NNReal.coe_iInf]
      refine le_ciInf fun l ↦ key y l x _ (by rintro rfl; simp [h0, he]) fun m ↦ ?_
      have := h x y m
      change t x y ≤ chainCost w x m y + _ at this
      linarith

/-- **Least uniform pseudometric error as a supremum of normalized chain defects.**
Let $t$ be a bounded nonnegative table on a nonempty set, with zero diagonal. For each chain
from $x$ to $y$ with $m\ge1$ edges, subtract from $t(x,y)$ the sum over its edges of the
smaller of the two directional costs, then divide by $m+1$. The supremum of these numbers
together with zero is the least attainable uniform error of a pseudometric fit.

Source: derived here. Jiří Lebl, *Basic Analysis I*, v6.3, §7.1, Exercise 7.1.4, p. 262,
https://www.jirka.org/ra/, poses the question of exact metric compatibility for one example.
It does not ask for the optimum over approximations. -/
theorem isLeast_uniform_error_chain_defects [Nonempty X] (t : X → X → ℝ) (ht : ∀ x y, 0 ≤ t x y)
    (h0 : ∀ x, t x x = 0) (hb : ∃ B, ∀ x y, t x y ≤ B) :
    let chainCost := fun (w : X → X → ℝ) (x : X) (l : List X) (y : X) ↦
      l.foldr (fun a f b ↦ w b a + f a) (fun b ↦ w b y) x
    IsLeast {e : ℝ | ∃ d : PseudoMetricSpace X, ∀ x y, |d.dist x y - t x y| ≤ e}
      (sSup (insert 0 {r : ℝ | ∃ x y l, r = (t x y - chainCost
        (fun a b ↦ min (t a b) (t b a)) x l y) / (l.length + 2 : ℝ)})) := by
  let w (a b : X) := min (t a b) (t b a)
  let v (x y : X) (l : List X) := (t x y - chainCost w x l y) / (l.length + 2 : ℝ)
  let S := insert (0 : ℝ) {r | ∃ x y l, r = v x y l}
  change IsLeast _ (sSup S)
  have hp (l : List X) : 0 < (l.length + 2 : ℝ) := by positivity
  have hv (x y : X) (l : List X) (R : ℝ) : v x y l ≤ R ↔
      t x y ≤ chainCost w x l y + (l.length + 2 : ℝ) * R := by
    rw [show v x y l = _ from rfl, div_le_iff₀ (hp l)]
    constructor <;> intro h <;> linarith
  have hub {R : ℝ} (hR : ∃ d : PseudoMetricSpace X, ∀ x y, |d.dist x y - t x y| ≤ R) :
      R ∈ upperBounds S := by
    have hR0 : 0 ≤ R := by
      obtain ⟨d, hd⟩ := hR
      exact (abs_nonneg _).trans (hd (Classical.arbitrary X) (Classical.arbitrary X))
    rintro r (rfl | ⟨x, y, l, rfl⟩)
    · exact hR0
    · exact (hv ..).mpr ((exists_pseudometric_fit_iff_chain t ht h0 hR0).mp hR x y l)
  obtain ⟨B, hB⟩ := hb
  have hS : BddAbove S := ⟨B, hub ⟨.induced (fun _ ↦ ()) inferInstance, fun x y ↦ by
    change |dist () () - t x y| ≤ B
    simpa [abs_of_nonneg (ht x y)] using hB x y⟩⟩
  have hz : 0 ∈ S := mem_insert ..
  exact ⟨(exists_pseudometric_fit_iff_chain t ht h0 (le_csSup hS hz)).mpr fun x y l ↦
    (hv ..).mp (le_csSup hS (mem_insert_of_mem _ ⟨x, y, l, rfl⟩)),
    fun _ hR ↦ csSup_le ⟨0, hz⟩ (hub hR)⟩

/-- **Optimal uniform fit for directed costs satisfying the triangle inequality.**
Let $t(x,y)$ be a real table with zero diagonal satisfying the directed triangle inequality.
Suppose every directional difference $|t(x,y)-t(y,x)|$ is bounded by $2e$ and some pair
attains $2e$. The least uniform error of a pseudometric approximation is then $e$.

Source: derived here. Jiří Lebl, *Basic Analysis I*, v6.3, §7.1, Exercise 7.1.4, p. 262,
https://www.jirka.org/ra/, poses the metric question for one walking-time table but does not
ask for a least-error approximation. -/
theorem isLeast_error_of_directed_triangle (t : X → X → ℝ) (h0 : ∀ x, t x x = 0)
    (htri : ∀ x y z, t x z ≤ t x y + t y z) {e : ℝ}
    (hbound : ∀ x y, |t x y - t y x| ≤ 2 * e) (hatt : ∃ x y, |t x y - t y x| = 2 * e) :
    IsLeast {r : ℝ | ∃ d : PseudoMetricSpace X, ∀ x y, |d.dist x y - t x y| ≤ r} e := by
  let d : PseudoMetricSpace X := {
    dist := fun x y ↦ (t x y + t y x) / 2
    dist_self := fun x ↦ by simp [h0]
    dist_comm := fun x y ↦ by rw [add_comm]
    dist_triangle := fun x y z ↦ by linarith [htri x y z, htri z y x] }
  refine ⟨⟨d, fun x y ↦ ?_⟩, ?_⟩
  · change |(t x y + t y x) / 2 - t x y| ≤ e
    rw [abs_le]
    have H := abs_le.mp (hbound x y)
    constructor <;> linarith
  · rintro R ⟨g, hg⟩
    obtain ⟨x, y, hxy⟩ := hatt
    have H := abs_sub_le (t x y) (g.dist x y) (t y x)
    rw [abs_sub_comm (t x y) (g.dist x y)] at H
    have hrev := hg y x
    rw [g.dist_comm y x] at hrev
    linarith [hg x y]

end Metric
