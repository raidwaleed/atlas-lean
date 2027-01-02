/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Economics.Preference.OrdinalInvariance
public import Mathlib.Order.Filter.Extr
public import Mathlib.Order.Interval.Set.LinearOrder
import Mathlib.Data.Bool.Basic

/-!
# Interval dominance and ordered maximizer sets

We write `Dominates f g` with the lower objective first: `g` interval-dominates `f`.
For a subset of the real line, `Icc` in its induced order is the relative interval, even if
there are gaps. `MathlibExt.Economics.utilityChoice` is the set of all maximizers on a menu.

## References

* Quah and Strulovici (2009), Comparative statics, informativeness, and the interval dominance
  order, Econometrica 77, 1949–1992 (not read; unverified).
* Quah and Strulovici (2012), Aggregating the Single Crossing Property, Econometrica 80,
  2333–2348 (not read; unverified).
* Related background: Milgrom and Segal (2002), Envelope Theorems for Arbitrary Choice Sets,
  Econometrica 70, 583–601 (not read; unverified).
* Related record: Monotone Comparative Statics: A Geometric Approach (2004 working paper
  record), DOI 10.2139/ssrn.604862 (not read; unverified).
-/

@[expose] public section

open Set MathlibExt.Economics

namespace IntervalComparison

variable {X : Type*} [LinearOrder X] {T : Type*} [PartialOrder T]

/-- Single crossing on a chain: for any two ordered actions, both weak and strict preference
for the higher action under `f` persist under `g`.

Source: Quah and Strulovici (2012), Aggregating the Single Crossing Property,
Econometrica 80, 2333–2348 (not read; unverified) -/
def SingleCrossing (f g : X → ℝ) : Prop :=
  ∀ x y, x < y → (f x ≤ f y → g x ≤ g y) ∧ (f x < f y → g x < g y)

/-- **Interval dominance.** For real objectives on a chain, `g` interval-dominates `f` if,
whenever `x < y` and `y` maximizes `f` on `[x,y]`, `g y ≥ g x`, strictly if `f y > f x`.

Source: Quah and Strulovici (2009), Comparative statics, informativeness, and the interval
dominance order, Econometrica 77, 1949–1992 (not read; unverified) -/
def Dominates (f g : X → ℝ) : Prop :=
  ∀ x y, x < y → IsMaxOn f (Icc x y) y → g x ≤ g y ∧ (f x < f y → g x < g y)

/-- An interval-dominance ordered family of real objectives on a chain: increasing the
parameter in its partial order gives an interval-dominating objective. -/
def Ordered (F : T → X → ℝ) : Prop := ∀ s t, s ≤ t → Dominates (F s) (F t)

/-- `B` dominates `A` in the strong set order on a chain when each pair from `A` and `B`
has minimum in `A` and maximum in `B`. This is vacuous if either set is empty. -/
def Strong (A B : Set X) : Prop := ∀ a ∈ A, ∀ b ∈ B, min a b ∈ A ∧ max a b ∈ B

variable {f g : X → ℝ}

/-- Weak and strict sign crossing of a scalar function on a chain are exactly single crossing
between the payoffs at each ordered pair of parameters in a two-action problem: the low
action pays zero and the high action pays the scalar value. -/
theorem singleCrossing_two_actions_iff (u : X → ℝ) :
    (∀ s t, s < t → SingleCrossing (fun a : Bool => if a then u s else 0)
      (fun a => if a then u t else 0)) ↔
    ∀ s t, s < t → (0 ≤ u s → 0 ≤ u t) ∧ (0 < u s → 0 < u t) := by
  constructor
  · exact fun h s t hst => h s t hst false true Bool.false_lt_true
  · intro h s t hst a b hab
    obtain ⟨rfl, rfl⟩ := Bool.lt_iff.mp hab
    exact h s t hst

/-- For real objectives on a chain, single crossing implies interval dominance. -/
theorem SingleCrossing.dominates (h : SingleCrossing f g) : Dominates f g := by
  intro x y hxy hy
  obtain ⟨hweak, hstrict⟩ := h x y hxy
  exact ⟨hweak (isMaxOn_iff.mp hy x (left_mem_Icc.mpr hxy.le)), hstrict⟩

/-- **Forward comparison without attainment.** If `g` interval-dominates `f` on a chain, the
maximizers of `g` dominate those of `f` in the strong set order on every closed interval.
Either maximizer set may be empty.

Source: Quah and Strulovici (2009), Comparative statics, informativeness, and the interval
dominance order, Econometrica 77, 1949–1992 (not read; unverified) -/
theorem Dominates.strong_utilityChoice (h : Dominates f g) (x y : X) :
    Strong (utilityChoice f (Icc x y)) (utilityChoice g (Icc x y)) := by
  intro a ha b hb
  rcases le_or_gt a b with hab | hba
  · rw [min_eq_left hab, max_eq_right hab]
    exact ⟨ha, hb⟩
  -- In reverse order the two maximizers must tie for each objective.
  rw [min_eq_right hba.le, max_eq_left hba.le]
  have hmax : IsMaxOn f (Icc x y) a := isMaxOn_iff.mpr ha.2
  obtain ⟨hg, hstrict⟩ := h b a hba (hmax.of_subset (Icc_subset_Icc hb.1.1 ha.1.2))
  have hf : f a ≤ f b := le_of_not_gt fun hlt => (hstrict hlt).not_ge (hb.2 a ha.1)
  exact ⟨⟨hb.1, fun z hz => (ha.2 z hz).trans hf⟩, ⟨ha.1, fun z hz => (hb.2 z hz).trans hg⟩⟩

/-- **Converse comparison.** Let `f` and `g` be real objectives on a chain, and suppose `g`
attains a maximum on every nonempty closed interval with endpoints in the chain. If the
maximizers of `g` dominate those of `f` in the strong set order on each such interval,
then `g` interval-dominates `f`. No attainment assumption is made on `f`.

Source: Quah and Strulovici (2009), Comparative statics, informativeness, and the interval
dominance order, Econometrica 77, 1949–1992 (not read; unverified) -/
theorem dominates_of_strong_utilityChoice
    (hatt : ∀ x y : X, x ≤ y → (utilityChoice g (Icc x y)).Nonempty)
    (h : ∀ x y : X, x ≤ y → Strong (utilityChoice f (Icc x y)) (utilityChoice g (Icc x y))) :
    Dominates f g := by
  intro x y hxy hmax
  have hy : y ∈ utilityChoice f (Icc x y) := ⟨right_mem_Icc.mpr hxy.le, isMaxOn_iff.mp hmax⟩
  obtain ⟨b, hb⟩ := hatt x y hxy.le
  have hgy := (h x y hxy.le y hy b hb).2
  rw [max_eq_left hb.1.2] at hgy
  have hx := left_mem_Icc.mpr hxy.le
  refine ⟨hgy.2 x hx, fun hlt => lt_of_not_ge fun hle => ?_⟩
  -- A tie at the left endpoint would make it optimal for both objectives.
  have hgx : x ∈ utilityChoice g (Icc x y) := ⟨hx, fun z hz => (hgy.2 z hz).trans hle⟩
  have hfx := (h x y hxy.le y hy x hgx).1
  rw [min_eq_right hxy.le] at hfx
  exact hlt.not_ge (hfx.2 y hy.1)

/-- **Quah–Strulovici interval dominance theorem.** On any subset `X` of the real line, let
`f` and `g` be real objectives. Suppose `g` attains a maximum on every nonempty relative
closed interval with endpoints in `X`. Then `g` interval-dominates `f` exactly when its
maximizers dominate those of `f` in the strong set order on each such interval. Only the
reverse implication needs attainment, as `Dominates.strong_utilityChoice` shows.

Source: Quah and Strulovici (2009), Comparative statics, informativeness, and the interval
dominance order, Econometrica 77, 1949–1992 (not read; unverified) -/
theorem interval_dominance_iff (X : Set ℝ) (f g : X → ℝ)
    (hatt : ∀ x y : X, x ≤ y → (utilityChoice g (Icc x y)).Nonempty) :
    Dominates f g ↔
      ∀ x y : X, x ≤ y → Strong (utilityChoice f (Icc x y)) (utilityChoice g (Icc x y)) :=
  ⟨fun h x y _ => h.strong_utilityChoice x y, dominates_of_strong_utilityChoice hatt⟩

/-- For an interval-dominance ordered family of real objectives on a chain indexed by a
partially ordered set, the maximizer sets on every fixed closed interval are nondecreasing in
the strong set order. This applies `Dominates.strong_utilityChoice` to each comparable pair
of parameters and requires no attainment.

Source: Quah and Strulovici (2009), Comparative statics, informativeness, and the interval
dominance order, Econometrica 77, 1949–1992 (not read; unverified) -/
theorem Ordered.strong_utilityChoice {F : T → X → ℝ} (h : Ordered F) (x y : X) :
    ∀ s t, s ≤ t → Strong (utilityChoice (F s) (Icc x y)) (utilityChoice (F t) (Icc x y)) :=
  fun s t hst => (h s t hst).strong_utilityChoice x y

end IntervalComparison
