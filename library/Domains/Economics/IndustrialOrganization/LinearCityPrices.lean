/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Price equilibria in the linear city with linear transport costs

Consumers are uniformly distributed on `[0, 1]`, and each buys one unit from the firm with the lower
price plus transport cost. Two firms are at different points. Throughout, firms have common marginal
cost `c ≥ 0`, prices are nonnegative, transport costs are `t > 0` per unit distance and ties split
equally. They have a price equilibrium if and
only if two explicit inequalities hold, which say that they are far enough apart. For symmetric
locations the condition is that the distance of each firm to its end of the city is at most `1 / 4`.

## Main definitions

* `demand`: the mass of the consumers of a firm.
* `IsPriceEquilibrium`: Nash equilibria in prices that are at least `0`.

## Main statement

* `exists_isPriceEquilibrium_iff`

## References

* C. d'Aspremont, J. J. Gabszewicz and J.-F. Thisse, *On Hotelling's "Stability in competition"*,
  Econometrica 47 (1979), 1145–1150 (not read; unverified).
-/

@[expose] public section

open MeasureTheory Set

namespace Domains.Economics.IndustrialOrganization.LinearCityPrices

/-- The consumers of a firm at `l` with the price `p`, if the other firm is at `l'` and has the
price `p'`: the consumer at `x` pays `p + t * |x - l|` at the first firm. Half of the indifferent
consumers buy there. -/
noncomputable def demand (t l l' p p' : ℝ) : ℝ :=
  volume.real {x | x ∈ Icc 0 1 ∧ p + t * |x - l| < p' + t * |x - l'|} +
    volume.real {x | x ∈ Icc 0 1 ∧ p + t * |x - l| = p' + t * |x - l'|} / 2

/-- The firms are at `a` and `1 - b` and have the marginal cost `c`. Both prices are at least `0`,
and no firm gets a higher profit by another price that is at least `0`. -/
def IsPriceEquilibrium (t c a b p₁ p₂ : ℝ) : Prop :=
  0 ≤ p₁ ∧ 0 ≤ p₂ ∧
    (∀ p, 0 ≤ p → (p - c) * demand t a (1 - b) p p₂ ≤ (p₁ - c) * demand t a (1 - b) p₁ p₂) ∧
    ∀ p, 0 ≤ p → (p - c) * demand t (1 - b) a p p₁ ≤ (p₂ - c) * demand t (1 - b) a p₂ p₁

variable {t a b : ℝ}

-- The demand does not change if the city is reflected.
private theorem demand_reflect (l l' p p' : ℝ) :
    demand t (1 - l) (1 - l') p p' = demand t l l' p p' := by
  have h : ∀ r : ℝ → ℝ → Prop,
      volume.real {x | x ∈ Icc (0 : ℝ) 1 ∧ r (p + t * |x - (1 - l)|) (p' + t * |x - (1 - l')|)} =
        volume.real {x | x ∈ Icc (0 : ℝ) 1 ∧ r (p + t * |x - l|) (p' + t * |x - l'|)} := fun r => by
    have h1 := MeasurePreserving.measure_preimage_equiv (f := MeasurableEquiv.subLeft (1 : ℝ))
      (Measure.measurePreserving_sub_left volume 1)
      {x | x ∈ Icc (0 : ℝ) 1 ∧ r (p + t * |x - l|) (p' + t * |x - l'|)}
    rw [Measure.real, Measure.real, ← h1]
    congr 2
    ext x
    have h2 : ∀ l : ℝ, |1 - x - l| = |x - (1 - l)| := fun l => by
      rw [← abs_neg]
      congr 1
      ring
    have h3 : 1 - x ∈ Icc (0 : ℝ) 1 ↔ x ∈ Icc (0 : ℝ) 1 :=
      ⟨fun h => ⟨by linarith [h.2], by linarith [h.1]⟩,
        fun h => ⟨by linarith [h.2], by linarith [h.1]⟩⟩
    change _ ↔ 1 - x ∈ Icc (0 : ℝ) 1 ∧ r (p + t * |1 - x - l|) (p' + t * |1 - x - l'|)
    rw [h2, h2, h3]
    rfl
  rw [demand, demand, h (· < ·), h (· = ·)]

-- For `t > 0`, `a, b ≥ 0`, `a + b < 1`, and rival price minus own price equal to `t * e`, this is
-- the demand of the firm at `a`, if the other one is at `1 - b`.
private noncomputable def share (a b e : ℝ) : ℝ :=
  if 1 - a - b < e then 1 else if e = 1 - a - b then 1 - b / 2 else
    if -(1 - a - b) < e then (1 - b + a + e) / 2 else if e = -(1 - a - b) then a / 2 else 0

-- For `a + b < 1`, the values of `share` in the five cases.
private theorem share_spec (hab : a + b < 1) (e : ℝ) :
    (1 - a - b < e → share a b e = 1) ∧ (e = 1 - a - b → share a b e = 1 - b / 2) ∧
      (-(1 - a - b) < e → e < 1 - a - b → share a b e = (1 - b + a + e) / 2) ∧
      (e = -(1 - a - b) → share a b e = a / 2) ∧ (e < -(1 - a - b) → share a b e = 0) := by
  refine ⟨fun h => ite_eq_left h, fun h => ?_, fun h h' => ?_, fun h => ?_, fun h => ?_⟩
  · rw [share, ite_eq_right h.le.not_gt, ite_eq_left h]
  · rw [share, ite_eq_right h'.not_gt, ite_eq_right h'.ne, ite_eq_left h]
  · rw [share, ite_eq_right (by linarith), ite_eq_right (by intro h1; linarith),
      ite_eq_right h.le.not_gt, ite_eq_left h]
  · rw [share, ite_eq_right (by linarith), ite_eq_right (by intro h1; linarith),
      ite_eq_right h.not_gt, ite_eq_right h.ne]

-- For `t > 0` and `0 ≤ a`, `0 ≤ b`, `a + b < 1`, this is the demand.
private theorem demand_eq (ht : 0 < t) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b < 1) (p e : ℝ) :
    demand t a (1 - b) p (p + t * e) = share a b e := by
  -- The distances to the two firms.
  have hleft : ∀ x, x ≤ a → |x - (1 - b)| = 1 - b - x ∧ |x - a| = a - x := fun x hx =>
    ⟨by rw [abs_of_nonpos] <;> linarith, by rw [abs_of_nonpos] <;> linarith⟩
  have hmid : ∀ x, a ≤ x → x ≤ 1 - b → |x - (1 - b)| = 1 - b - x ∧ |x - a| = x - a :=
    fun x hx hx' => ⟨by rw [abs_of_nonpos] <;> linarith, abs_of_nonneg (by linarith)⟩
  have hright : ∀ x, 1 - b ≤ x → |x - (1 - b)| = x - (1 - b) ∧ |x - a| = x - a := fun x hx =>
    ⟨abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)⟩
  have hlt : ∀ x, p + t * |x - a| < p + t * e + t * |x - (1 - b)| ↔
      |x - a| < e + |x - (1 - b)| := fun x => by
    rw [add_assoc, add_lt_add_iff_left, ← mul_add, mul_lt_mul_iff_right₀ ht]
  have heq : ∀ x, p + t * |x - a| = p + t * e + t * |x - (1 - b)| ↔
      |x - a| = e + |x - (1 - b)| := fun x => by
    rw [add_assoc, add_right_inj, ← mul_add, mul_right_inj' ht.ne']
  have hvol : ∀ {S S' : Set ℝ} {u v : ℝ},
      (∀ x, x ∈ Icc (0 : ℝ) 1 ∧ |x - a| < e + |x - (1 - b)| ↔ x ∈ S) →
      (∀ x, x ∈ Icc (0 : ℝ) 1 ∧ |x - a| = e + |x - (1 - b)| ↔ x ∈ S') →
      volume.real S = u → volume.real S' = v →
        demand t a (1 - b) p (p + t * e) = u + v / 2 := by
    intro S S' u v h1 h2 h3 h4
    have h5 : {x | x ∈ Icc (0 : ℝ) 1 ∧ p + t * |x - a| < p + t * e + t * |x - (1 - b)|} = S :=
      ext fun x => (and_congr_right fun _ => hlt x).trans (h1 x)
    have h6 : {x | x ∈ Icc (0 : ℝ) 1 ∧ p + t * |x - a| = p + t * e + t * |x - (1 - b)|} = S' :=
      ext fun x => (and_congr_right fun _ => heq x).trans (h2 x)
    rw [demand, h5, h6, h3, h4]
  have hempty : volume.real (∅ : Set ℝ) = 0 := by
    rw [Measure.real, measure_empty, ENNReal.toReal_zero]
  have hcase : ∀ x, (x ≤ a ∧ |x - (1 - b)| = 1 - b - x ∧ |x - a| = a - x) ∨
      (a ≤ x ∧ x ≤ 1 - b ∧ |x - (1 - b)| = 1 - b - x ∧ |x - a| = x - a) ∨
      (1 - b ≤ x ∧ |x - (1 - b)| = x - (1 - b) ∧ |x - a| = x - a) := fun x => by
    rcases le_total x a with h | h
    · exact Or.inl ⟨h, hleft x h⟩
    · rcases le_total x (1 - b) with h' | h'
      · exact Or.inr (Or.inl ⟨h, h', hmid x h h'⟩)
      · exact Or.inr (Or.inr ⟨h', hright x h'⟩)
  obtain ⟨s1, s2, s3, s4, s5⟩ := share_spec hab e
  rcases lt_trichotomy e (1 - a - b) with h | h | h
  · rcases lt_trichotomy e (-(1 - a - b)) with h' | h' | h'
    · rw [s5 h', hvol (S := ∅) (S' := ∅) (fun x => ⟨fun hx => ?_, fun hx => hx.elim⟩)
        (fun x => ⟨fun hx => ?_, fun hx => hx.elim⟩) hempty hempty]
      · norm_num
      all_goals
        exfalso
        rcases hcase x with ⟨h1, h2, h3⟩ | ⟨h1, h1', h2, h3⟩ | ⟨h1, h2, h3⟩ <;>
          rw [h2, h3] at hx <;> linarith [hx.2]
    · rw [s4 h', hvol (S := ∅) (S' := Icc 0 a) (v := a)
        (fun x => ⟨fun hx => ?_, fun hx => hx.elim⟩)
        (fun x => ⟨fun hx => ⟨hx.1.1, ?_⟩, fun hx => ⟨⟨hx.1, by linarith [hx.2]⟩, ?_⟩⟩) hempty
        (by rw [Real.volume_real_Icc_of_le ha, sub_zero])]
      · ring
      · exfalso
        rcases hcase x with ⟨h1, h2, h3⟩ | ⟨h1, h1', h2, h3⟩ | ⟨h1, h2, h3⟩ <;>
          rw [h2, h3] at hx <;> linarith [hx.2]
      · rcases hcase x with ⟨h1, h2, h3⟩ | ⟨h1, h1', h2, h3⟩ | ⟨h1, h2, h3⟩ <;>
          rw [h2, h3] at hx <;> linarith [hx.2]
      · rw [(hleft x hx.2).1, (hleft x hx.2).2]
        linarith
    · rw [s3 h' h, hvol (S := Ico 0 ((1 - b + a + e) / 2)) (S' := {(1 - b + a + e) / 2})
        (u := (1 - b + a + e) / 2) (v := 0)
        (fun x => ⟨fun hx => ⟨hx.1.1, ?_⟩, fun hx => ⟨⟨hx.1, by linarith [hx.2]⟩, ?_⟩⟩)
        (fun x => ⟨fun hx => ?_, fun hx => ?_⟩)
        (by rw [Real.volume_real_Ico_of_le (by linarith), sub_zero])
        (by rw [Measure.real, Real.volume_singleton, ENNReal.toReal_zero])]
      · ring
      · rcases hcase x with ⟨h1, h2, h3⟩ | ⟨h1, h1', h2, h3⟩ | ⟨h1, h2, h3⟩ <;>
          rw [h2, h3] at hx <;> linarith [hx.2]
      · have h4 := hx.2
        rcases hcase x with ⟨h1, h2, h3⟩ | ⟨h1, h1', h2, h3⟩ | ⟨h1, h2, h3⟩ <;>
          rw [h2, h3] <;> linarith
      · change x = _
        rcases hcase x with ⟨h1, h2, h3⟩ | ⟨h1, h1', h2, h3⟩ | ⟨h1, h2, h3⟩ <;>
          rw [h2, h3] at hx <;> linarith [hx.2]
      · have h4 : x = (1 - b + a + e) / 2 := hx
        obtain ⟨h2, h3⟩ := hmid x (by linarith) (by linarith)
        refine ⟨⟨by linarith, by linarith⟩, ?_⟩
        rw [h2, h3]
        linarith
  · rw [s2 h, hvol (S := Ico 0 (1 - b)) (S' := Icc (1 - b) 1) (u := 1 - b) (v := b)
      (fun x => ⟨fun hx => ⟨hx.1.1, ?_⟩, fun hx => ⟨⟨hx.1, by linarith [hx.2]⟩, ?_⟩⟩)
      (fun x => ⟨fun hx => ⟨?_, hx.1.2⟩, fun hx => ⟨⟨by linarith [hx.1], hx.2⟩, ?_⟩⟩)
      (by rw [Real.volume_real_Ico_of_le (by linarith), sub_zero])
      (by rw [Real.volume_real_Icc_of_le (by linarith)]; ring)]
    · ring
    · rcases hcase x with ⟨h1, h2, h3⟩ | ⟨h1, h1', h2, h3⟩ | ⟨h1, h2, h3⟩ <;>
        rw [h2, h3] at hx <;> linarith [hx.2]
    · have h4 := hx.2
      rcases hcase x with ⟨h1, h2, h3⟩ | ⟨h1, h1', h2, h3⟩ | ⟨h1, h2, h3⟩ <;>
        rw [h2, h3] <;> linarith
    · rcases hcase x with ⟨h1, h2, h3⟩ | ⟨h1, h1', h2, h3⟩ | ⟨h1, h2, h3⟩ <;>
        rw [h2, h3] at hx <;> linarith [hx.2]
    · rw [(hright x hx.1).1, (hright x hx.1).2]
      linarith
  · rw [s1 h, hvol (S := Icc 0 1) (S' := ∅) (u := 1)
      (fun x => ⟨fun hx => hx.1, fun hx => ⟨hx, ?_⟩⟩) (fun x => ⟨fun hx => ?_, fun hx => hx.elim⟩)
      (by rw [Real.volume_real_Icc_of_le zero_le_one, sub_zero]) hempty]
    · norm_num
    · rcases hcase x with ⟨h1, h2, h3⟩ | ⟨h1, h1', h2, h3⟩ | ⟨h1, h2, h3⟩ <;>
        rw [h2, h3] <;> linarith
    · exfalso
      rcases hcase x with ⟨h1, h2, h3⟩ | ⟨h1, h1', h2, h3⟩ | ⟨h1, h2, h3⟩ <;>
        rw [h2, h3] at hx <;> linarith [hx.2]

section Game

-- Here markups are measured in the transport cost of a unit of distance. They are at least `-k`.
variable {k m n : ℝ}

-- If no other markup is better than `m`, the profit is at least `0`.
private theorem profit_nonneg (hab : a + b < 1) (hk : 0 ≤ k)
    (h : ∀ x, -k ≤ x → x * share a b (n - x) ≤ m * share a b (n - m)) :
    0 ≤ m * share a b (n - m) := by
  have h1 := h (|n| + (1 - a - b) + 1) (by linarith [abs_nonneg n])
  rwa [(share_spec hab _).2.2.2.2 (by linarith [le_abs_self n]), mul_zero] at h1

-- In an equilibrium, the other firm is not undercut by the transport cost between the firms.
private theorem not_undercut (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b < 1) (hk : 0 ≤ k) (hm : -k ≤ m)
    (h : ∀ x, -k ≤ x → x * share a b (n - x) ≤ m * share a b (n - m))
    (h' : ∀ x, -k ≤ x → x * share b a (m - x) ≤ n * share b a (m - n)) : n - m < 1 - a - b := by
  have hL : 0 < 1 - a - b := by linarith
  have hba : b + a < 1 := by linarith
  have hp := profit_nonneg hab hk h
  have hp' := profit_nonneg hba hk h'
  by_contra! hle
  rcases hle.eq_or_lt with heq | hlt
  · rw [(share_spec hab _).2.1 heq.symm] at hp h
    rw [(share_spec hba _).2.2.2.1 (by linarith)] at hp' h'
    have hm0 : 0 ≤ m := nonneg_of_mul_nonneg_left hp (by linarith)
    rcases hb.eq_or_lt with rfl | hb
    · -- The other firm gains by a slightly lower price.
      have hn : 0 < n := by linarith
      have hs : 0 < min (n / 2) (1 - a - 0) := lt_min (by linarith) hL
      have h1 := min_le_left (n / 2) (1 - a - 0)
      have h2 := min_le_right (n / 2) (1 - a - 0)
      have h3 := h' (n - min (n / 2) (1 - a - 0)) (by linarith)
      rw [(share_spec hba _).2.2.1 (by linarith) (by linarith)] at h3
      have h4 : 0 < (n - min (n / 2) (1 - a - 0)) * min (n / 2) (1 - a - 0) :=
        mul_pos (by linarith) hs
      have h5 : m = n - (1 - a - 0) := by linarith
      rw [h5] at h3
      nlinarith
    · rcases hm0.eq_or_lt with hm1 | hm1
      · -- The firm gains by a slightly higher price.
        have hs : 0 < min (1 - a - b) (1 - b) := lt_min hL (by linarith)
        have h1 := min_le_left (1 - a - b) (1 - b)
        have h2 := min_le_right (1 - a - b) (1 - b)
        have h3 := h (min (1 - a - b) (1 - b)) (by linarith)
        rw [(share_spec hab _).2.2.1 (by linarith) (by linarith), ← hm1, zero_mul] at h3
        have h4 : 0 < (1 - b + a + (n - min (1 - a - b) (1 - b))) / 2 := by linarith
        exact (mul_pos hs h4).not_ge h3
      · -- The firm gains by a slightly lower price.
        have hs : 0 < m * b / 4 := by positivity
        have h1 : m * b / 4 < m := by nlinarith
        have h2 := h (m - m * b / 4) (by linarith)
        rw [(share_spec hab _).1 (by linarith)] at h2
        linarith
  · -- The firm gains by a slightly higher price.
    have h1 := h (m + (n - m - (1 - a - b)) / 2) (by linarith)
    rw [(share_spec hab _).1 hlt, (share_spec hab _).1 (by linarith)] at h1
    linarith

-- In an equilibrium, the first-order condition holds, and no firm gains by undercutting the other
-- one.
private theorem foc (ha : 0 ≤ a) (hab : a + b < 1) (hk : 0 ≤ k)
    (h : ∀ x, -k ≤ x → x * share a b (n - x) ≤ m * share a b (n - m)) (hlt : n - m < 1 - a - b)
    (hlt' : m - n < 1 - a - b) :
    2 * m = 1 - b + a + n ∧ n - (1 - a - b) ≤ m ^ 2 / 2 := by
  have hp := profit_nonneg hab hk h
  rw [(share_spec hab (n - m)).2.2.1 (by linarith) hlt] at hp h
  have hm0 : 0 ≤ m := nonneg_of_mul_nonneg_left hp (by linarith)
  have hfoc : 2 * m = 1 - b + a + n := by
    rcases lt_trichotomy (2 * m) (1 - b + a + n) with h1 | h1 | h1
    · have hs : 0 < min ((1 - b + a + n - 2 * m) / 2) ((n - m + (1 - a - b)) / 2) :=
        lt_min (by linarith) (by linarith)
      have h2 := min_le_left ((1 - b + a + n - 2 * m) / 2) ((n - m + (1 - a - b)) / 2)
      have h3 := min_le_right ((1 - b + a + n - 2 * m) / 2) ((n - m + (1 - a - b)) / 2)
      set s := min ((1 - b + a + n - 2 * m) / 2) ((n - m + (1 - a - b)) / 2)
      have h4 := h (m + s) (by linarith)
      rw [(share_spec hab _).2.2.1 (by linarith) (by linarith)] at h4
      have h5 : 0 < s * (1 - b + a + n - 2 * m - s) := mul_pos hs (by linarith)
      nlinarith
    · exact h1
    · have hm1 : 0 < m := by linarith
      have hs : 0 < min (min ((2 * m - (1 - b + a + n)) / 2) ((1 - a - b - (n - m)) / 2)) (m / 2) :=
        lt_min (lt_min (by linarith) (by linarith)) (by linarith)
      have h2 := min_le_left (min ((2 * m - (1 - b + a + n)) / 2) ((1 - a - b - (n - m)) / 2))
        (m / 2)
      have h3 := min_le_right (min ((2 * m - (1 - b + a + n)) / 2) ((1 - a - b - (n - m)) / 2))
        (m / 2)
      have h4 := h2.trans (min_le_left _ _)
      have h5 := h2.trans (min_le_right _ _)
      set s := min (min ((2 * m - (1 - b + a + n)) / 2) ((1 - a - b - (n - m)) / 2)) (m / 2)
      have h6 := h (m - s) (by linarith)
      rw [(share_spec hab _).2.2.1 (by linarith) (by linarith)] at h6
      have h7 : 0 < s * (2 * m - (1 - b + a + n) - s) := mul_pos hs (by linarith)
      nlinarith
  refine ⟨hfoc, ?_⟩
  by_contra! h1
  have h2 := h ((n - (1 - a - b) + m ^ 2 / 2) / 2) (by nlinarith [sq_nonneg m])
  rw [(share_spec hab _).1 (by linarith)] at h2
  have h3 : m * ((1 - b + a + (n - m)) / 2) = m ^ 2 / 2 := by
    rw [show 1 - b + a + (n - m) = m by linarith]
    ring
  linarith

-- Conversely, under these two conditions every markup `x` earns at most `m ^ 2 / 2`, in units of
-- `t`. This is the profit of the markup `m` itself if the two prices differ by less than the
-- transport cost between the firms.
private theorem le_of_foc (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b < 1) (hfoc : 2 * m = 1 - b + a + n)
    (hunder : n - (1 - a - b) ≤ m ^ 2 / 2) (x : ℝ) : x * share a b (n - x) ≤ m ^ 2 / 2 := by
  obtain ⟨s1, s2, s3, s4, s5⟩ := share_spec hab (n - x)
  have h0 : 0 ≤ m ^ 2 / 2 := by positivity
  have hsq := sq_nonneg (x - m)
  rcases lt_trichotomy (n - x) (1 - a - b) with h | h | h
  · rcases lt_trichotomy (n - x) (-(1 - a - b)) with h' | h' | h'
    · rw [s5 h', mul_zero]
      exact h0
    · rw [s4 h']
      have h1 : 2 * m - x = 2 * a := by linarith
      have h2 : x * (2 * a) ≤ m ^ 2 := by
        rw [← h1]
        nlinarith
      rcases le_total 0 x with h3 | h3
      · linarith [mul_nonneg h3 ha]
      · linarith [mul_nonpos_of_nonpos_of_nonneg h3 ha]
    · rw [s3 h' h]
      rw [show (1 - b + a + (n - x)) / 2 = (2 * m - x) / 2 by linarith]
      nlinarith
  · rw [s2 h]
    rcases le_total 0 x with h3 | h3
    · linarith [mul_nonneg h3 hb]
    · linarith [mul_nonpos_of_nonpos_of_nonneg h3 (show 0 ≤ 1 - b / 2 by linarith)]
  · rw [s1 h]
    linarith

end Game

-- For `t > 0` and `0 ≤ a`, `0 ≤ b`, `a + b < 1`: an equilibrium in terms of the markups.
private theorem isPriceEquilibrium_iff (ht : 0 < t) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b < 1)
    {c m n : ℝ} : IsPriceEquilibrium t c a b (c + t * m) (c + t * n) ↔
      -(c / t) ≤ m ∧ -(c / t) ≤ n ∧
        (∀ x, -(c / t) ≤ x → x * share a b (n - x) ≤ m * share a b (n - m)) ∧
        ∀ x, -(c / t) ≤ x → x * share b a (m - x) ≤ n * share b a (m - n) := by
  have hprice : ∀ x, 0 ≤ c + t * x ↔ -(c / t) ≤ x := fun x => by
    have h1 : c + t * x = t * (x + c / t) := by
      field_simp
      ring
    rw [h1, mul_nonneg_iff_of_pos_left ht, neg_le_iff_add_nonneg]
  have h1 : ∀ x y, demand t a (1 - b) (c + t * x) (c + t * y) = share a b (y - x) := fun x y => by
    rw [← demand_eq ht ha hb hab (c + t * x) (y - x)]
    congr 1
    ring
  have h2 : ∀ x y, demand t (1 - b) a (c + t * x) (c + t * y) = share b a (y - x) := fun x y => by
    rw [← demand_eq ht hb ha (by linarith) (c + t * x) (y - x), ← demand_reflect b (1 - a),
      sub_sub_cancel]
    congr 1
    ring
  have h3 : ∀ x s, (c + t * x - c) * s = t * (x * s) := fun x s => by ring
  have hall : ∀ q : ℝ → Prop, (∀ p, 0 ≤ p → q p) ↔ ∀ x, -(c / t) ≤ x → q (c + t * x) := fun q =>
    ⟨fun h x hx => h _ ((hprice x).2 hx), fun h p hp => by
      have h4 : c + t * ((p - c) / t) = p := by
        rw [mul_div_cancel₀ _ ht.ne']
        ring
      rw [← h4]
      exact h _ ((hprice _).1 (by rwa [h4]))⟩
  rw [IsPriceEquilibrium, hprice, hprice, hall, hall]
  simp only [h1, h2, h3, mul_le_mul_iff_right₀ ht]

/-- **The theorem of d'Aspremont, Gabszewicz and Thisse.** Consumers are uniformly distributed on
$[0, 1]$, and each buys one unit. Two firms with the marginal cost $c \ge 0$ are at $a$ and $1 - b$,
where $a, b \ge 0$ and $a + b < 1$. A consumer at $x$ pays $p_1 + t |x - a|$ at the first firm and
$p_2 + t |x - (1 - b)|$ at the second one, with $t > 0$, and buys from the cheaper one; half of the
indifferent consumers buy from each. A price equilibrium is a Nash equilibrium in prices that are at
least $0$.

1. There is a price equilibrium if and only if
   $$\Bigl(1 + \frac{a - b}{3}\Bigr)^2 \ge \frac{4}{3} (a + 2 b) \quad \text{and} \quad
   \Bigl(1 + \frac{b - a}{3}\Bigr)^2 \ge \frac{4}{3} (b + 2 a).$$
2. Every price equilibrium is given by $p_1 = c + t (1 + (a - b) / 3)$ and
   $p_2 = c + t (1 - (a - b) / 3)$.
3. If $a = b$, there is a price equilibrium if and only if $a \le 1 / 4$.

So under the conditions in 1 the prices in 2 are the only price equilibrium.

Source: [C. d'Aspremont, J. J. Gabszewicz and J.-F. Thisse, *On Hotelling's "Stability in
competition"*, Econometrica 47 (1979), 1145–1150](https://doi.org/10.2307/1911955) (not read;
unverified). -/
theorem exists_isPriceEquilibrium_iff {c : ℝ} (ht : 0 < t) (hc : 0 ≤ c) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b < 1) :
    ((∃ p₁ p₂, IsPriceEquilibrium t c a b p₁ p₂) ↔
      4 / 3 * (a + 2 * b) ≤ (1 + (a - b) / 3) ^ 2 ∧
        4 / 3 * (b + 2 * a) ≤ (1 + (b - a) / 3) ^ 2) ∧
    (∀ p₁ p₂, IsPriceEquilibrium t c a b p₁ p₂ →
      p₁ = c + t * (1 + (a - b) / 3) ∧ p₂ = c + t * (1 - (a - b) / 3)) ∧
    (a = b → ((∃ p₁ p₂, IsPriceEquilibrium t c a b p₁ p₂) ↔ a ≤ 1 / 4)) := by
  have hk : 0 ≤ c / t := div_nonneg hc ht.le
  have hba : b + a < 1 := by linarith
  have hnec : ∀ p₁ p₂, IsPriceEquilibrium t c a b p₁ p₂ →
      (p₁ = c + t * (1 + (a - b) / 3) ∧ p₂ = c + t * (1 - (a - b) / 3)) ∧
        4 / 3 * (a + 2 * b) ≤ (1 + (a - b) / 3) ^ 2 ∧
          4 / 3 * (b + 2 * a) ≤ (1 + (b - a) / 3) ^ 2 := fun p₁ p₂ h => by
    have h1 : ∀ p, c + t * ((p - c) / t) = p := fun p => by
      rw [mul_div_cancel₀ _ ht.ne']
      ring
    rw [← h1 p₁, ← h1 p₂] at h ⊢
    generalize (p₁ - c) / t = m at h ⊢
    generalize (p₂ - c) / t = n at h ⊢
    obtain ⟨hm, hn, H, H'⟩ := (isPriceEquilibrium_iff ht ha hb hab).1 h
    have h2 := not_undercut ha hb hab hk hm H H'
    have h3 := not_undercut hb ha hba hk hn H' H
    obtain ⟨h4, h5⟩ := foc ha hab hk H h2 (by linarith)
    obtain ⟨h6, h7⟩ := foc hb hba hk H' h3 (by linarith)
    obtain rfl : m = 1 + (a - b) / 3 := by linarith
    obtain rfl : n = 1 - (a - b) / 3 := by linarith
    refine ⟨⟨rfl, rfl⟩, by linarith, ?_⟩
    rw [show 1 + (b - a) / 3 = 1 - (a - b) / 3 by ring]
    linarith
  have hiff : (∃ p₁ p₂, IsPriceEquilibrium t c a b p₁ p₂) ↔
      4 / 3 * (a + 2 * b) ≤ (1 + (a - b) / 3) ^ 2 ∧
        4 / 3 * (b + 2 * a) ≤ (1 + (b - a) / 3) ^ 2 := by
    refine ⟨fun ⟨p₁, p₂, h⟩ => (hnec p₁ p₂ h).2, fun ⟨h1, h2⟩ =>
      ⟨c + t * (1 + (a - b) / 3), c + t * (1 - (a - b) / 3), ?_⟩⟩
    rw [show 1 + (b - a) / 3 = 1 - (a - b) / 3 by ring] at h2
    -- The two prices differ by less than the transport cost between the firms.
    have h3 : 2 * ((b - a) / 3) < 1 - a - b := by
      by_contra! h3
      nlinarith
    have h4 : 2 * ((a - b) / 3) < 1 - a - b := by
      by_contra! h4
      nlinarith
    have h5 : (1 + (a - b) / 3) * share a b (1 - (a - b) / 3 - (1 + (a - b) / 3)) =
        (1 + (a - b) / 3) ^ 2 / 2 := by
      rw [(share_spec hab _).2.2.1 (by linarith) (by linarith)]
      ring
    have h6 : (1 - (a - b) / 3) * share b a (1 + (a - b) / 3 - (1 - (a - b) / 3)) =
        (1 - (a - b) / 3) ^ 2 / 2 := by
      rw [(share_spec hba _).2.2.1 (by linarith) (by linarith)]
      ring
    refine (isPriceEquilibrium_iff ht ha hb hab).2 ⟨by linarith, by linarith, fun x _ => ?_,
      fun x _ => ?_⟩
    · rw [h5]
      exact le_of_foc ha hb hab (by ring) (by linarith) x
    · rw [h6]
      exact le_of_foc hb ha hba (by ring) (by linarith) x
  refine ⟨hiff, fun p₁ p₂ h => (hnec p₁ p₂ h).1, fun h => ?_⟩
  rw [hiff, ← h, sub_self, zero_div]
  constructor
  · rintro ⟨h1, -⟩
    linarith
  · intro h1
    constructor <;> linarith

end Domains.Economics.IndustrialOrganization.LinearCityPrices
