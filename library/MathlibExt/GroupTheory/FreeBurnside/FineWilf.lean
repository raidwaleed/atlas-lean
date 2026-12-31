/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.List.PeriodicityLemma
import Mathlib.Tactic

/-!
# Common prefixes of two powers

If a common prefix of a power of `x` and a power of `y` has length at least
`|x| + |y| - gcd(|x|, |y|)`, then `x` and `y` are powers of a common word (Fine and Wilf).
-/

@[expose] public section

namespace MathlibExt.GroupTheory.FreeBurnside.Internal

variable {α : Type*}

/- The power `x ^ k` of a word `x` has length `k * |x|`. -/
theorem length_flatten_replicate (k : ℕ) (x : List α) :
    (List.replicate k x).flatten.length = k * x.length := by
  induction k with
  | zero => simp
  | succ k ih => rw [List.replicate_succ, List.flatten_cons, List.length_append, ih]; ring

/- The power `x ^ N` of a word `x` has the period `|x|`. -/
theorem hasPeriod_flatten_replicate (x : List α) (N : ℕ) :
    (List.replicate N x).flatten.HasPeriod x.length := by
  rw [List.hasPeriod_iff_getElem?]
  intro i hi
  obtain _ | N := N
  · simp at hi
  rw [length_flatten_replicate] at hi
  have h1 : (List.replicate (N + 1) x).flatten = x ++ (List.replicate N x).flatten := by
    simp [List.replicate_succ]
  have h2 : (List.replicate (N + 1) x).flatten = (List.replicate N x).flatten ++ x := by
    rw [List.replicate_succ', List.flatten_append]; simp
  have hi' : i < N * x.length := by
    have : (N + 1) * x.length - x.length = N * x.length := by
      rw [add_mul, one_mul, Nat.add_sub_cancel]
    omega
  calc (List.replicate (N + 1) x).flatten[i]? = (List.replicate N x).flatten[i]? := by
        rw [h2, List.getElem?_append_left (by rw [length_flatten_replicate]; exact hi')]
    _ = _ := by
        rw [h1, List.getElem?_append_right (by omega)]
        congr 1; omega

/- A word of length `k * d` with the period `d` is the `k`-th power of its prefix of length `d`. -/
theorem eq_flatten_replicate_of_hasPeriod {d : ℕ} :
    ∀ (k : ℕ) (w : List α), w.length = k * d → w.HasPeriod d →
      w = (List.replicate k (w.take d)).flatten := by
  intro k
  induction k with
  | zero => intro w hw _; simp at hw; simp [hw]
  | succ k ih =>
    intro w hw hper
    have hdw : d ≤ w.length := by rw [hw]; nlinarith
    have hdrop : (w.drop d).HasPeriod d := hper.infix (List.drop_suffix _ _).isInfix
    have hpre : w.drop d <+: w := hper.drop_prefix d
    have hlen : (w.drop d).length = k * d := by rw [List.length_drop, hw]; ring_nf; omega
    have e := ih (w.drop d) hlen hdrop
    have e' : w.drop d = (List.replicate k (w.take d)).flatten := by
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · simp only [List.replicate_zero, List.flatten_nil]
        rw [List.drop_eq_nil_iff]
        rw [List.length_drop] at hlen
        omega
      · have htake : (w.drop d).take d = w.take d := by
          have h1 : (w.drop d).take d <+: w := (List.take_prefix d _).trans hpre
          rw [List.prefix_iff_eq_take] at h1
          rw [h1, List.length_take, min_eq_left (by rw [hlen]; nlinarith)]
        rw [htake] at e
        exact e
    conv_lhs => rw [← List.take_append_drop d w]
    rw [e', List.replicate_succ, List.flatten_cons]

private theorem take_eq_of_prefix_flatten_replicate {x c : List α} {N : ℕ} (hx : x ≠ [])
    (hc : c <+: (List.replicate N x).flatten) (hlen : x.length ≤ c.length) :
    c.take x.length = x := by
  have hxpos : 0 < x.length := List.length_pos_iff.mpr hx
  have hN : 1 ≤ N := by
    have := hc.length_le
    rw [length_flatten_replicate] at this
    rcases Nat.eq_zero_or_pos N with rfl | h
    · rw [zero_mul] at this
      omega
    · exact h
  obtain ⟨N, rfl⟩ := Nat.exists_eq_add_of_le' hN
  have h1 : c = ((List.replicate (N + 1) x).flatten).take c.length :=
    List.prefix_iff_eq_take.mp hc
  rw [h1, List.take_take, min_eq_left hlen, List.replicate_succ, List.flatten_cons,
    List.take_left' rfl]

/- **Common prefixes of two powers** (Fine and Wilf). If a common prefix of a power of a nonempty
word `x` and a power of a nonempty word `y` has length at least `|x| + |y| - gcd(|x|, |y|)`, then
`x` and `y` are powers of one word. -/
theorem exists_eq_flatten_replicate_of_common_prefix {x y c : List α} {N M : ℕ}
    (hx : x ≠ []) (hy : y ≠ [])
    (hcx : c <+: (List.replicate N x).flatten) (hcy : c <+: (List.replicate M y).flatten)
    (hlen : x.length + y.length - x.length.gcd y.length ≤ c.length) :
    ∃ z : List α, x = (List.replicate (x.length / z.length) z).flatten ∧
      y = (List.replicate (y.length / z.length) z).flatten := by
  have hxpos : 0 < x.length := List.length_pos_iff.mpr hx
  have hypos : 0 < y.length := List.length_pos_iff.mpr hy
  set d := x.length.gcd y.length with hd
  have hdpos : 0 < d := Nat.gcd_pos_of_pos_left _ hxpos
  have hdx : d ∣ x.length := Nat.gcd_dvd_left _ _
  have hdy : d ∣ y.length := Nat.gcd_dvd_right _ _
  have hdle_y : d ≤ y.length := Nat.le_of_dvd hypos hdy
  have hdle_x : d ≤ x.length := Nat.le_of_dvd hxpos hdx
  have hcper : c.HasPeriod d :=
    ((hasPeriod_flatten_replicate x N).infix hcx.isInfix).gcd
      ((hasPeriod_flatten_replicate y M).infix hcy.isInfix) hlen
  have hxc : c.take x.length = x := take_eq_of_prefix_flatten_replicate hx hcx (by omega)
  have hyc : c.take y.length = y := take_eq_of_prefix_flatten_replicate hy hcy (by omega)
  have hzlen : (c.take d).length = d := by rw [List.length_take]; omega
  refine ⟨c.take d, ?_, ?_⟩
  · have hper : x.HasPeriod d := hcper.infix (hxc ▸ (List.take_prefix _ _).isInfix)
    have e := eq_flatten_replicate_of_hasPeriod (x.length / d) x
      (Nat.div_mul_cancel hdx).symm hper
    have ht : x.take d = c.take d := by rw [← hxc, List.take_take, min_eq_left hdle_x]
    rw [hzlen, ← ht]
    exact e
  · have hper : y.HasPeriod d := hcper.infix (hyc ▸ (List.take_prefix _ _).isInfix)
    have e := eq_flatten_replicate_of_hasPeriod (y.length / d) y
      (Nat.div_mul_cancel hdy).symm hper
    have ht : y.take d = c.take d := by rw [← hyc, List.take_take, min_eq_left hdle_y]
    rw [hzlen, ← ht]
    exact e

end MathlibExt.GroupTheory.FreeBurnside.Internal
