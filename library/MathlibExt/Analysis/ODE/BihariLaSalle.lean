/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The Bihari–LaSalle inequality

The Bihari–LaSalle inequality is the nonlinear form of Gronwall's integral inequality. Let `u` and
`f` be continuous and nonnegative on `[a, b]`, let `w` be continuous and nondecreasing on
`[0, ∞)` and positive on `(0, ∞)`, and let `c > 0`. If
`u(t) ≤ c + ∫ₐᵗ f(s) w(u(s)) ds` for every `t ∈ [a, b]`, then, with
`G(x) = ∫_c^x ds / w(s)` for `x > 0` (strictly increasing, since `1 / w > 0` on `(0, ∞)`),
`G(u(t)) ≤ ∫ₐᵗ f(s) ds` at every `t ∈ [a, b]` with `u(t) > 0`, and `u(t) ≤ G⁻¹(∫ₐᵗ f(s) ds)` at
every `t ∈ [a, b]` where `∫ₐᵗ f(s) ds` is a value of `G` on `(0, ∞)`.

## Main results

* `integral_inv_le_integral_of_le_add_integral_mul`: the inequality in the form
  `∫_c^{u(t)} ds / w(s) ≤ ∫ₐᵗ f(s) ds` at every `t ∈ [a, b]` with `u(t) > 0`.
* `le_of_integral_inv_eq_of_le_add_integral_mul`: the bound `u(t) ≤ x` at every `t ∈ [a, b]`
  and every `x > 0` with `∫_c^x ds / w(s) = ∫ₐᵗ f(s) ds`, that is `u(t) ≤ G⁻¹(∫ₐᵗ f(s) ds)`.

## References

* I. Bihari, *A generalization of a lemma of Bellman and its application to uniqueness problems
  of differential equations*, Acta Math. Acad. Sci. Hungar. 7 (1956), 81–94 (not read;
  unverified).
* J. P. LaSalle, *Uniqueness theorems and successive approximations*, Ann. of Math. 50 (1949),
  722–730 (not read; unverified).
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped Topology

namespace MathlibExt.Analysis.ODE

/-- A function continuous on `[0, ∞)` and positive on `(0, ∞)` is nonnegative on `[0, ∞)`. -/
private lemma nonneg_of_continuousOn_Ici_of_pos {w : ℝ → ℝ} (hw : ContinuousOn w (Ici 0))
    (hwpos : ∀ x, 0 < x → 0 < w x) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ w x := by
  rcases hx.lt_or_eq with hx | rfl
  · exact (hwpos x hx).le
  · have h : Tendsto w (𝓝[>] 0) (𝓝 (w 0)) := (hw 0 self_mem_Ici).mono Ioi_subset_Ici_self
    exact ge_of_tendsto h (eventually_nhdsWithin_of_forall fun y hy => (hwpos y hy).le)

/-- `s ↦ 1 / w s` is continuous on `(0, ∞)`. -/
private lemma continuousOn_inv_Ioi {w : ℝ → ℝ} (hw : ContinuousOn w (Ici 0))
    (hwpos : ∀ x, 0 < x → 0 < w x) : ContinuousOn (fun s => (w s)⁻¹) (Ioi 0) :=
  (hw.mono Ioi_subset_Ici_self).inv₀ fun x hx => (hwpos x hx).ne'

/-- `s ↦ 1 / w s` is interval integrable between two positive numbers. -/
private lemma intervalIntegrable_inv {w : ℝ → ℝ} (hw : ContinuousOn w (Ici 0))
    (hwpos : ∀ x, 0 < x → 0 < w x) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    IntervalIntegrable (fun s => (w s)⁻¹) volume x y :=
  ((continuousOn_inv_Ioi hw hwpos).mono fun _ (hz : _ ∈ uIcc x y) =>
    lt_of_lt_of_le (lt_min hx hy) hz.1)
    |>.intervalIntegrable

/-- For `c > 0`, `x ↦ ∫_c^x ds / w(s)` has derivative `1 / w(y)` at every `y > 0`. -/
private lemma hasDerivAt_integral_inv {w : ℝ → ℝ} (hw : ContinuousOn w (Ici 0))
    (hwpos : ∀ x, 0 < x → 0 < w x) {c y : ℝ} (hc : 0 < c) (hy : 0 < y) :
    HasDerivAt (fun x => ∫ s in c..x, (w s)⁻¹) (w y)⁻¹ y :=
  intervalIntegral.integral_hasDerivAt_right (intervalIntegrable_inv hw hwpos hc hy)
    ((continuousOn_inv_Ioi hw hwpos).stronglyMeasurableAtFilter isOpen_Ioi y hy)
    ((continuousOn_inv_Ioi hw hwpos).continuousAt (Ioi_mem_nhds hy))

/-- **Bihari–LaSalle inequality** (nonlinear Gronwall inequality). Let `a, b, c` be real numbers
with `c > 0`. Let `u` and `f` be continuous and nonnegative on `[a, b]`, and let `w : ℝ → ℝ` be
continuous and nondecreasing on `[0, ∞)` and positive on `(0, ∞)` (its values on negative
numbers play no role). Suppose that `u(t) ≤ c + ∫ₐᵗ f(s) w(u(s)) ds` for every `t ∈ [a, b]`.
Then, for every `t ∈ [a, b]` with `u(t) > 0`,
`∫_c^{u(t)} ds / w(s) ≤ ∫ₐᵗ f(s) ds`.

The left side is `G(u(t))` for `G(x) = ∫_c^x ds / w(s)`: an oriented integral (negative when
`u(t) < c`) between two positive numbers of `1 / w`, which is continuous and positive on
`(0, ∞)`, so Lean's value `0` for non-integrable functions never enters. Since `G` is strictly
increasing on `(0, ∞)`, the inequality says that `u(t) ≤ G⁻¹(∫ₐᵗ f(s) ds)` whenever
`∫ₐᵗ f(s) ds` is a value of `G` on `(0, ∞)`; this is
`le_of_integral_inv_eq_of_le_add_integral_mul`. With another base point `x₀ > 0` in place of
`c`, `G` changes by the constant `∫_{x₀}^c ds / w(s)`, so the inequality reads
`G(u(t)) ≤ G(c) + ∫ₐᵗ f(s) ds` (this rewriting is not stated separately in Lean). When `a > b`
the interval is empty and there is nothing to prove.

Proof: `R(t) = c + ∫ₐᵗ f(s) w(u(s)) ds` is continuous on `[a, b]`, at least `c` and at least
`u(t)`. At every `t` in `(a, b)` it has derivative `f(t) w(u(t))`, which is at most
`f(t) w(R(t))` because `w` is nondecreasing and `f ≥ 0`. Hence `G ∘ R` has derivative at most
`f` on `(a, b)`, so `G(R(t)) ≤ G(R(a)) + ∫ₐᵗ f = ∫ₐᵗ f`, and `G(u(t)) ≤ G(R(t))` when
`u(t) > 0`.

Sources: I. Bihari, *A generalization of a lemma of Bellman and its application to uniqueness
problems of differential equations*, Acta Math. Acad. Sci. Hungar. 7 (1956), 81–94 (not read;
unverified); J. P. LaSalle, *Uniqueness theorems and successive approximations*, Ann. of Math.
50 (1949), 722–730 (not read; unverified). -/
theorem integral_inv_le_integral_of_le_add_integral_mul {u f w : ℝ → ℝ} {a b c : ℝ}
    (hu : ContinuousOn u (Icc a b)) (hu0 : ∀ t ∈ Icc a b, 0 ≤ u t)
    (hf : ContinuousOn f (Icc a b)) (hf0 : ∀ t ∈ Icc a b, 0 ≤ f t)
    (hw : ContinuousOn w (Ici 0)) (hwm : MonotoneOn w (Ici 0)) (hwpos : ∀ x, 0 < x → 0 < w x)
    (hc : 0 < c) (h : ∀ t ∈ Icc a b, u t ≤ c + ∫ s in a..t, f s * w (u s)) :
    ∀ t ∈ Icc a b, 0 < u t → ∫ s in c..u t, (w s)⁻¹ ≤ ∫ s in a..t, f s := by
  intro t ht hut
  have hab : a ≤ b := ht.1.trans ht.2
  have ha : a ∈ Icc a b := ⟨le_rfl, hab⟩
  -- The integrand `g = f · (w ∘ u)` of the hypothesis.
  have hg : ContinuousOn (fun s => f s * w (u s)) (Icc a b) :=
    hf.mul (hw.comp hu fun s hs => hu0 s hs)
  have hg0 : ∀ s ∈ Icc a b, 0 ≤ f s * w (u s) := fun s hs =>
    mul_nonneg (hf0 s hs) (nonneg_of_continuousOn_Ici_of_pos hw hwpos (hu0 s hs))
  -- The majorant `R`.
  set R : ℝ → ℝ := fun t => c + ∫ s in a..t, f s * w (u s) with hR
  have hRc : ContinuousOn R (Icc a b) := by
    have := intervalIntegral.continuousOn_primitive_interval (μ := volume) (a := a) (b := b)
      (f := fun s => f s * w (u s)) (by rw [uIcc_of_le hab]; exact hg.integrableOn_Icc)
    rw [uIcc_of_le hab] at this
    exact continuousOn_const.add this
  have hRpos : ∀ s ∈ Icc a b, 0 < R s := fun s hs =>
    add_pos_of_pos_of_nonneg hc
      (intervalIntegral.integral_nonneg hs.1 fun r hr => hg0 r ⟨hr.1, hr.2.trans hs.2⟩)
  have hRd : ∀ x ∈ Ioo a b, HasDerivAt R (f x * w (u x)) x := fun x hx =>
    (intervalIntegral.integral_hasDerivAt_right
      (hg.mono (uIcc_subset_Icc ha (Ioo_subset_Icc_self hx))).intervalIntegrable
      ((hg.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo x hx)
      (hg.continuousAt (Icc_mem_nhds hx.1 hx.2))).const_add c
  -- On `(a, t)`, `G ∘ R` has derivative at most `f`.
  set G : ℝ → ℝ := fun x => ∫ s in c..x, (w s)⁻¹ with hG
  have hGc : ContinuousOn G (Ioi 0) := fun y hy =>
    (hasDerivAt_integral_inv hw hwpos hc hy).continuousAt.continuousWithinAt
  have hsub : Icc a t ⊆ Icc a b := Icc_subset_Icc_right ht.2
  have hGR : G (R t) - G (R a) ≤ ∫ s in a..t, f s := by
    refine intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le ht.1
      (hGc.comp (hRc.mono hsub) fun s hs => hRpos s (hsub hs))
      (fun x hx => ((hasDerivAt_integral_inv hw hwpos hc (hRpos x (Ioo_subset_Icc_self
        ⟨hx.1, hx.2.trans_le ht.2⟩))).comp x (hRd x ⟨hx.1, hx.2.trans_le ht.2⟩)).hasDerivWithinAt)
      (hf.mono hsub).integrableOn_Icc fun x hx => ?_
    have hx' : x ∈ Icc a b := Ioo_subset_Icc_self ⟨hx.1, hx.2.trans_le ht.2⟩
    have hwR : 0 < w (R x) := hwpos _ (hRpos x hx')
    have huR : u x ≤ R x := h x hx'
    have hmono : w (u x) ≤ w (R x) :=
      hwm (show (0 : ℝ) ≤ u x from hu0 x hx') (show (0 : ℝ) ≤ R x from (hRpos x hx').le) huR
    calc (w (R x))⁻¹ * (f x * w (u x)) ≤ (w (R x))⁻¹ * (f x * w (R x)) := by
          gcongr
          exact hf0 x hx'
      _ = f x := by field_simp
  have hRa : R a = c := by simp [hR]
  rw [hRa] at hGR
  simp only [hG, intervalIntegral.integral_same, sub_zero] at hGR
  -- `G (u t) ≤ G (R t)`, since `G` is nondecreasing on `(0, ∞)`.
  have huR : u t ≤ R t := h t ht
  have hRt : 0 < R t := hRpos t ht
  have hdiff : (∫ s in c..R t, (w s)⁻¹) - ∫ s in c..u t, (w s)⁻¹ = ∫ s in u t..R t, (w s)⁻¹ :=
    intervalIntegral.integral_interval_sub_left (intervalIntegrable_inv hw hwpos hc hRt)
      (intervalIntegrable_inv hw hwpos hc hut)
  have hnonneg : 0 ≤ ∫ s in u t..R t, (w s)⁻¹ :=
    intervalIntegral.integral_nonneg huR fun s hs => (inv_pos.2 (hwpos s (hut.trans_le hs.1))).le
  linarith

/-- **Bihari–LaSalle inequality, inverse form.** Under the hypotheses of
`integral_inv_le_integral_of_le_add_integral_mul` (`c > 0`; `u` and `f` continuous and
nonnegative on `[a, b]`; `w` continuous and nondecreasing on `[0, ∞)` and positive on
`(0, ∞)`; `u(t) ≤ c + ∫ₐᵗ f(s) w(u(s)) ds` for every `t ∈ [a, b]`), let `t ∈ [a, b]` and let
`x > 0` satisfy `∫_c^x ds / w(s) = ∫ₐᵗ f(s) ds`. Then `u(t) ≤ x`.

With `G(x) = ∫_c^x ds / w(s)`, strictly increasing on `(0, ∞)`, such an `x` is the unique
`x = G⁻¹(∫ₐᵗ f(s) ds) = G⁻¹(G(c) + ∫ₐᵗ f(s) ds)`, so this is the bound
`u(t) ≤ G⁻¹(G(c) + ∫ₐᵗ f(s) ds)` at every `t ∈ [a, b]` where `∫ₐᵗ f(s) ds` lies in the range
of `G` on `(0, ∞)`. As `G` is continuous with `G(c) = 0` and `∫ₐᵗ f(s) ds ≥ 0`, that range
condition means `∫ₐᵗ f(s) ds < ∫_c^∞ ds / w(s)` (the improper integral may be infinite); this
description of the range is not proved in Lean, where the hypothesis is the existence of `x`.
When `u(t) = 0` the conclusion holds trivially since `x > 0`.

Sources: I. Bihari, *A generalization of a lemma of Bellman and its application to uniqueness
problems of differential equations*, Acta Math. Acad. Sci. Hungar. 7 (1956), 81–94 (not read;
unverified); J. P. LaSalle, *Uniqueness theorems and successive approximations*, Ann. of Math.
50 (1949), 722–730 (not read; unverified). -/
theorem le_of_integral_inv_eq_of_le_add_integral_mul {u f w : ℝ → ℝ} {a b c : ℝ}
    (hu : ContinuousOn u (Icc a b)) (hu0 : ∀ t ∈ Icc a b, 0 ≤ u t)
    (hf : ContinuousOn f (Icc a b)) (hf0 : ∀ t ∈ Icc a b, 0 ≤ f t)
    (hw : ContinuousOn w (Ici 0)) (hwm : MonotoneOn w (Ici 0)) (hwpos : ∀ x, 0 < x → 0 < w x)
    (hc : 0 < c) (h : ∀ t ∈ Icc a b, u t ≤ c + ∫ s in a..t, f s * w (u s))
    {t x : ℝ} (ht : t ∈ Icc a b) (hx : 0 < x)
    (hGx : ∫ s in c..x, (w s)⁻¹ = ∫ s in a..t, f s) : u t ≤ x := by
  by_contra hlt'
  have hlt : x < u t := not_le.mp hlt'
  have hut : 0 < u t := hx.trans hlt
  have hle := integral_inv_le_integral_of_le_add_integral_mul hu hu0 hf hf0 hw hwm hwpos hc h t ht
    hut
  have hdiff : (∫ s in c..u t, (w s)⁻¹) - ∫ s in c..x, (w s)⁻¹ = ∫ s in x..u t, (w s)⁻¹ :=
    intervalIntegral.integral_interval_sub_left (intervalIntegrable_inv hw hwpos hc hut)
      (intervalIntegrable_inv hw hwpos hc hx)
  have hpos : 0 < ∫ s in x..u t, (w s)⁻¹ :=
    intervalIntegral.intervalIntegral_pos_of_pos_on (intervalIntegrable_inv hw hwpos hx hut)
      (fun s hs => inv_pos.2 (hwpos s (hx.trans hs.1))) hlt
  linarith

end MathlibExt.Analysis.ODE
