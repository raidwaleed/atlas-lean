/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.NumberTheory.Real.GoldenRatio
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Local convergence and order of the secant method

When `f xₙ ≠ f xₙ₊₁`, the secant method for `f : ℝ → ℝ` takes as next iterate the zero of the
line through the last two points of the graph:
`xₙ₊₂ = xₙ₊₁ - f xₙ₊₁ * (xₙ₊₁ - xₙ) / (f xₙ₊₁ - f xₙ)`. When the two values agree, the same
formula returns `xₙ₊₁`, by Lean's convention `a / 0 = 0`. Let `f` be twice
continuously differentiable near a simple root `p` (`f p = 0`, `f' p ≠ 0`, writing `f'` for
`deriv f`) and write `eₙ = xₙ - p`.

## Main results

* `secant_local_convergence`: there are `δ > 0` and `C ≥ 0` such that from any two distinct starting
  points in `(p - δ, p + δ)` the iterates stay in that interval, every step is a genuine secant step
  until an iterate equals `p`, `|eₙ₊₂| ≤ C |eₙ₊₁| |eₙ|`, `|eₙ₊₂| ≤ |eₙ₊₁| / 2`, and `xₙ → p`.
* `secant_error_ratio`: if the iterates converge to `p` without reaching it, then
  `eₙ₊₂ / (eₙ₊₁ eₙ) → f'' p / (2 f' p)`.
* `secant_order`: if moreover `f'' p ≠ 0`, then `|eₙ₊₁| / |eₙ| ^ φ → |f'' p / (2 f' p)| ^ (φ - 1)`
  with `φ = (1 + √5) / 2` the golden ratio, so the order of convergence is `φ`.
* `secant_method_golden_ratio_order` combines local convergence with the conditional order
  limit: near a simple root with `f'' p ≠ 0`, iterates from distinct starting points close to
  `p` converge to `p`, and if no iterate equals `p` the last limit holds.

When `xₙ`, `xₙ₊₁` and `p` are pairwise distinct and `f xₙ ≠ f xₙ₊₁`,
`eₙ₊₂ = eₙ₊₁ eₙ f[xₙ₊₁, xₙ, p] / f[xₙ₊₁, xₙ]` with divided differences. For distinct nodes near
`p`, the mean value theorem gives `f[a, b] = f' η`, and Rolle's theorem (twice for an auxiliary
function vanishing at the three nodes, then once for its derivative) gives
`2 f[a, b, c] = f'' ξ`, for points `η`, `ξ` between the nodes. Under the hypotheses of
`secant_order`, `zₙ = log |eₙ₊₁| - φ log |eₙ|` satisfies
`zₙ₊₁ = (1 - φ) zₙ + log |eₙ₊₂ / (eₙ₊₁ eₙ)|`, an affine recurrence with `|1 - φ| < 1`, whose
limit gives the order.

`MathlibExt/Analysis/Calculus/DividedDifference.lean` proves the mean value theorem for divided
differences of order `k`, for functions `k` times differentiable on all of `ℝ`; the private
versions here need the first and second derivatives only on an interval around the nodes.

## References

* K. E. Atkinson, *An Introduction to Numerical Analysis*, 2nd ed., Wiley, 1989, §2.3
  (not read; unverified).
-/

open Filter Set
open scoped Topology

namespace MathlibExt.Analysis.Numerical.SecantMethod

/-- One step of the secant method for `f`, from the previous point `x` and the current point
`y`: the value `y - f y * (y - x) / (f y - f x)`. When `f y ≠ f x`, this is the zero of the
line through `(x, f x)` and `(y, f y)`; when `f y = f x`, Lean's convention `a / 0 = 0` makes
the step return `y`. -/
@[expose] public noncomputable def secantStep (f : ℝ → ℝ) (x y : ℝ) : ℝ :=
  y - f y * (y - x) / (f y - f x)

/-- The secant iterates of `f` from the starting points `x₀` and `x₁`:
`secantSeq f x₀ x₁ (n + 2) = secantStep f (secantSeq f x₀ x₁ n) (secantSeq f x₀ x₁ (n + 1))`. -/
@[expose] public noncomputable def secantSeq (f : ℝ → ℝ) (x₀ x₁ : ℝ) : ℕ → ℝ
  | 0 => x₀
  | 1 => x₁
  | n + 2 => secantStep f (secantSeq f x₀ x₁ n) (secantSeq f x₀ x₁ (n + 1))

private theorem secantSeq_add_two (f : ℝ → ℝ) (x₀ x₁ : ℝ) (n : ℕ) :
    secantSeq f x₀ x₁ (n + 2) =
      secantStep f (secantSeq f x₀ x₁ n) (secantSeq f x₀ x₁ (n + 1)) := rfl

/-- The second divided difference `f[a, b, c]` of three pairwise distinct nodes, in symmetric
form. At repeated nodes the expression uses Lean's `a / 0 = 0`. -/
private noncomputable def dd2 (f : ℝ → ℝ) (a b c : ℝ) : ℝ :=
  f a / ((a - b) * (a - c)) + f b / ((b - a) * (b - c)) + f c / ((c - a) * (c - b))

private theorem dd2_swap12 (f : ℝ → ℝ) (a b c : ℝ) : dd2 f a b c = dd2 f b a c := by
  simp only [dd2]; ring

private theorem dd2_swap23 (f : ℝ → ℝ) (a b c : ℝ) : dd2 f a b c = dd2 f a c b := by
  simp only [dd2]; ring

/-- Mean value theorem for the second divided difference, sorted points. -/
private theorem dd2_mvt_sorted {f f' f'' : ℝ → ℝ} {a b c : ℝ} (hab : a < b) (hbc : b < c)
    (hf : ∀ x ∈ Icc a c, HasDerivAt f (f' x) x)
    (hf' : ∀ x ∈ Icc a c, HasDerivAt f' (f'' x) x) :
    ∃ ξ ∈ Ioo a c, f'' ξ = 2 * dd2 f a b c := by
  set K := dd2 f a b c with hK
  set s := (f b - f a) / (b - a) with hs
  set F : ℝ → ℝ := fun x => f x - f a - s * (x - a) - K * ((x - a) * (x - b)) with hFdef
  set F' : ℝ → ℝ := fun x => f' x - s - K * (2 * x - a - b) with hF'def
  have hF : ∀ x ∈ Icc a c, HasDerivAt F (F' x) x := by
    intro x hx
    have h1 := (hasDerivAt_id x).sub_const a
    have h2 := (hasDerivAt_id x).sub_const b
    have := (((hf x hx).sub_const (f a)).sub (h1.const_mul s)).sub ((h1.mul h2).const_mul K)
    refine HasDerivAt.congr_deriv (f := F) this ?_
    simp only [F', id]
    ring
  have hF2 : ∀ x ∈ Icc a c, HasDerivAt F' (f'' x - K * 2) x := by
    intro x hx
    have := (((hf' x hx).sub_const s).sub
      ((((hasDerivAt_id x).const_mul 2).sub_const a).sub_const b |>.const_mul K))
    refine HasDerivAt.congr_deriv (f := F') this ?_
    simp
  have hab' : b - a ≠ 0 := sub_ne_zero.mpr hab.ne'
  have hbc' : c - b ≠ 0 := sub_ne_zero.mpr hbc.ne'
  have hac' : c - a ≠ 0 := sub_ne_zero.mpr (hab.trans hbc).ne'
  have hFa : F a = 0 := by simp [F]
  have hFb : F b = 0 := by
    simp only [F, hs]
    field_simp
    ring
  have hFc : F c = 0 := by
    simp only [F, hs, hK, dd2]
    have h1 : a - b ≠ 0 := sub_ne_zero.mpr hab.ne
    have h2 : a - c ≠ 0 := sub_ne_zero.mpr (hab.trans hbc).ne
    have h3 : b - c ≠ 0 := sub_ne_zero.mpr hbc.ne
    field_simp
    ring
  have hcont : ∀ {u v : ℝ}, a ≤ u → v ≤ c → ContinuousOn F (Icc u v) := by
    intro u v hu hv x hx
    exact (hF x ⟨hu.trans hx.1, hx.2.trans hv⟩).continuousAt.continuousWithinAt
  obtain ⟨s1, hs1, hs1'⟩ := exists_hasDerivAt_eq_zero hab (hcont le_rfl hbc.le)
    (hFa.trans hFb.symm) (fun x hx => hF x ⟨hx.1.le, hx.2.le.trans hbc.le⟩)
  obtain ⟨s2, hs2, hs2'⟩ := exists_hasDerivAt_eq_zero hbc (hcont hab.le le_rfl)
    (hFb.trans hFc.symm) (fun x hx => hF x ⟨hab.le.trans hx.1.le, hx.2.le⟩)
  have h12 : s1 < s2 := hs1.2.trans hs2.1
  have hcont' : ContinuousOn F' (Icc s1 s2) := by
    intro x hx
    exact (hF2 x ⟨hs1.1.le.trans hx.1, hx.2.trans hs2.2.le⟩).continuousAt.continuousWithinAt
  obtain ⟨ξ, hξ, hξ'⟩ := exists_hasDerivAt_eq_zero h12 hcont' (hs1'.trans hs2'.symm)
    (fun x hx => hF2 x ⟨hs1.1.le.trans hx.1.le, hx.2.le.trans hs2.2.le⟩)
  exact ⟨ξ, ⟨hs1.1.trans hξ.1, hξ.2.trans hs2.2⟩, by linarith⟩

/-- Mean value theorem for the second divided difference of three distinct points. -/
private theorem dd2_mvt {f f' f'' : ℝ → ℝ} {a b c l r : ℝ}
    (ha : a ∈ Ioo l r) (hb : b ∈ Ioo l r) (hc : c ∈ Ioo l r)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hf : ∀ x ∈ Ioo l r, HasDerivAt f (f' x) x)
    (hf' : ∀ x ∈ Ioo l r, HasDerivAt f' (f'' x) x) :
    ∃ ξ, min a (min b c) < ξ ∧ ξ < max a (max b c) ∧ f'' ξ = 2 * dd2 f a b c := by
  have key : ∀ {u v w : ℝ}, u ∈ Ioo l r → w ∈ Ioo l r → u < v → v < w →
      ∃ ξ ∈ Ioo u w, f'' ξ = 2 * dd2 f u v w := fun hu hw huv hvw =>
    dd2_mvt_sorted huv hvw (fun x hx => hf x ⟨hu.1.trans_le hx.1, hx.2.trans_lt hw.2⟩)
      (fun x hx => hf' x ⟨hu.1.trans_le hx.1, hx.2.trans_lt hw.2⟩)
  rcases hab.lt_or_gt with h1 | h1 <;> rcases hac.lt_or_gt with h2 | h2 <;>
    rcases hbc.lt_or_gt with h3 | h3
  · obtain ⟨ξ, hξ, e⟩ := key ha hc h1 h3
    exact ⟨ξ, by simp [min_lt_iff, hξ.1], by simp [lt_max_iff, hξ.2], e⟩
  · obtain ⟨ξ, hξ, e⟩ := key ha hb h2 h3
    refine ⟨ξ, by simp [min_lt_iff, hξ.1], by simp [lt_max_iff, hξ.2], ?_⟩
    rw [e, dd2_swap23]
  · exact absurd (h1.trans h3) (not_lt.mpr h2.le)
  · obtain ⟨ξ, hξ, e⟩ := key hc hb h2 h1
    refine ⟨ξ, by simp [min_lt_iff, hξ.1], by simp [lt_max_iff, hξ.2], ?_⟩
    rw [e]; simp only [dd2]; ring
  · obtain ⟨ξ, hξ, e⟩ := key hb hc h1 h2
    refine ⟨ξ, by simp [min_lt_iff, hξ.1], by simp [lt_max_iff, hξ.2], ?_⟩
    rw [e, dd2_swap12]
  · exact absurd (h3.trans h1) (not_lt.mpr h2.le)
  · obtain ⟨ξ, hξ, e⟩ := key hb ha h3 h2
    refine ⟨ξ, by simp [min_lt_iff, hξ.1], by simp [lt_max_iff, hξ.2], ?_⟩
    rw [e]; simp only [dd2]; ring
  · obtain ⟨ξ, hξ, e⟩ := key hc ha h3 h1
    refine ⟨ξ, by simp [min_lt_iff, hξ.1], by simp [lt_max_iff, hξ.2], ?_⟩
    rw [e]; simp only [dd2]; ring

/-- Mean value theorem for the slope between two distinct points. -/
private theorem slope_mvt {f f' : ℝ → ℝ} {a b l r : ℝ}
    (ha : a ∈ Ioo l r) (hb : b ∈ Ioo l r) (hab : a ≠ b)
    (hf : ∀ x ∈ Ioo l r, HasDerivAt f (f' x) x) :
    ∃ η, min a b < η ∧ η < max a b ∧ f' η = (f b - f a) / (b - a) := by
  rcases hab.lt_or_gt with h | h
  · obtain ⟨η, hη, e⟩ := exists_hasDerivAt_eq_slope f f' h
      (fun x hx => (hf x ⟨ha.1.trans_le hx.1, hx.2.trans_lt hb.2⟩).continuousAt.continuousWithinAt)
      (fun x hx => hf x ⟨ha.1.trans hx.1, hx.2.trans hb.2⟩)
    exact ⟨η, by simp [min_lt_iff, hη.1], by simp [lt_max_iff, hη.2], e⟩
  · obtain ⟨η, hη, e⟩ := exists_hasDerivAt_eq_slope f f' h
      (fun x hx => (hf x ⟨hb.1.trans_le hx.1, hx.2.trans_lt ha.2⟩).continuousAt.continuousWithinAt)
      (fun x hx => hf x ⟨hb.1.trans hx.1, hx.2.trans ha.2⟩)
    refine ⟨η, by simp [min_lt_iff, hη.1], by simp [lt_max_iff, hη.2], ?_⟩
    rw [e, ← neg_sub b a, ← neg_sub (f b) (f a), neg_div_neg_eq]

/-- The secant error identity `e₂ = e₁ e₀ f[x₁, x₀, p] / f[x₁, x₀]`. -/
private theorem secantStep_sub {f : ℝ → ℝ} {p a b : ℝ} (hp : f p = 0) (hab : a ≠ b)
    (ha : a ≠ p) (hb : b ≠ p) (hfab : f b - f a ≠ 0) :
    secantStep f a b - p = (b - p) * (a - p) * dd2 f b a p / ((f b - f a) / (b - a)) := by
  have h1 : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  have h2 : a - p ≠ 0 := sub_ne_zero.mpr ha
  have h3 : b - p ≠ 0 := sub_ne_zero.mpr hb
  have h4 : a - b ≠ 0 := sub_ne_zero.mpr hab
  have h5 : p - a ≠ 0 := sub_ne_zero.mpr ha.symm
  have h6 : p - b ≠ 0 := sub_ne_zero.mpr hb.symm
  simp only [secantStep, dd2, hp]
  field_simp
  ring

/-- Near `p`, `f` is `C²` on an open interval, with `HasDerivAt` facts for `f` and `f'`. -/
private theorem exists_Ioo {f : ℝ → ℝ} {p : ℝ} (hf : ContDiffAt ℝ 2 f p) :
    ∃ ε > 0, (∀ x ∈ Ioo (p - ε) (p + ε), HasDerivAt f (deriv f x) x ∧
      HasDerivAt (deriv f) (deriv (deriv f) x) x) ∧
      ContinuousOn (deriv (deriv f)) (Ioo (p - ε) (p + ε)) := by
  obtain ⟨u, hu, -, hfu⟩ := ContDiffWithinAt.contDiffOn (m := 2) le_rfl (by simp) hf
  rw [insert_eq_of_mem (mem_univ _), nhdsWithin_univ] at hu
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hu
  refine ⟨ε, hε, ?_⟩
  have hI : Ioo (p - ε) (p + ε) ⊆ u := by
    rw [← Real.ball_eq_Ioo]; exact hball
  have h2 : ContDiffOn ℝ (1 + 1) f (Ioo (p - ε) (p + ε)) := hfu.mono hI
  rw [contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo] at h2
  obtain ⟨hd1, -, h1⟩ := h2
  have h1' : ContDiffOn ℝ (0 + 1) (deriv f) (Ioo (p - ε) (p + ε)) := by simpa using h1
  rw [contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo] at h1'
  obtain ⟨hd2, -, h0⟩ := h1'
  refine ⟨fun x hx => ⟨?_, ?_⟩, h0.continuousOn⟩
  · exact (hd1.differentiableAt (isOpen_Ioo.mem_nhds hx)).hasDerivAt
  · exact (hd2.differentiableAt (isOpen_Ioo.mem_nhds hx)).hasDerivAt

private theorem mem_Ioo_iff_abs {p δ x : ℝ} : x ∈ Ioo (p - δ) (p + δ) ↔ |x - p| < δ := by
  rw [abs_sub_lt_iff, mem_Ioo]
  constructor
  · rintro ⟨h1, h2⟩; constructor <;> linarith
  · rintro ⟨h1, h2⟩; constructor <;> linarith

private theorem between_mem {a b l r η : ℝ} (ha : a ∈ Ioo l r) (hb : b ∈ Ioo l r)
    (h1 : min a b < η) (h2 : η < max a b) : η ∈ Ioo l r := by
  rcases le_total a b with h | h
  · rw [min_eq_left h] at h1; rw [max_eq_right h] at h2
    exact ⟨ha.1.trans h1, h2.trans hb.2⟩
  · rw [min_eq_right h] at h1; rw [max_eq_left h] at h2
    exact ⟨hb.1.trans h1, h2.trans ha.2⟩

private theorem between3_mem {a b c l r ξ : ℝ} (ha : a ∈ Ioo l r) (hb : b ∈ Ioo l r)
    (hc : c ∈ Ioo l r) (h1 : min a (min b c) < ξ) (h2 : ξ < max a (max b c)) : ξ ∈ Ioo l r := by
  refine ⟨?_, ?_⟩
  · rcases min_lt_iff.mp h1 with h | h
    · exact ha.1.trans h
    · rcases min_lt_iff.mp h with h | h
      · exact hb.1.trans h
      · exact hc.1.trans h
  · rcases lt_max_iff.mp h2 with h | h
    · exact h.trans ha.2
    · rcases lt_max_iff.mp h with h | h
      · exact h.trans hb.2
      · exact h.trans hc.2

private theorem secantStep_self (f : ℝ → ℝ) (y : ℝ) : secantStep f y y = y := by
  simp [secantStep]

/-- One secant step near a simple root, with a lower bound `d` on `|f'|` and an upper bound
`M` on `|f''|`. -/
private theorem step_bound {f : ℝ → ℝ} {p δ M d : ℝ} (hp : f p = 0) (hd : 0 < d)
    (hf : ∀ x ∈ Ioo (p - δ) (p + δ), HasDerivAt f (deriv f x) x ∧
      HasDerivAt (deriv f) (deriv (deriv f) x) x)
    (hlow : ∀ x ∈ Ioo (p - δ) (p + δ), d ≤ |deriv f x|)
    (hup : ∀ x ∈ Ioo (p - δ) (p + δ), |deriv (deriv f) x| ≤ M)
    {a b : ℝ} (ha : a ∈ Ioo (p - δ) (p + δ)) (hb : b ∈ Ioo (p - δ) (p + δ)) (hab : b = p ∨ a ≠ b) :
    |secantStep f a b - p| ≤ |b - p| * |a - p| * (M / 2) / d ∧
      (secantStep f a b = p ∨ b ≠ secantStep f a b) ∧ (b ≠ p → f b - f a ≠ 0) := by
  have hp' : p ∈ Ioo (p - δ) (p + δ) := ⟨by linarith [ha.1, ha.2], by linarith [ha.1, ha.2]⟩
  have hf1 := fun x hx => (hf x hx).1
  have hf2 := fun x hx => (hf x hx).2
  -- slopes between distinct points of the interval are nonzero
  have hslope : ∀ {u v : ℝ}, u ∈ Ioo (p - δ) (p + δ) → v ∈ Ioo (p - δ) (p + δ) → u ≠ v →
      d ≤ |(f v - f u) / (v - u)| := by
    intro u v hu hv huv
    obtain ⟨η, h1, h2, e⟩ := slope_mvt hu hv huv hf1
    rw [← e]; exact hlow η (between_mem hu hv h1 h2)
  have hfne : ∀ {u v : ℝ}, u ∈ Ioo (p - δ) (p + δ) → v ∈ Ioo (p - δ) (p + δ) → u ≠ v →
      f v - f u ≠ 0 := by
    intro u v hu hv huv h
    have := hslope hu hv huv
    rw [h, zero_div, abs_zero] at this
    linarith
  rcases eq_or_ne b p with hbp | hbp
  · subst hbp
    have : secantStep f a b = b := by simp [secantStep, hp]
    refine ⟨?_, Or.inl this, fun h => absurd rfl h⟩
    rw [this, sub_self, abs_zero]; simp
  have hab' : a ≠ b := by
    rcases hab with h | h
    · exact absurd h hbp
    · exact h
  have hfb : f b - f a ≠ 0 := hfne ha hb hab'
  refine ⟨?_, ?_, fun _ => hfb⟩
  · rcases eq_or_ne a p with hap | hap
    · subst hap
      have hfb0 : f b ≠ 0 := by simpa [hp] using hfb
      have : secantStep f a b = a := by
        simp only [secantStep, hp, sub_zero]
        field_simp
        ring
      rw [this, sub_self, abs_zero]; simp
    rw [secantStep_sub hp hab' hap hbp hfb]
    obtain ⟨ξ, h1, h2, e⟩ := dd2_mvt hb ha hp' hab'.symm hbp hap hf1 hf2
    have hdd : |dd2 f b a p| ≤ M / 2 := by
      have := hup ξ (between3_mem hb ha hp' h1 h2)
      rw [e, abs_mul] at this
      norm_num at this
      linarith
    have hs := hslope ha hb hab'
    rw [abs_div, abs_mul, abs_mul]
    exact div_le_div₀ (by have := hdd.trans' (abs_nonneg _); positivity)
      (mul_le_mul_of_nonneg_left hdd (by positivity)) hd hs
  · right
    intro h
    have h' : f b * (b - a) / (f b - f a) = 0 := by
      have := congrArg (fun t => b - t) h
      simp only [secantStep] at this
      linarith
    rcases div_eq_zero_iff.mp h' with h'' | h''
    · rcases mul_eq_zero.mp h'' with h3 | h3
      · have := hfne hp' hb hbp.symm
        rw [hp, sub_zero] at this
        exact this h3
      · exact hab' (sub_eq_zero.mp h3).symm
    · exact hfb h''

/-- A radius with bounds on the derivatives, near a point where `deriv f p ≠ 0`. -/
private theorem exists_radius {f : ℝ → ℝ} {p : ℝ} (hf : ContDiffAt ℝ 2 f p)
    (hd : deriv f p ≠ 0) :
    ∃ δ > 0, ∃ M ≥ 0, (∀ x ∈ Ioo (p - δ) (p + δ), HasDerivAt f (deriv f x) x ∧
      HasDerivAt (deriv f) (deriv (deriv f) x) x) ∧
      (∀ x ∈ Ioo (p - δ) (p + δ), |deriv f p| / 2 ≤ |deriv f x|) ∧
      (∀ x ∈ Ioo (p - δ) (p + δ), |deriv (deriv f) x| ≤ M) ∧ δ * M ≤ |deriv f p| / 2 := by
  obtain ⟨ε, hε, hder, hcont⟩ := exists_Ioo hf
  have hpI : p ∈ Ioo (p - ε) (p + ε) := ⟨by linarith, by linarith⟩
  have hc1 : ContinuousAt (deriv f) p := (hder p hpI).2.continuousAt
  have hc2 : ContinuousAt (deriv (deriv f)) p := hcont.continuousAt (Ioo_mem_nhds hpI.1 hpI.2)
  set d0 := |deriv f p| with hd0
  have hd0pos : 0 < d0 := abs_pos.mpr hd
  obtain ⟨δ1, hδ1, h1⟩ := Metric.continuousAt_iff.mp hc1 (d0 / 2) (by positivity)
  obtain ⟨δ2, hδ2, h2⟩ := Metric.continuousAt_iff.mp hc2 1 one_pos
  set M := |deriv (deriv f) p| + 1 with hM
  have hMpos : 0 < M := by positivity
  set δ3 := d0 / (2 * M) with hδ3def
  have hδ3 : 0 < δ3 := by positivity
  refine ⟨min ε (min δ1 (min δ2 δ3)), by positivity, M, hMpos.le, ?_, ?_, ?_, ?_⟩
  · intro x hx
    rw [mem_Ioo_iff_abs] at hx
    exact hder x (mem_Ioo_iff_abs.mpr (hx.trans_le (min_le_left _ _)))
  · intro x hx
    rw [mem_Ioo_iff_abs] at hx
    have hx1 : |x - p| < δ1 := hx.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    have := h1 (by rw [Real.dist_eq]; exact hx1)
    rw [Real.dist_eq] at this
    have := abs_sub_abs_le_abs_sub (deriv f p) (deriv f x)
    rw [abs_sub_comm] at this
    linarith
  · intro x hx
    rw [mem_Ioo_iff_abs] at hx
    have hx2 : |x - p| < δ2 :=
      hx.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    have := h2 (by rw [Real.dist_eq]; exact hx2)
    rw [Real.dist_eq] at this
    have := abs_sub_abs_le_abs_sub (deriv (deriv f) x) (deriv (deriv f) p)
    linarith
  · have : min ε (min δ1 (min δ2 δ3)) ≤ δ3 :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    calc min ε (min δ1 (min δ2 δ3)) * M ≤ δ3 * M := mul_le_mul_of_nonneg_right this hMpos.le
      _ = d0 / 2 := by
        rw [hδ3def, div_mul_eq_mul_div, mul_div_mul_right _ _ hMpos.ne']

/-- Near a simple root, the iterates `xₙ` and `xₙ₊₁` stay in the interval, and they differ unless
`xₙ₊₁` is the root. -/
private theorem seq_bounds {f : ℝ → ℝ} {p δ M d : ℝ} (hp : f p = 0) (hd : 0 < d)
    (hf : ∀ x ∈ Ioo (p - δ) (p + δ), HasDerivAt f (deriv f x) x ∧
      HasDerivAt (deriv f) (deriv (deriv f) x) x)
    (hlow : ∀ x ∈ Ioo (p - δ) (p + δ), d ≤ |deriv f x|)
    (hup : ∀ x ∈ Ioo (p - δ) (p + δ), |deriv (deriv f) x| ≤ M) (hM : 0 ≤ M)
    (hδM : δ * M ≤ d) {x₀ x₁ : ℝ} (h₀ : x₀ ∈ Ioo (p - δ) (p + δ))
    (h₁ : x₁ ∈ Ioo (p - δ) (p + δ)) (h01 : x₀ ≠ x₁) (n : ℕ) :
    secantSeq f x₀ x₁ n ∈ Ioo (p - δ) (p + δ) ∧ secantSeq f x₀ x₁ (n + 1) ∈ Ioo (p - δ) (p + δ) ∧
      (secantSeq f x₀ x₁ (n + 1) = p ∨ secantSeq f x₀ x₁ n ≠ secantSeq f x₀ x₁ (n + 1)) := by
  induction n with
  | zero => exact ⟨h₀, h₁, Or.inr h01⟩
  | succ n ih =>
    obtain ⟨ha, hb, hab⟩ := ih
    obtain ⟨hbd, hnext, -⟩ := step_bound hp hd hf hlow hup ha hb hab
    refine ⟨hb, ?_, ?_⟩
    · rw [secantSeq_add_two, mem_Ioo_iff_abs]
      have hb' := mem_Ioo_iff_abs.mp hb
      have ha' := mem_Ioo_iff_abs.mp ha
      refine hbd.trans_lt ?_
      rw [div_lt_iff₀ hd]
      have h1 : |secantSeq f x₀ x₁ n - p| * M ≤ δ * M := mul_le_mul_of_nonneg_right ha'.le hM
      nlinarith [abs_nonneg (secantSeq f x₀ x₁ (n + 1) - p),
        abs_nonneg (secantSeq f x₀ x₁ n - p)]
    · rw [secantSeq_add_two]; exact hnext

private theorem tendsto_of_between {g : ℝ → ℝ} {p : ℝ} (hg : ContinuousAt g p)
    {lo hi y : ℕ → ℝ} (hlo : Tendsto lo atTop (𝓝 p)) (hhi : Tendsto hi atTop (𝓝 p))
    (h : ∀ᶠ n in atTop, ∃ ξ, lo n < ξ ∧ ξ < hi n ∧ g ξ = y n) : Tendsto y atTop (𝓝 (g p)) := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp h
  have h' : ∀ n, ∃ ξ, N ≤ n → lo n < ξ ∧ ξ < hi n ∧ g ξ = y n := by
    intro n
    by_cases hn : N ≤ n
    · obtain ⟨ξ, hξ⟩ := hN n hn; exact ⟨ξ, fun _ => hξ⟩
    · exact ⟨0, fun h => absurd h hn⟩
  choose ξ hξ using h'
  have hξt : Tendsto ξ atTop (𝓝 p) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi
      (eventually_atTop.mpr ⟨N, fun n hn => (hξ n hn).1.le⟩)
      (eventually_atTop.mpr ⟨N, fun n hn => (hξ n hn).2.1.le⟩)
  exact (hg.tendsto.comp hξt).congr' (eventually_atTop.mpr ⟨N, fun n hn => (hξ n hn).2.2⟩)


/-- **Local convergence of the secant method.** Let `f : ℝ → ℝ` be twice continuously
differentiable near `p` (`ContDiffAt ℝ 2 f p`), with `f p = 0` and `deriv f p ≠ 0`. Then there
are `δ > 0` and `C ≥ 0` such that for all distinct starting points `x₀, x₁` in
`(p - δ, p + δ)` the secant iterates `xₙ = secantSeq f x₀ x₁ n`:
* all lie in `(p - δ, p + δ)`;
* are genuine secant steps until the root is reached: if `xₙ₊₁ ≠ p` then
  `f xₙ₊₁ - f xₙ ≠ 0`, so Lean's convention `a / 0 = 0` is never used before an iterate
  equals `p` (once `xₙ₊₁ = p`, every later iterate equals `p`, by the next bound);
* satisfy `|xₙ₊₂ - p| ≤ C * |xₙ₊₁ - p| * |xₙ - p|` and `|xₙ₊₂ - p| ≤ |xₙ₊₁ - p| / 2`;
* converge to `p`. -/
public theorem secant_local_convergence {f : ℝ → ℝ} {p : ℝ} (hf : ContDiffAt ℝ 2 f p)
    (hp : f p = 0) (hd : deriv f p ≠ 0) :
    ∃ δ > 0, ∃ C ≥ 0, ∀ x₀ ∈ Ioo (p - δ) (p + δ), ∀ x₁ ∈ Ioo (p - δ) (p + δ), x₀ ≠ x₁ →
      (∀ n, secantSeq f x₀ x₁ n ∈ Ioo (p - δ) (p + δ)) ∧
      (∀ n, secantSeq f x₀ x₁ (n + 1) ≠ p →
        f (secantSeq f x₀ x₁ (n + 1)) - f (secantSeq f x₀ x₁ n) ≠ 0) ∧
      (∀ n, |secantSeq f x₀ x₁ (n + 2) - p| ≤
        C * |secantSeq f x₀ x₁ (n + 1) - p| * |secantSeq f x₀ x₁ n - p|) ∧
      (∀ n, |secantSeq f x₀ x₁ (n + 2) - p| ≤ |secantSeq f x₀ x₁ (n + 1) - p| / 2) ∧
      Tendsto (secantSeq f x₀ x₁) atTop (𝓝 p) := by
  obtain ⟨δ, hδ, M, hM, hder, hlow, hup, hδM⟩ := exists_radius hf hd
  have hd0 : 0 < |deriv f p| / 2 := by have := abs_pos.mpr hd; positivity
  refine ⟨δ, hδ, M / |deriv f p|, by positivity, fun x₀ h₀ x₁ h₁ h01 => ?_⟩
  have hseq := seq_bounds hp hd0 hder hlow hup hM hδM h₀ h₁ h01
  have hstep := fun n => step_bound hp hd0 hder hlow hup (hseq n).1 (hseq n).2.1 (hseq n).2.2
  have hC : ∀ n, |secantSeq f x₀ x₁ (n + 2) - p| ≤
      M / |deriv f p| * |secantSeq f x₀ x₁ (n + 1) - p| * |secantSeq f x₀ x₁ n - p| := by
    intro n
    have := (hstep n).1
    rw [← secantSeq_add_two] at this
    refine this.trans (le_of_eq ?_)
    have : |deriv f p| ≠ 0 := (abs_pos.mpr hd).ne'
    field_simp
  have hhalf : ∀ n, |secantSeq f x₀ x₁ (n + 2) - p| ≤ |secantSeq f x₀ x₁ (n + 1) - p| / 2 := by
    intro n
    refine (hC n).trans ?_
    have ha := mem_Ioo_iff_abs.mp (hseq n).1
    have h1 : |secantSeq f x₀ x₁ n - p| * M ≤ |deriv f p| / 2 :=
      (mul_le_mul_of_nonneg_right ha.le hM).trans hδM
    have hpos := abs_pos.mpr hd
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_div_iff₀ hpos two_pos]
    nlinarith [abs_nonneg (secantSeq f x₀ x₁ (n + 1) - p), abs_nonneg (secantSeq f x₀ x₁ n - p)]
  refine ⟨fun n => (hseq n).1, fun n hn => ?_, hC, hhalf, ?_⟩
  · exact (hstep n).2.2 hn
  · have hgeom : ∀ n, |secantSeq f x₀ x₁ (n + 1) - p| ≤
        |secantSeq f x₀ x₁ 1 - p| * (1 / 2) ^ n := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        refine (hhalf n).trans ?_
        rw [pow_succ]
        linarith
    have hlim : Tendsto (fun n => |secantSeq f x₀ x₁ (n + 1) - p|) atTop (𝓝 0) := by
      refine squeeze_zero (fun n => abs_nonneg _) hgeom ?_
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num)).const_mul |secantSeq f x₀ x₁ 1 - p|
    refine (tendsto_add_atTop_iff_nat 1).mp ?_
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simpa [Real.norm_eq_abs] using hlim

/-- A secant sequence that converges to a point it never reaches never stalls. -/
private theorem secantSeq_succ_ne {f : ℝ → ℝ} {p x₀ x₁ : ℝ}
    (hlim : Tendsto (secantSeq f x₀ x₁) atTop (𝓝 p)) (hne : ∀ n, secantSeq f x₀ x₁ n ≠ p)
    (n : ℕ) : secantSeq f x₀ x₁ (n + 1) ≠ secantSeq f x₀ x₁ n := by
  intro h
  have hconst : ∀ k, secantSeq f x₀ x₁ (n + k) = secantSeq f x₀ x₁ n ∧
      secantSeq f x₀ x₁ (n + k + 1) = secantSeq f x₀ x₁ n := by
    intro k
    induction k with
    | zero => exact ⟨rfl, h⟩
    | succ k ih =>
      refine ⟨by rw [← add_assoc]; exact ih.2, ?_⟩
      rw [show n + (k + 1) + 1 = (n + k) + 2 by ring, secantSeq_add_two, ih.1, ih.2,
        secantStep_self]
  have : Tendsto (secantSeq f x₀ x₁) atTop (𝓝 (secantSeq f x₀ x₁ n)) := by
    refine tendsto_atTop_of_eventually_const (i₀ := n) fun m hm => ?_
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
    exact (hconst k).1
  exact hne n (tendsto_nhds_unique hlim this).symm

/-- **Error ratio of the secant method.** Let `f : ℝ → ℝ` be twice continuously
differentiable near `p` (`ContDiffAt ℝ 2 f p`), with `f p = 0` and `deriv f p ≠ 0`. If the
secant iterates `xₙ = secantSeq f x₀ x₁ n` converge to `p` and no iterate equals `p`, then,
with `eₙ = xₙ - p`,
`eₙ₊₂ / (eₙ₊₁ * eₙ) → deriv (deriv f) p / (2 * deriv f p)`.
Every denominator `eₙ₊₁ * eₙ` here is nonzero. The hypotheses hold for all distinct starting
points close enough to `p` whose iterates never hit `p`, by `secant_local_convergence`. -/
public theorem secant_error_ratio {f : ℝ → ℝ} {p : ℝ} (hf : ContDiffAt ℝ 2 f p)
    (hp : f p = 0) (hd : deriv f p ≠ 0) {x₀ x₁ : ℝ}
    (hlim : Tendsto (secantSeq f x₀ x₁) atTop (𝓝 p)) (hne : ∀ n, secantSeq f x₀ x₁ n ≠ p) :
    Tendsto (fun n => (secantSeq f x₀ x₁ (n + 2) - p) /
      ((secantSeq f x₀ x₁ (n + 1) - p) * (secantSeq f x₀ x₁ n - p))) atTop
      (𝓝 (deriv (deriv f) p / (2 * deriv f p))) := by
  obtain ⟨ε, hε, hder, hcont⟩ := exists_Ioo hf
  set x := secantSeq f x₀ x₁ with hx
  have hpI : p ∈ Ioo (p - ε) (p + ε) := ⟨by linarith, by linarith⟩
  have hc1 : ContinuousAt (deriv f) p := (hder p hpI).2.continuousAt
  have hc2 : ContinuousAt (deriv (deriv f)) p := hcont.continuousAt (Ioo_mem_nhds hpI.1 hpI.2)
  have hlim1 : Tendsto (fun n => x (n + 1)) atTop (𝓝 p) := hlim.comp (tendsto_add_atTop_nat 1)
  have hev : ∀ᶠ n in atTop, x n ∈ Ioo (p - ε) (p + ε) ∧ x (n + 1) ∈ Ioo (p - ε) (p + ε) :=
    (hlim.eventually (Ioo_mem_nhds hpI.1 hpI.2)).and
      (hlim1.eventually (Ioo_mem_nhds hpI.1 hpI.2))
  have hsucc := secantSeq_succ_ne hlim hne
  -- slopes tend to `f' p`
  have hslope : Tendsto (fun n => (f (x (n + 1)) - f (x n)) / (x (n + 1) - x n)) atTop
      (𝓝 (deriv f p)) := by
    refine tendsto_of_between hc1 (by simpa using hlim.min hlim1) (by simpa using hlim.max hlim1)
      ?_
    filter_upwards [hev] with n hn
    exact slope_mvt hn.1 hn.2 (hsucc n).symm (fun y hy => (hder y hy).1)
  -- second divided differences tend to `f'' p / 2`
  have hdd : Tendsto (fun n => 2 * dd2 f (x (n + 1)) (x n) p) atTop
      (𝓝 (deriv (deriv f) p)) := by
    refine tendsto_of_between hc2
      (by simpa using hlim1.min (hlim.min (tendsto_const_nhds (x := p))))
      (by simpa using hlim1.max (hlim.max (tendsto_const_nhds (x := p)))) ?_
    filter_upwards [hev] with n hn
    exact dd2_mvt hn.2 hn.1 hpI (hsucc n) (hne _) (hne _) (fun y hy => (hder y hy).1)
      (fun y hy => (hder y hy).2)
  have hlimit := (hdd.div_const 2).div hslope hd
  have heq : deriv (deriv f) p / 2 / deriv f p = deriv (deriv f) p / (2 * deriv f p) := by
    rw [div_div]
  rw [heq] at hlimit
  refine hlimit.congr' ?_
  filter_upwards [hslope.eventually_ne hd] with n hn
  have hfb : f (x (n + 1)) - f (x n) ≠ 0 := by
    intro h; apply hn; rw [h, zero_div]
  rw [show x (n + 2) = secantStep f (x n) (x (n + 1)) from secantSeq_add_two f x₀ x₁ n,
    secantStep_sub hp (hsucc n).symm (hne _) (hne _) hfb]
  have h1 : x (n + 1) - p ≠ 0 := sub_ne_zero.mpr (hne _)
  have h2 : x n - p ≠ 0 := sub_ne_zero.mpr (hne _)
  rw [← hx]
  simp only [Pi.div_apply]
  rw [mul_div_cancel_left₀ _ two_ne_zero]
  field_simp

/-- An affine recurrence `zₙ₊₁ = c zₙ + wₙ` with `|c| < 1` and `wₙ → L` has `zₙ → L / (1 - c)`. -/
private theorem tendsto_affine_rec {z w : ℕ → ℝ} {c L : ℝ} (hc : |c| < 1)
    (hrec : ∀ n, z (n + 1) = c * z n + w n) (hw : Tendsto w atTop (𝓝 L)) :
    Tendsto z atTop (𝓝 (L / (1 - c))) := by
  have h1c : 1 - c ≠ 0 := by
    intro h
    have : c = 1 := by linarith
    rw [this, abs_one] at hc
    exact lt_irrefl _ hc
  set u : ℕ → ℝ := fun n => z n - L / (1 - c) with hu
  have hrec' : ∀ n, u (n + 1) = c * u n + (w n - L) := by
    intro n
    simp only [hu, hrec]
    field_simp
    ring
  have hv : Tendsto (fun n => w n - L) atTop (𝓝 0) := by simpa using hw.sub_const L
  suffices h : Tendsto u atTop (𝓝 0) by
    have := h.add_const (L / (1 - c))
    simpa [hu] using this
  rw [Metric.tendsto_atTop]
  intro ε hε
  set k := |c| with hkdef
  have hk0 : 0 ≤ k := abs_nonneg c
  have hk1 : 0 < 1 - k := by linarith
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hv (ε * (1 - k) / 2) (by positivity)
  have hind : ∀ m, |u (N + m)| ≤ k ^ m * |u N| + ε / 2 := by
    intro m
    induction m with
    | zero => simp; linarith
    | succ m ih =>
      have hvN := hN (N + m) (by omega)
      rw [Real.dist_eq, sub_zero] at hvN
      have hvN' := hvN.le
      rw [← add_assoc, hrec']
      calc |c * u (N + m) + (w (N + m) - L)|
          ≤ |c * u (N + m)| + |w (N + m) - L| := abs_add_le _ _
        _ = k * |u (N + m)| + |w (N + m) - L| := by rw [abs_mul]
        _ ≤ k * (k ^ m * |u N| + ε / 2) + ε * (1 - k) / 2 := by gcongr
        _ = k ^ (m + 1) * |u N| + ε / 2 := by ring
  have hpow : Tendsto (fun m => k ^ m * |u N|) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hk0 (by linarith)).mul_const |u N|
  obtain ⟨m0, hm0⟩ := Metric.tendsto_atTop.mp hpow (ε / 2) (by positivity)
  refine ⟨N + m0, fun n hn => ?_⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [Real.dist_eq, sub_zero]
  have h1 := hind (m0 + m)
  have h2 := hm0 (m0 + m) (by omega)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h2
  rw [add_assoc]
  linarith

/-- **Asymptotic order of convergent secant iterates.** Let `f : ℝ → ℝ` be twice continuously
differentiable near `p` (`ContDiffAt ℝ 2 f p`), with `f p = 0`, `deriv f p ≠ 0` and
`deriv (deriv f) p ≠ 0`. If the secant iterates `xₙ = secantSeq f x₀ x₁ n` converge to `p`
and no iterate equals `p`, then, with `φ = Real.goldenRatio = (1 + √5) / 2`,
`|xₙ₊₁ - p| / |xₙ - p| ^ φ → |deriv (deriv f) p / (2 * deriv f p)| ^ (φ - 1)`.
The power is the real power `Real.rpow` of a positive base, and the limit is positive. -/
public theorem secant_order {f : ℝ → ℝ} {p : ℝ} (hf : ContDiffAt ℝ 2 f p)
    (hp : f p = 0) (hd : deriv f p ≠ 0) (hd2 : deriv (deriv f) p ≠ 0) {x₀ x₁ : ℝ}
    (hlim : Tendsto (secantSeq f x₀ x₁) atTop (𝓝 p)) (hne : ∀ n, secantSeq f x₀ x₁ n ≠ p) :
    Tendsto (fun n => |secantSeq f x₀ x₁ (n + 1) - p| /
      |secantSeq f x₀ x₁ n - p| ^ Real.goldenRatio) atTop
      (𝓝 (|deriv (deriv f) p / (2 * deriv f p)| ^ (Real.goldenRatio - 1))) := by
  set A := deriv (deriv f) p / (2 * deriv f p) with hA
  have hA0 : A ≠ 0 := div_ne_zero hd2 (mul_ne_zero two_ne_zero hd)
  have hApos : 0 < |A| := abs_pos.mpr hA0
  set e : ℕ → ℝ := fun n => secantSeq f x₀ x₁ n - p with he
  have he0 : ∀ n, e n ≠ 0 := fun n => sub_ne_zero.mpr (hne n)
  have hepos : ∀ n, 0 < |e n| := fun n => abs_pos.mpr (he0 n)
  set r : ℕ → ℝ := fun n => e (n + 2) / (e (n + 1) * e n) with hr
  have hrlim : Tendsto r atTop (𝓝 A) := secant_error_ratio hf hp hd hlim hne
  have hlogr : Tendsto (fun n => Real.log |r n|) atTop (𝓝 (Real.log |A|)) :=
    ((Real.continuousAt_log hApos.ne').tendsto).comp hrlim.abs
  set Lg : ℕ → ℝ := fun n => Real.log |e n| with hLg
  set z : ℕ → ℝ := fun n => Lg (n + 1) - Real.goldenRatio * Lg n with hz
  have hrec : ∀ n, z (n + 1) = (1 - Real.goldenRatio) * z n + Real.log |r n| := by
    intro n
    have hrn : r n ≠ 0 := div_ne_zero (he0 _) (mul_ne_zero (he0 _) (he0 _))
    have hprod : e (n + 2) = r n * e (n + 1) * e n := by
      simp only [hr]
      field_simp [he0 (n + 1), he0 n]
    have hlog : Lg (n + 2) = Real.log |r n| + Lg (n + 1) + Lg n := by
      simp only [hLg]
      rw [hprod, abs_mul, abs_mul,
        Real.log_mul (mul_pos (abs_pos.mpr hrn) (hepos _)).ne' (hepos n).ne',
        Real.log_mul (abs_pos.mpr hrn).ne' (hepos _).ne']
    simp only [hz]
    linear_combination hlog - Lg n * Real.goldenRatio_sq
  have hc : |1 - Real.goldenRatio| < 1 := by
    rw [Real.one_sub_goldenConj, abs_lt]
    exact ⟨Real.neg_one_lt_goldenConj, Real.goldenConj_neg.trans one_pos⟩
  have hzlim := tendsto_affine_rec hc hrec hlogr
  have hlimexp := (Real.continuous_exp.tendsto _).comp hzlim
  have hval : Real.exp (Real.log |A| / (1 - (1 - Real.goldenRatio))) =
      |A| ^ (Real.goldenRatio - 1) := by
    rw [Real.rpow_def_of_pos hApos, sub_sub_cancel, div_eq_mul_inv, Real.inv_goldenRatio,
      ← Real.one_sub_goldenConj]
    ring_nf
  rw [hval] at hlimexp
  refine hlimexp.congr fun n => ?_
  simp only [Function.comp_apply, hz, hLg]
  rw [Real.exp_sub, Real.exp_log (hepos _), Real.rpow_def_of_pos (hepos n), mul_comm]

/-- **Local convergence and asymptotic order of the secant method.** Let `f : ℝ → ℝ` be twice
continuously differentiable near `p` (`ContDiffAt ℝ 2 f p`), with `f p = 0`, `deriv f p ≠ 0`
and `deriv (deriv f) p ≠ 0`. Then there is `δ > 0` such that for all distinct starting points
`x₀, x₁` in `(p - δ, p + δ)` the secant iterates `xₙ = secantSeq f x₀ x₁ n` converge to `p`,
and, if no iterate equals `p`, then with `φ = Real.goldenRatio = (1 + √5) / 2`
`|xₙ₊₁ - p| / |xₙ - p| ^ φ → |deriv (deriv f) p / (2 * deriv f p)| ^ (φ - 1)`
(real powers of positive numbers; the limit is positive). -/
public theorem secant_method_golden_ratio_order {f : ℝ → ℝ} {p : ℝ} (hf : ContDiffAt ℝ 2 f p)
    (hp : f p = 0) (hd : deriv f p ≠ 0) (hd2 : deriv (deriv f) p ≠ 0) :
    ∃ δ > 0, ∀ x₀ ∈ Ioo (p - δ) (p + δ), ∀ x₁ ∈ Ioo (p - δ) (p + δ), x₀ ≠ x₁ →
      Tendsto (secantSeq f x₀ x₁) atTop (𝓝 p) ∧
      ((∀ n, secantSeq f x₀ x₁ n ≠ p) →
        Tendsto (fun n => |secantSeq f x₀ x₁ (n + 1) - p| /
          |secantSeq f x₀ x₁ n - p| ^ Real.goldenRatio) atTop
          (𝓝 (|deriv (deriv f) p / (2 * deriv f p)| ^ (Real.goldenRatio - 1)))) := by
  obtain ⟨δ, hδ, C, -, h⟩ := secant_local_convergence hf hp hd
  refine ⟨δ, hδ, fun x₀ h₀ x₁ h₁ h01 => ?_⟩
  have hlim := (h x₀ h₀ x₁ h₁ h01).2.2.2.2
  exact ⟨hlim, fun hne => secant_order hf hp hd hd2 hlim hne⟩

end MathlibExt.Analysis.Numerical.SecantMethod
