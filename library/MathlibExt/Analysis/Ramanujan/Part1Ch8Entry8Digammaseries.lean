/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.SummationFilter
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Calculus.FDeriv.Defs
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Normed.Group.Continuity
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Defs
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Order.Filter.AtTopBot.Group
import Mathlib.Order.Filter.Basic
import Mathlib.Order.Interval.Finset.Defs
import Mathlib.Order.Interval.Set.Defs
import Mathlib.Topology.Algebra.GroupWithZero
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Basic
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import MathlibExt.Analysis.SpecialFunctions.Gamma.Digamma

@[expose] public section

section

/-!
# Ramanujan's Notebooks, Part I, Chapter 8

Statements of entries from B. C. Berndt, *Ramanujan's Notebooks, Part I*
(Springer, 1985), with proofs.
-/

namespace MathlibExt.Analysis.Ramanujan.Part1Ch8

namespace Entry8Digammaseries

open scoped Nat Real BigOperators Interval
open Filter Finset Complex Topology MeasureTheory

noncomputable section

def chapter8Digamma (z : ℂ) : ℂ :=
  deriv Complex.Gamma z / Complex.Gamma z

def chapter8Entry8Term (a b : ℂ) (j : ℕ) : ℂ :=
  (-1 : ℂ) ^ j / (a + b * ((j + 1 : ℕ) : ℂ))

/-- **Digamma as the logarithmic derivative of Gamma (used for Chapter 8, Entry 8).** For every
complex number $z$, $\Gamma'(z)/\Gamma(z) = \psi(z)$, where $\psi$ is the digamma function.

At the poles $z = 0, -1, -2, \dots$ the conventions $\Gamma(z) = 0$ and division by zero giving
$0$ make both sides $0$, so the identity holds for every $z$. -/
theorem chapter8Digamma_eq_Complex_digamma (z : ℂ) :
    chapter8Digamma z = Complex.digamma z := by
  simp [chapter8Digamma, Complex.digamma_def, logDeriv]

/-- Conditional sums over `ℕ` are limits of `Finset.range` partial sums. -/
private lemma bridge_iff (f : ℕ → ℂ) (a : ℂ) :
    HasSum f a (SummationFilter.conditional ℕ) ↔
      Filter.Tendsto (fun n => ∑ i ∈ Finset.range n, f i) Filter.atTop (nhds a) := by
  simp only [HasSum, SummationFilter.conditional_filter_eq_map_range]
  rw [Filter.tendsto_map'_iff]
  rfl

/-- Pairing consecutive terms of a series over `range (2 * N)`. -/
private lemma pair_sum (t : ℕ → ℂ) (N : ℕ) :
    ∑ j ∈ Finset.range (2 * N), t j =
      ∑ k ∈ Finset.range N, (t (2 * k) + t (2 * k + 1)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    have e1 : 2 * (N + 1) = (2 * N + 1) + 1 := by ring
    rw [e1, Finset.sum_range_succ, Finset.sum_range_succ, ih,
      Finset.sum_range_succ]
    ring

/-- Even and odd subsequences with the same limit give the full limit. -/
private lemma merge_even_odd (S : ℕ → ℂ) (L : ℂ)
    (he : Filter.Tendsto (fun N => S (2 * N)) Filter.atTop (nhds L))
    (ho : Filter.Tendsto (fun N => S (2 * N + 1)) Filter.atTop (nhds L)) :
    Filter.Tendsto S Filter.atTop (nhds L) := by
  rw [Metric.tendsto_atTop] at he ho ⊢
  intro ε hε
  obtain ⟨N1, hN1⟩ := he ε hε
  obtain ⟨N2, hN2⟩ := ho ε hε
  refine ⟨max (2 * N1) (2 * N2 + 1), fun n hn => ?_⟩
  rcases Nat.even_or_odd n with hev | hod
  · obtain ⟨k, hk⟩ := hev
    have hk1 : N1 ≤ k := by omega
    have hnk : n = 2 * k := by omega
    rw [hnk]
    exact hN1 k hk1
  · obtain ⟨k, hk⟩ := hod
    have hk2 : N2 ≤ k := by omega
    rw [hk]
    exact hN2 k hk2

/-- For `b ≠ 0`, the denominator `a + b * (2 * m + 1)` of the series term of index `2 * m`
factors as `(2 * b) * ((a + b) / (2 * b) + m)`, and this product is nonzero when no denominator
`a + b * (j + 1)` vanishes. -/
private lemma denom_even (a b : ℂ) (hb : b ≠ 0)
    (hdenom : ∀ j : ℕ, a + b * ((j + 1 : ℕ) : ℂ) ≠ 0) (m : ℕ) :
    a + b * (((2 * m + 1 : ℕ)) : ℂ) = (2 * b) * ((a + b) / (2 * b) + (m : ℂ)) ∧
      (2 * b) * ((a + b) / (2 * b) + (m : ℂ)) ≠ 0 := by
  have hfac : a + b * (((2 * m + 1 : ℕ)) : ℂ) = (2 * b) * ((a + b) / (2 * b) + (m : ℂ)) := by
    push_cast
    field_simp
    ring
  exact ⟨hfac, hfac ▸ hdenom (2 * m)⟩

/-- Even-indexed series terms in `(u, b)` coordinates. -/
private lemma term_even (a b : ℂ) (hb : b ≠ 0)
    (hdenom : ∀ j : ℕ, a + b * ((j + 1 : ℕ) : ℂ) ≠ 0) (k : ℕ) :
    chapter8Entry8Term a b (2 * k) =
      (2 * b)⁻¹ * (((a + b) / (2 * b) + (k : ℂ)))⁻¹ := by
  have hneg : (-1 : ℂ) ^ (2 * k) = 1 := by rw [pow_mul, neg_one_sq, one_pow]
  simp only [chapter8Entry8Term]
  rw [(denom_even a b hb hdenom k).1, hneg, one_div, mul_inv]

/-- For `b ≠ 0`, the denominator `a + b * (2 * m + 2)` of the series term of index `2 * m + 1`
factors as `(2 * b) * ((a + b) / (2 * b) + m + 1 / 2)`, and this product is nonzero when no
denominator `a + b * (j + 1)` vanishes. -/
private lemma denom_odd (a b : ℂ) (hb : b ≠ 0)
    (hdenom : ∀ j : ℕ, a + b * ((j + 1 : ℕ) : ℂ) ≠ 0) (m : ℕ) :
    a + b * (((2 * m + 1 + 1 : ℕ)) : ℂ) = (2 * b) * ((a + b) / (2 * b) + (m : ℂ) + 1 / 2) ∧
      (2 * b) * ((a + b) / (2 * b) + (m : ℂ) + 1 / 2) ≠ 0 := by
  have hfac : a + b * (((2 * m + 1 + 1 : ℕ)) : ℂ)
      = (2 * b) * ((a + b) / (2 * b) + (m : ℂ) + 1 / 2) := by
    push_cast
    field_simp
    ring
  exact ⟨hfac, hfac ▸ hdenom (2 * m + 1)⟩

/-- Odd-indexed series terms in `(u, b)` coordinates. -/
private lemma term_odd (a b : ℂ) (hb : b ≠ 0)
    (hdenom : ∀ j : ℕ, a + b * ((j + 1 : ℕ) : ℂ) ≠ 0) (k : ℕ) :
    chapter8Entry8Term a b (2 * k + 1) =
      -((2 * b)⁻¹ * (((a + b) / (2 * b) + (k : ℂ) + 1 / 2))⁻¹) := by
  have hneg : (-1 : ℂ) ^ (2 * k + 1) = -1 := by
    rw [pow_add, pow_mul, neg_one_sq, one_pow, pow_one, one_mul]
  simp only [chapter8Entry8Term]
  rw [hneg, neg_div, one_div, (denom_odd a b hb hdenom k).1, mul_inv]

/-- The digamma recurrence side condition at `u = (a + b) / (2 * b)`. -/
private lemma u_side (a b : ℂ) (hb : b ≠ 0)
    (hdenom : ∀ j : ℕ, a + b * ((j + 1 : ℕ) : ℂ) ≠ 0) :
    ∀ m : ℕ, (a + b) / (2 * b) ≠ -((m : ℕ) : ℂ) := by
  intro m hm
  apply (denom_even a b hb hdenom m).2
  rw [hm, neg_add_cancel, mul_zero]

/-- The digamma recurrence side condition at `u + 1 / 2`. -/
private lemma u2_side (a b : ℂ) (hb : b ≠ 0)
    (hdenom : ∀ j : ℕ, a + b * ((j + 1 : ℕ) : ℂ) ≠ 0) :
    ∀ m : ℕ, ((a + b) / (2 * b) + 1 / 2) ≠ -((m : ℕ) : ℂ) := by
  intro m hm
  apply (denom_odd a b hb hdenom m).2
  rw [add_right_comm ((a + b) / (2 * b)) (m : ℂ) (1 / 2), hm, neg_add_cancel, mul_zero]

/-- `(a + 2 * b) / (2 * b)` is `u + 1 / 2` for `u = (a + b) / (2 * b)`. -/
private lemma hv_eq (a b : ℂ) (hb : b ≠ 0) :
    (a + 2 * b) / (2 * b) = (a + b) / (2 * b) + 1 / 2 := by
  have h2b : (2 : ℂ) * b ≠ 0 := mul_ne_zero two_ne_zero hb
  field_simp
  ring

/-- Finite digamma shifts give the paired partial sums. -/
private lemma shift_diff (u : ℂ) (hu : ∀ m : ℕ, u ≠ -((m : ℕ) : ℂ))
    (hu2 : ∀ m : ℕ, (u + 1 / 2) ≠ -((m : ℕ) : ℂ)) (N : ℕ) :
    ((u + ((N : ℕ) : ℂ)).digamma - u.digamma) -
        (((u + 1 / 2) + ((N : ℕ) : ℂ)).digamma - (u + 1 / 2).digamma)
      = ∑ k ∈ Finset.range N,
        ((u + ((k : ℕ) : ℂ))⁻¹ - (u + ((k : ℕ) : ℂ) + 1 / 2)⁻¹) := by
  rw [Complex.digamma_apply_add_nat hu, Complex.digamma_apply_add_nat hu2,
    add_sub_cancel_left, add_sub_cancel_left, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro k _
  have hkk : ((u + 1 / 2) + ((k : ℕ) : ℂ)) = (u + ((k : ℕ) : ℂ) + 1 / 2) := by ring
  rw [hkk]

/-- Even partial sums equal the scaled paired digamma difference. -/
private lemma Seven (a b : ℂ) (hb : b ≠ 0)
    (hdenom : ∀ j : ℕ, a + b * ((j + 1 : ℕ) : ℂ) ≠ 0) (N : ℕ) :
    ∑ j ∈ Finset.range (2 * N), chapter8Entry8Term a b j =
      (2 * b)⁻¹ * (∑ k ∈ Finset.range N,
        ((((a + b) / (2 * b)) + ((k : ℕ) : ℂ))⁻¹ -
          ((((a + b) / (2 * b)) + ((k : ℕ) : ℂ) + 1 / 2))⁻¹)) := by
  rw [pair_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [term_even a b hb hdenom k, term_odd a b hb hdenom k]
  ring

/-- For every complex `u`, the difference of the digamma values at `u + 1 / 2 + N` and at `u + N`
tends to `0` as the natural number `N` tends to infinity. -/
private lemma tail_tendsto (u : ℂ) :
    Filter.Tendsto (fun N : ℕ => (u + 1 / 2 + (N : ℂ)).digamma - (u + (N : ℂ)).digamma)
      Filter.atTop (nhds 0) := by
  obtain ⟨K, hK⟩ := exists_nat_gt (1 - u.re)
  rw [← Filter.tendsto_add_atTop_iff_nat K]
  have hv : 1 < (u + (K : ℂ)).re := by
    rw [Complex.add_re, Complex.natCast_re]
    linarith
  have hw : 1 < (u + (K : ℂ) + 1 / 2).re := by
    rw [Complex.add_re _ (1 / 2)]
    norm_num
    linarith
  have hne (z : ℂ) (hz : 1 < z.re) (m : ℕ) : z ≠ -(m : ℂ) := by
    rintro rfl
    rw [Complex.neg_re, Complex.natCast_re] at hz
    linarith [m.cast_nonneg (α := ℝ)]
  have hsum := ((Complex.hasSum_digamma_series _ hw).sub
    (Complex.hasSum_digamma_series _ hv)).tendsto_sum_nat.const_sub
      ((u + (K : ℂ) + 1 / 2).digamma - (u + (K : ℂ)).digamma)
  rw [add_sub_add_right_eq_sub, sub_self] at hsum
  refine hsum.congr fun N => ?_
  have h := shift_diff _ (hne _ hv) (hne _ hw) N
  have e : ∑ k ∈ Finset.range N, (Complex.digammaSeriesTerm k (u + (K : ℂ) + 1 / 2) -
      Complex.digammaSeriesTerm k (u + (K : ℂ))) = ∑ k ∈ Finset.range N,
        ((u + (K : ℂ) + (k : ℂ))⁻¹ - (u + (K : ℂ) + (k : ℂ) + 1 / 2)⁻¹) :=
    Finset.sum_congr rfl fun k _ => by
      rw [Complex.digammaSeriesTerm, Complex.digammaSeriesTerm]
      ring_nf
  rw [e, ← h]
  push_cast
  ring_nf

/-- For `b ≠ 0` and `a + b * (j + 1) ≠ 0` for every natural number `j`, the sums of the first
`2 * N` terms converge to the difference of the digamma values at `(a + b) / (2 * b) + 1 / 2` and
at `(a + b) / (2 * b)`, times `(2 * b)⁻¹`. -/
private lemma Seven_limit (a b : ℂ) (hb : b ≠ 0)
    (hdenom : ∀ j : ℕ, a + b * ((j + 1 : ℕ) : ℂ) ≠ 0) :
    Filter.Tendsto (fun N => ∑ j ∈ Finset.range (2 * N), chapter8Entry8Term a b j)
      Filter.atTop
        (nhds (((((a + b) / (2 * b) + 1 / 2).digamma - ((a + b) / (2 * b)).digamma)) *
          (2 * b)⁻¹)) := by
  have hlim := ((tail_tendsto ((a + b) / (2 * b))).const_sub
    (((a + b) / (2 * b) + 1 / 2).digamma - ((a + b) / (2 * b)).digamma)).mul_const (2 * b)⁻¹
  rw [sub_zero] at hlim
  refine hlim.congr fun N => ?_
  rw [Seven a b hb hdenom N, ← shift_diff _ (u_side a b hb hdenom) (u2_side a b hb hdenom) N]
  ring

/-- For `b ≠ 0` and `a + b * (j + 1) ≠ 0` for every natural number `j`, the sums of the first
`2 * N + 1` terms converge to the same limit as the sums of the first `2 * N` terms. -/
private lemma Sodd_limit (a b : ℂ) (hb : b ≠ 0)
    (hdenom : ∀ j : ℕ, a + b * ((j + 1 : ℕ) : ℂ) ≠ 0) :
    Filter.Tendsto (fun N => ∑ j ∈ Finset.range (2 * N + 1), chapter8Entry8Term a b j)
      Filter.atTop
        (nhds (((((a + b) / (2 * b) + 1 / 2).digamma - ((a + b) / (2 * b)).digamma)) *
          (2 * b)⁻¹)) := by
  have h := (tendsto_inv₀_cobounded.comp ((tendsto_const_add_cobounded ((a + b) / (2 * b))).comp
    tendsto_natCast_atTop_cobounded)).const_mul (2 * b)⁻¹
  rw [mul_zero] at h
  have hlim := (Seven_limit a b hb hdenom).add h
  rw [add_zero] at hlim
  refine hlim.congr fun N => ?_
  rw [Finset.sum_range_succ, term_even a b hb hdenom N]
  rfl

/-- **Alternating series $\sum_{k \ge 1} (-1)^{k-1}/(a + kb)$ via the digamma function.** Let $a$
and $b$ be complex numbers with $b \ne 0$ and $a + kb \ne 0$ for every integer $k \ge 1$, and let
$\psi$ be the digamma function, the logarithmic derivative of $\Gamma$. Then the partial sums of
$\sum_{k=1}^{\infty} \frac{(-1)^{k-1}}{a + kb}$ converge to
$$\frac{1}{2b} \left(\psi\left(\frac{a+2b}{2b}\right) - \psi\left(\frac{a+b}{2b}\right)\right).$$
-/
theorem ramanujan_part1_ch8_entry8_digammaseries_complex_digamma
    (a b : ℂ) (hb : b ≠ 0)
    (hdenom : ∀ j : ℕ, a + b * ((j + 1 : ℕ) : ℂ) ≠ 0) :
    HasSum (chapter8Entry8Term a b)
      ((Complex.digamma ((a + 2 * b) / (2 * b)) -
          Complex.digamma ((a + b) / (2 * b))) /
        (2 * b))
      (SummationFilter.conditional ℕ) := by
  rw [hv_eq a b hb, div_eq_mul_inv, bridge_iff]
  exact merge_even_odd _ _ (Seven_limit a b hb hdenom) (Sodd_limit a b hb hdenom)

/-- **Ramanujan's alternating digamma series (Chapter 8, Entry 8).** Let $a$ and $b$ be complex
numbers with $b \ne 0$ and $a + kb \ne 0$ for every integer $k \ge 1$, suppose that
$\Gamma\left(\frac{a+2b}{2b}\right) \ne 0$ and $\Gamma\left(\frac{a+b}{2b}\right) \ne 0$, and let
$\psi(z) = \Gamma'(z)/\Gamma(z)$. Then the partial sums of
$\sum_{k=1}^{\infty} \frac{(-1)^{k-1}}{a + kb}$ converge to
$$\frac{1}{2b} \left(\psi\left(\frac{a+2b}{2b}\right) - \psi\left(\frac{a+b}{2b}\right)\right).$$

Here $\Gamma$ takes the value $0$ at its poles $0, -1, -2, \dots$, so the two conditions on $\Gamma$
say that these arguments are not poles; they already follow from the condition on $a + kb$.

Proves `Wanted` entry `ramanujan_part1_ch8_entry8_digammaseries`.

Source: Bruce C. Berndt, Ramanujan's Notebooks, Part I, Chapter 8.
-/
theorem ramanujan_part1_ch8_entry8_digammaseries
    (a b : ℂ) (hb : b ≠ 0)
    (hleft : Complex.Gamma ((a + 2 * b) / (2 * b)) ≠ 0)
    (hright : Complex.Gamma ((a + b) / (2 * b)) ≠ 0)
    (hdenom : ∀ j : ℕ, a + b * ((j + 1 : ℕ) : ℂ) ≠ 0) :
    HasSum (chapter8Entry8Term a b)
      ((chapter8Digamma ((a + 2 * b) / (2 * b)) -
          chapter8Digamma ((a + b) / (2 * b))) /
        (2 * b))
      (SummationFilter.conditional ℕ) := by
  have _hleft := hleft
  have _hright := hright
  rw [chapter8Digamma_eq_Complex_digamma, chapter8Digamma_eq_Complex_digamma]
  exact ramanujan_part1_ch8_entry8_digammaseries_complex_digamma a b hb hdenom

end
end Entry8Digammaseries
end MathlibExt.Analysis.Ramanujan.Part1Ch8
end
