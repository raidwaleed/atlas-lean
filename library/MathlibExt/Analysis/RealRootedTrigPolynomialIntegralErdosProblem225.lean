/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Algebra.Order.ToIntervalMod
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# `L¹` norm of real-rooted trigonometric polynomials (Erdős Problem 225)

Erdős Problem 225: let `f(θ) = ∑_{0 ≤ k ≤ n} c_k e^{ikθ}` be a trigonometric polynomial all of whose
roots are real, with `max_{θ ∈ [0, 2π]} |f(θ)| = 1`. Then `∫_0^{2π} |f(θ)| dθ ≤ 4`.
The statement proved here assumes that `f` has a root.

## Proof outline

Dividing `f` by a power of `e^{iθ}` leaves a polynomial `Q` of degree `n ≥ 1` in `z = e^{iθ}`, with
all its roots on the unit circle and `|Q| ≤ 1` there. On the circle `|n Q - z Q'| = |z Q'|`, and
interpolation at `n`-th roots with Fejér weights gives `|n Q - z Q'| ≤ n / 2`. The quotient
`w = -z Q' / (n Q - z Q')` is bounded by `1` in the unit disc, vanishes at `0` and is unimodular
almost everywhere on the circle, so `θ ↦ w (e^{iθ})` preserves arc length. As
`n Q = (n Q - z Q') (1 - w)`, the integral of `|Q|` is at most `1 / 2 * ∫ |1 - e^{iθ}| dθ = 4`.
-/

@[expose] public section

namespace MathlibExt.Analysis.RealRootedTrigPolynomialIntegralErdosProblem225Wanted

/-!
Source: T. F. Bloom, Erdős Problems, Problem #225, https://www.erdosproblems.com/225 (status
PROVED). UnsolvedMath record UM-30006777 (`EP-225`), dataset ulamai/UnsolvedMath v1.8.0, CC BY 4.0.

Roots are zeros of `f` as an entire function of complex `θ`. The statement adds that `f` has a root:
a polynomial without roots is `c e^{imθ}`, for which `∫ |f| = 2π > 4`. Writing `∑ c_k z^k = z^m
Q(z)` with `Q(0) ≠ 0`, the roots of `f` correspond to the roots of `Q`, so the hypotheses say that
`Q` is nonconstant with all roots on the unit circle, the setting of Saff and Sheil-Small. Compared
with the formal-conjectures statement `ErdosProblems/225.lean` (normalized by `n ≥ 1`, `c₀ c_n ≠ 0`,
equivalent; no code imported).
-/

/-- The trigonometric polynomial `f(θ) = ∑_{k=0}^n c_k e^{ikθ}`, as a function of complex `θ`. -/
noncomputable def trigPoly (n : ℕ) (c : ℕ → ℂ) (θ : ℂ) : ℂ :=
  ∑ k ∈ Finset.range (n + 1), c k * Complex.exp (Complex.I * k * θ)

/--
**Erdős Problem 225 on the $L^1$ norm of real-rooted trigonometric polynomials.**
If the trigonometric polynomial $f(\theta) = \sum_{k=0}^{n} c_k e^{ik\theta}$, with complex
coefficients $c_k$, has a zero, all of its zeros are real, and
$\max_{\theta \in [0, 2\pi]} |f(\theta)| = 1$, then $\int_0^{2\pi} |f(\theta)|\,d\theta \le 4$. The
existence of a zero is an explicit hypothesis here; the source does not spell it out.

Source claims: T. F. Bloom, *Erdős Problems*, Problem #225: "Let
$f(\theta) = \sum_{0\leq k\leq n}c_k e^{ik\theta}$ be a trigonometric polynomial all of whose roots
are real, such that $\max_{\theta\in [0,2\pi]}\lvert f(\theta)\rvert=1$. Then
$\int_0^{2\pi}\lvert f(\theta)\rvert \mathrm{d}\theta \leq 4$." "This was solved independently by
Kristiansen [Kr74] (only in the case when $c_k\in\mathbb{R}$) and Saff and Sheil-Small [SaSh74] (for
general $c_k\in \mathbb{C}$). (The original proof of Kristiansen contained an error which was later
fixed in [Kr76].)"

Source: Erdős Problem 225, as stated by T. F. Bloom, *Erdős Problems*,
<https://www.erdosproblems.com/latex/225>, statement and resolution note.
-/
def realRootedTrigPolynomialIntegralLeFour : Prop :=
  ∀ (n : ℕ) (c : ℕ → ℂ), (∃ θ : ℂ, trigPoly n c θ = 0) →
    (∀ θ : ℂ, trigPoly n c θ = 0 → θ.im = 0) →
    (∀ θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi), ‖trigPoly n c θ‖ ≤ 1) →
    (∃ θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi), ‖trigPoly n c θ‖ = 1) →
    ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖trigPoly n c θ‖ ≤ 4

section Interpolation

open Polynomial Complex Finset

-- Power sums over the translates `ρ ω ^ k` of the `n`-th roots of unity.
private lemma sum_rootShift_pow {n : ℕ} {ρ ω : ℂ} (hω : IsPrimitiveRoot ω n)
    (e : ℕ) : ∑ k ∈ range n, (ρ * ω ^ k) ^ e = if n ∣ e then (n : ℂ) * ρ ^ e else 0 := by
  have h : ∀ k, (ρ * ω ^ k) ^ e = ρ ^ e * (ω ^ e) ^ k := fun k => by
    rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm k e]
  simp_rw [h, ← mul_sum]
  split_ifs with hd
  · rw [(hω.pow_eq_one_iff_dvd e).2 hd]
    simp [mul_comm]
  · have h1 : ω ^ e ≠ 1 := fun h' => hd ((hω.pow_eq_one_iff_dvd e).1 h')
    have h2 := mul_neg_geom_sum (ω ^ e) n
    rw [← pow_mul, mul_comm e n, pow_mul, hω.pow_eq_one, one_pow, sub_self] at h2
    rw [(mul_eq_zero.1 h2).resolve_left (sub_ne_zero.2 h1.symm), mul_zero]

-- Exactly one of the exponents `a, …, a + n - 1` is a multiple of `n`: it is `n` or `2 n`.
private lemma sum_window {n a : ℕ} (ha : 1 ≤ a) (ha' : a ≤ 2 * n) {ρ ω v : ℂ}
    (hω : IsPrimitiveRoot ω n) (hρ : ρ ^ n = v) :
    ∑ l ∈ range n, ∑ k ∈ range n, (ρ * ω ^ k) ^ (a + l) =
      (n : ℂ) * if a ≤ n then v else v ^ 2 := by
  simp_rw [sum_rootShift_pow hω]
  split_ifs with h
  · rw [sum_eq_single (n - a)]
    · rw [Nat.add_sub_cancel' h, ite_eq_left dvd_rfl, hρ]
    · intro l hl hne
      refine ite_eq_right fun ⟨c, hc⟩ => ?_
      have hl := mem_range.1 hl
      have : c = 1 := by
        have h1 : 0 < c := Nat.pos_of_ne_zero (by rintro rfl; omega)
        have h2 : c < 2 := by
          by_contra! h2
          have := Nat.mul_le_mul_left n h2
          omega
        omega
      subst this; omega
    · intro h'; exact absurd (mem_range.2 (by omega)) h'
  · rw [sum_eq_single (2 * n - a)]
    · rw [Nat.add_sub_cancel' ha', ite_eq_left (Dvd.intro_left 2 rfl), mul_comm 2 n, pow_mul, hρ]
    · intro l hl hne
      refine ite_eq_right fun ⟨c, hc⟩ => ?_
      have hl := mem_range.1 hl
      have : c = 2 := by
        have h1 : 1 < c := by
          by_contra! h2
          have := Nat.mul_le_mul_left n h2
          omega
        have h2 : c < 3 := by
          by_contra! h2
          have := Nat.mul_le_mul_left n h2
          omega
        omega
      subst this; omega
    · intro h'; exact absurd (mem_range.2 (by omega)) h'

-- Moments of the squared geometric sums over the `n`-th roots of `v`.
private lemma sum_fejer {n m : ℕ} (hn : 0 < n) (hm : m ≤ n) {ρ ω v : ℂ}
    (hω : IsPrimitiveRoot ω n) (hρ : ρ ^ n = v) :
    ∑ k ∈ range n, (ρ * ω ^ k) ^ (m + 1) * (∑ j ∈ range n, (ρ * ω ^ k) ^ j) ^ 2 =
      n * (((n : ℂ) - m) * v + m * v ^ 2) := by
  have h : ∀ k, (ρ * ω ^ k) ^ (m + 1) * (∑ j ∈ range n, (ρ * ω ^ k) ^ j) ^ 2 =
      ∑ j ∈ range n, ∑ l ∈ range n, (ρ * ω ^ k) ^ (m + 1 + j + l) := fun k => by
    rw [sq, sum_mul_sum, mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [mul_sum]
    exact sum_congr rfl fun l _ => by ring
  simp_rw [h]
  rw [sum_comm]
  have h2 : ∀ j ∈ range n, ∑ k ∈ range n, ∑ l ∈ range n, (ρ * ω ^ k) ^ (m + 1 + j + l) =
      (n : ℂ) * if m + 1 + j ≤ n then v else v ^ 2 := fun j hj => by
    have := mem_range.1 hj
    rw [sum_comm]
    exact sum_window (by omega) (by omega) hω hρ
  rw [sum_congr rfl h2, ← mul_sum]
  congr 1
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le' hm
  rw [sum_range_add]
  rw [sum_congr rfl fun j hj => ite_eq_left (by have := mem_range.1 hj; omega),
    sum_congr rfl fun j hj => ite_eq_right (by omega)]
  simp

-- On the unit circle those squares are, up to a phase, nonnegative Fejér weights.
private lemma fejer_weight {n : ℕ} {η v : ℂ} (hη : ‖η‖ = 1) (hv : η ^ n = v) :
    η * (∑ j ∈ range n, η ^ j) ^ 2 = v * ((‖∑ j ∈ range n, η ^ j‖ ^ 2 : ℝ) : ℂ) := by
  have h0 : η ≠ 0 := by rintro rfl; simp at hη
  have hc : v * (starRingEnd ℂ) (∑ j ∈ range n, η ^ j) = η * ∑ j ∈ range n, η ^ j := by
    rw [map_sum, mul_sum, mul_sum, ← sum_range_reflect]
    refine sum_congr rfl fun j hj => ?_
    have hj := mem_range.1 hj
    rw [map_pow, ← Complex.inv_eq_conj hη, ← hv, inv_pow, ← div_eq_mul_inv,
      div_eq_iff (pow_ne_zero _ h0), ← pow_succ', ← pow_add]
    congr 1; omega
  rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
  linear_combination -(∑ j ∈ range n, η ^ j) * hc

-- Interpolating at the `n`-th roots of `v` with Fejér weights bounds `(n P - z P') + v z P'` by `n`
-- on the unit circle, for every unimodular `v`, when `|P| ≤ 1` there.
private lemma norm_reverse_add_le {n : ℕ} (hn : 0 < n) {P : ℂ[X]} (hP : P.natDegree ≤ n)
    (hb : ∀ z : ℂ, ‖z‖ = 1 → ‖P.eval z‖ ≤ 1) {z v : ℂ} (hz : ‖z‖ = 1) (hv : ‖v‖ = 1) :
    ‖(n * P.eval z - z * P.derivative.eval z) + v * (z * P.derivative.eval z)‖ ≤ n := by
  obtain ⟨ρ, hρ⟩ := IsAlgClosed.exists_pow_nat_eq v hn
  have hω := Complex.isPrimitiveRoot_exp n hn.ne'
  set ω := exp (2 * Real.pi * I / n)
  have hρ1 : ‖ρ‖ = 1 := by
    rw [← pow_eq_one_iff_of_nonneg (norm_nonneg ρ) hn.ne', ← norm_pow, hρ, hv]
  have hω1 : ‖ω‖ = 1 := hω.norm'_eq_one hn.ne'
  have hη : ∀ k, ‖ρ * ω ^ k‖ = 1 := fun k => by simp [hρ1, hω1]
  have hηn : ∀ k, (ρ * ω ^ k) ^ n = v := fun k => by
    rw [mul_pow, hρ, ← pow_mul, mul_comm k n, pow_mul, hω.pow_eq_one, one_pow, mul_one]
  have hv0 : v ≠ 0 := by rintro rfl; simp at hv
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  set K : ℕ → ℝ := fun k => ‖∑ j ∈ range n, (ρ * ω ^ k) ^ j‖ ^ 2 with hK
  have hmom : ∀ m ≤ n, ∑ k ∈ range n, (K k : ℂ) * (ρ * ω ^ k) ^ m =
      n * (((n : ℂ) - m) + m * v) := fun m hm => by
    have h := sum_fejer hn hm hω hρ
    have h2 : ∀ k, (ρ * ω ^ k) ^ (m + 1) * (∑ j ∈ range n, (ρ * ω ^ k) ^ j) ^ 2 =
        v * ((K k : ℂ) * (ρ * ω ^ k) ^ m) := fun k => by
      rw [pow_succ, mul_assoc, fejer_weight (hη k) (hηn k)]; ring
    simp_rw [h2, ← mul_sum] at h
    apply mul_left_cancel₀ hv0
    rw [h]; ring
  have heval : ∀ w : ℂ, P.eval w = ∑ m ∈ range (n + 1), P.coeff m * w ^ m := fun w =>
    eval_eq_sum_range' (by omega) w
  have hder : z * P.derivative.eval z = ∑ m ∈ range (n + 1), m * (P.coeff m * z ^ m) := by
    rw [derivative_eval, sum_over_range' _ (by simp) (n + 1) (by omega), mul_sum]
    refine sum_congr rfl fun m _ => ?_
    rcases m with _ | m
    · simp
    · rw [Nat.add_sub_cancel]; push_cast; ring
  have hkey : (n : ℂ) * ((n * P.eval z - z * P.derivative.eval z) +
      v * (z * P.derivative.eval z)) = ∑ k ∈ range n, (K k : ℂ) * P.eval (ρ * ω ^ k * z) := by
    simp_rw [heval (_ * z), mul_sum]
    rw [sum_comm, hder, heval z, mul_sum, ← sum_sub_distrib, mul_sum, ← sum_add_distrib, mul_sum]
    refine sum_congr rfl fun m hm => ?_
    have h := hmom m (by have := mem_range.1 hm; omega)
    rw [sum_congr rfl (g := fun k => P.coeff m * z ^ m * ((K k : ℂ) * (ρ * ω ^ k) ^ m))
      fun k _ => by rw [mul_pow]; ring, ← mul_sum, h]
    ring
  have hsum : ∑ k ∈ range n, K k = (n : ℝ) * n := by
    have h := hmom 0 (Nat.zero_le _)
    simp only [pow_zero, mul_one, Nat.cast_zero, sub_zero, zero_mul, add_zero] at h
    exact_mod_cast h
  have hle : (n : ℝ) * ‖(n * P.eval z - z * P.derivative.eval z) +
      v * (z * P.derivative.eval z)‖ ≤ n * n := by
    rw [← Complex.norm_natCast n, ← norm_mul, hkey, Complex.norm_natCast, ← hsum]
    refine norm_sum_le_of_le _ fun k _ => ?_
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    exact mul_le_of_le_one_right (by positivity) (hb _ (by rw [norm_mul, hη, hz, one_mul]))
  exact le_of_mul_le_mul_left hle (by positivity)

end Interpolation

open Polynomial Complex MeasureTheory Set Filter Metric
open scoped Topology Real

-- `Re (z / (z - r))` is `1 / 2` when `|z| = |r|`, and smaller when `|z| < |r|`.
private lemma one_sub_two_mul_re_div (z r : ℂ) (h : z ≠ r) :
    1 - 2 * (z / (z - r)).re = (‖r‖ ^ 2 - ‖z‖ ^ 2) / ‖z - r‖ ^ 2 := by
  have h0 : normSq (z - r) ≠ 0 := normSq_eq_zero.not.2 (sub_ne_zero.2 h)
  rw [div_re, ← normSq_eq_norm_sq, ← normSq_eq_norm_sq, ← normSq_eq_norm_sq]
  field_simp
  simp only [normSq_apply, sub_re, sub_im]
  ring

-- Partial fractions of `Q' / Q` compare `n Q - z Q'` with `z Q'`.
private lemma norm_sq_sub_norm_sq {Q : ℂ[X]} {z : ℂ} (hz : Q.eval z ≠ 0) :
    ‖Q.natDegree * Q.eval z - z * Q.derivative.eval z‖ ^ 2 - ‖z * Q.derivative.eval z‖ ^ 2 =
      Q.natDegree * ‖Q.eval z‖ ^ 2 *
        (Q.roots.map fun r => (‖r‖ ^ 2 - ‖z‖ ^ 2) / ‖z - r‖ ^ 2).sum := by
  have hQ : Q ≠ 0 := by rintro rfl; simp at hz
  set g := z * Q.derivative.eval z / Q.eval z with hg
  have hD : z * Q.derivative.eval z = g * Q.eval z := by rw [hg, div_mul_cancel₀ _ hz]
  have hgs : g = (Q.roots.map fun r => z / (z - r)).sum := by
    rw [hg, mul_div_assoc,
      (IsAlgClosed.splits Q).eval_derivative_div_eval_of_ne_zero hz, ← Multiset.sum_map_mul_left]
    simp [div_eq_mul_inv]
  have hre : (Q.roots.map fun r => (‖r‖ ^ 2 - ‖z‖ ^ 2) / ‖z - r‖ ^ 2).sum =
      Q.natDegree - 2 * g.re := by
    have h1 : g.re = (Q.roots.map fun r => (z / (z - r)).re).sum := by
      rw [hgs, ← coe_reAddGroupHom, map_multiset_sum, Multiset.map_map]; rfl
    rw [Multiset.map_congr rfl (g := fun r => 1 - 2 * (z / (z - r)).re), Multiset.sum_map_sub,
      Multiset.sum_map_mul_left, h1, (IsAlgClosed.splits Q).natDegree_eq_card_roots]
    · simp
    · intro r hr
      refine (one_sub_two_mul_re_div z r ?_).symm
      rintro rfl
      exact hz (mem_roots hQ |>.1 hr)
  rw [hre, hD, ← sub_mul, norm_mul, norm_mul, mul_pow, mul_pow, ← sub_mul]
  simp only [← normSq_eq_norm_sq, normSq_apply, sub_re, sub_im, natCast_re, natCast_im]
  ring

private lemma norm_eq_on_circle {Q : ℂ[X]} (hr : ∀ r ∈ Q.roots, ‖r‖ = 1) {z : ℂ} (hz : ‖z‖ = 1) :
    ‖Q.natDegree * Q.eval z - z * Q.derivative.eval z‖ = ‖z * Q.derivative.eval z‖ := by
  by_cases h : Q.eval z = 0
  · simp [h]
  · have h1 := norm_sq_sub_norm_sq h
    rw [Multiset.map_congr rfl (g := fun _ => (0 : ℝ)) fun r h' => by simp [hr r h', hz]] at h1
    simp only [Multiset.map_const', Multiset.sum_replicate, smul_zero, mul_zero] at h1
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (sub_eq_zero.1 h1)

private lemma norm_lt_in_disc {Q : ℂ[X]} (hd : 0 < Q.natDegree) (hr : ∀ r ∈ Q.roots, ‖r‖ = 1)
    {z : ℂ} (hz : ‖z‖ < 1) :
    ‖z * Q.derivative.eval z‖ < ‖Q.natDegree * Q.eval z - z * Q.derivative.eval z‖ := by
  have hQ : Q ≠ 0 := by rintro rfl; simp at hd
  have h : Q.eval z ≠ 0 := fun h => hz.ne (hr z ((mem_roots hQ).2 h))
  have h1 := norm_sq_sub_norm_sq h
  have hne : Q.roots ≠ 0 := by
    rw [← Multiset.card_pos, ← (IsAlgClosed.splits Q).natDegree_eq_card_roots]; exact hd
  have hpos : 0 < (Q.roots.map fun r => (‖r‖ ^ 2 - ‖z‖ ^ 2) / ‖z - r‖ ^ 2).sum := by
    refine lt_of_eq_of_lt (by simp) (Multiset.sum_lt_sum_of_nonempty (f := fun _ => (0 : ℝ)) hne
      fun r h' => ?_)
    have h2 : z - r ≠ 0 := sub_ne_zero.2 fun h2 => hz.ne (h2 ▸ hr r h')
    have h3 := hr r h'
    have h4 := norm_nonneg z
    have : 0 < ‖r‖ ^ 2 - ‖z‖ ^ 2 := by rw [h3]; nlinarith
    positivity
  have h2 : 0 < (Q.natDegree : ℝ) * ‖Q.eval z‖ ^ 2 *
      (Q.roots.map fun r => (‖r‖ ^ 2 - ‖z‖ ^ 2) / ‖z - r‖ ^ 2).sum := by positivity
  exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) (by linarith)

-- Mean value property on the circles of radius `r < 1`, followed by dominated convergence `r → 1`.
private lemma integral_pow_eq_zero {w : ℂ → ℂ} (hd : DifferentiableOn ℂ w (ball 0 1))
    (hb : ∀ z ∈ ball (0 : ℂ) 1, ‖w z‖ ≤ 1) (h0 : w 0 = 0)
    (hc : ∀ᵐ θ : ℝ, ContinuousAt w (exp (θ * I))) {k : ℕ} (hk : k ≠ 0) :
    ∫ θ in (0 : ℝ)..(2 * π), w (exp (θ * I)) ^ k = 0 := by
  have hmem : ∀ r ∈ Ioo (0 : ℝ) 1, ∀ θ : ℝ, (r : ℂ) * exp (θ * I) ∈ ball (0 : ℂ) 1 := by
    intro r hr θ
    simpa [norm_exp_ofReal_mul_I, abs_of_pos hr.1] using hr.2
  have hev : ∀ᶠ r : ℝ in 𝓝[<] 1, r ∈ Ioo (0 : ℝ) 1 := Ioo_mem_nhdsLT one_pos
  have hlim : Tendsto (fun r : ℝ => ∫ θ in (0 : ℝ)..(2 * π), w (r * exp (θ * I)) ^ k)
      (𝓝[<] 1) (𝓝 (∫ θ in (0 : ℝ)..(2 * π), w (exp (θ * I)) ^ k)) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => 1) ?_ ?_
      (by simp) ?_
    · filter_upwards [hev] with r hr
      refine Continuous.aestronglyMeasurable ?_
      refine (hd.continuousOn.comp_continuous (by fun_prop) (hmem r hr)).pow k
    · filter_upwards [hev] with r hr
      refine Eventually.of_forall fun θ _ => ?_
      rw [norm_pow]
      exact pow_le_one₀ (norm_nonneg _) (hb _ (hmem r hr θ))
    · filter_upwards [hc] with θ hθ _
      have h1 : Tendsto (fun r : ℝ => (r : ℂ) * exp (θ * I)) (𝓝[<] 1) (𝓝 (exp (θ * I))) := by
        have : Continuous fun r : ℝ => (r : ℂ) * exp (θ * I) := by fun_prop
        simpa using (this.tendsto 1).mono_left nhdsWithin_le_nhds
      exact (hθ.tendsto.comp h1).pow k
  refine tendsto_nhds_unique hlim (tendsto_const_nhds.congr' ?_)
  filter_upwards [hev] with r hr
  have h2 : Real.circleAverage (fun z => w z ^ k) 0 r = w 0 ^ k := by
    refine circleAverage_of_differentiable_on_off_countable countable_empty ?_ ?_
    · refine (hd.continuousOn.mono ?_).pow k
      rw [abs_of_pos hr.1]; exact closedBall_subset_ball hr.2
    · intro z hz
      rw [sdiff_empty, abs_of_pos hr.1] at hz
      exact ((hd.differentiableAt (isOpen_ball.mem_nhds (ball_subset_ball hr.2.le hz)))).pow k
  rw [Real.circleAverage_def, h0, zero_pow hk, smul_eq_zero] at h2
  simpa [circleMap] using (h2.resolve_left (by positivity)).symm

-- A bounded analytic function fixing `0` and unimodular on the circle preserves arc length: the two
-- sides agree on the monomials `AddCircle.fourier k`, whose span is dense.
private lemma integral_comp_inner {w : ℂ → ℂ} (hd : DifferentiableOn ℂ w (ball 0 1))
    (hb : ∀ z ∈ ball (0 : ℂ) 1, ‖w z‖ ≤ 1) (h0 : w 0 = 0) (hm : Measurable w)
    (hc : ∀ᵐ θ : ℝ, ContinuousAt w (exp (θ * I)))
    (h1 : ∀ᵐ θ : ℝ, ‖w (exp (θ * I))‖ = 1) (F : C(AddCircle (2 * π), ℂ)) :
    ∫ θ in (0 : ℝ)..(2 * π), F (arg (w (exp (θ * I))) : AddCircle (2 * π)) =
      ∫ θ in (0 : ℝ)..(2 * π), F (θ : AddCircle (2 * π)) := by
  have : Fact (0 < 2 * π) := ⟨by positivity⟩
  -- Integration against any measurable phase is a continuous linear functional.
  have hint : ∀ W : ℝ → AddCircle (2 * π), Measurable W → ∀ F : C(AddCircle (2 * π), ℂ),
      IntervalIntegrable (fun θ => F (W θ)) volume 0 (2 * π) := fun W hW F =>
    intervalIntegrable_const (c := ‖F‖) |>.mono_fun
      (F.continuous.measurable.comp hW).aestronglyMeasurable
      (Eventually.of_forall fun θ => by simpa using F.norm_coe_le_norm (W θ))
  let L : (W : ℝ → AddCircle (2 * π)) → Measurable W → (C(AddCircle (2 * π), ℂ) →L[ℂ] ℂ) :=
    fun W hW => LinearMap.mkContinuous
      { toFun := fun F => ∫ θ in (0 : ℝ)..(2 * π), F (W θ)
        map_add' := fun F G => intervalIntegral.integral_add (hint W hW F) (hint W hW G)
        map_smul' := fun c F => intervalIntegral.integral_const_mul c _ } (2 * π) fun F => by
          have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 2 * π)
            (f := fun θ => F (W θ)) (C := ‖F‖) fun θ _ => F.norm_coe_le_norm (W θ)
          simp only [sub_zero, abs_of_pos (Fact.out : 0 < 2 * π), mul_comm ‖F‖] at this
          exact this
  have hW1 : Measurable fun θ : ℝ => (arg (w (exp (θ * I))) : AddCircle (2 * π)) :=
    (AddCircle.measurable_mk').comp (measurable_arg.comp (hm.comp (by fun_prop)))
  have hW2 : Measurable fun θ : ℝ => (θ : AddCircle (2 * π)) := AddCircle.measurable_mk'
  have hpow : ∀ k : ℕ, ∫ θ in (0 : ℝ)..(2 * π),
      AddCircle.fourier k (arg (w (exp (θ * I))) : AddCircle (2 * π)) =
      ∫ θ in (0 : ℝ)..(2 * π), AddCircle.fourier k (θ : AddCircle (2 * π)) := fun k => by
    rcases eq_or_ne k 0 with rfl | hk
    · simp
    have e1 : ∀ x : ℝ, AddCircle.fourier k (x : AddCircle (2 * π)) = exp (x * I) ^ k := fun x => by
      rw [AddCircle.fourier_coe_apply, ← Complex.exp_nat_mul]
      congr 1
      have : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
      push_cast; field_simp
    simp_rw [e1]
    have h2 : ∫ θ in (0 : ℝ)..(2 * π), exp (θ * I) ^ k = 0 :=
      integral_pow_eq_zero (w := id) differentiableOn_id
        (fun z hz => (mem_ball_zero_iff.1 hz).le) rfl
        (Eventually.of_forall fun θ => continuousAt_id) hk
    rw [h2, ← integral_pow_eq_zero hd hb h0 hc hk]
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [h1] with θ hθ _
    have := norm_mul_exp_arg_mul_I (w (exp (θ * I)))
    rw [hθ, ofReal_one, one_mul] at this
    rw [this]
  have hz : ∀ k : ℤ, L _ hW1 (AddCircle.fourier k) = L _ hW2 (AddCircle.fourier k) := by
    intro k
    change ∫ θ in (0 : ℝ)..(2 * π), AddCircle.fourier k _ =
      ∫ θ in (0 : ℝ)..(2 * π), AddCircle.fourier k _
    obtain ⟨m, rfl | rfl⟩ := k.eq_nat_or_neg
    · exact hpow m
    · simp_rw [AddCircle.fourier_neg]
      rw [intervalIntegral.intervalIntegral_conj, intervalIntegral.intervalIntegral_conj, hpow m]
  have hker : (Submodule.span ℂ (range (@AddCircle.fourier (2 * π)))).topologicalClosure ≤
      (L _ hW1 - L _ hW2).ker := by
    refine Submodule.topologicalClosure_minimal _ ?_ (ContinuousLinearMap.isClosed_ker _)
    rw [Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    simp [hz k]
  rw [AddCircle.span_fourier_closure_eq_top] at hker
  exact sub_eq_zero.1 (hker (Submodule.mem_top (x := F)))

private lemma integral_norm_one_sub_exp :
    ∫ θ in (0 : ℝ)..(2 * π), ‖1 - exp (θ * I)‖ = 8 := by
  have h : ∀ θ ∈ uIcc 0 (2 * π), ‖1 - exp (θ * I)‖ = 2 * Real.sin (θ / 2) := fun θ hθ => by
    rw [uIcc_of_le (by positivity)] at hθ
    rw [norm_sub_rev, mul_comm (θ : ℂ) I, norm_exp_I_mul_ofReal_sub_one, Real.norm_of_nonneg]
    have := Real.sin_nonneg_of_nonneg_of_le_pi (x := θ / 2) (by linarith [hθ.1])
      (by linarith [hθ.2])
    positivity
  rw [intervalIntegral.integral_congr h, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_div _ two_ne_zero, integral_sin]
  norm_num

private lemma integral_norm_one_sub_inner {w : ℂ → ℂ} (hd : DifferentiableOn ℂ w (ball 0 1))
    (hb : ∀ z ∈ ball (0 : ℂ) 1, ‖w z‖ ≤ 1) (h0 : w 0 = 0) (hm : Measurable w)
    (hc : ∀ᵐ θ : ℝ, ContinuousAt w (exp (θ * I)))
    (h1 : ∀ᵐ θ : ℝ, ‖w (exp (θ * I))‖ = 1) :
    ∫ θ in (0 : ℝ)..(2 * π), ‖1 - w (exp (θ * I))‖ = 8 := by
  let F : C(AddCircle (2 * π), ℂ) := ⟨fun x => (‖1 - AddCircle.fourier 1 x‖ : ℝ), by fun_prop⟩
  have e1 : ∀ x : ℝ, F (x : AddCircle (2 * π)) = (‖1 - exp (x * I)‖ : ℝ) := fun x => by
    change ((‖1 - AddCircle.fourier 1 (x : AddCircle (2 * π))‖ : ℝ) : ℂ) = _
    rw [AddCircle.fourier_coe_apply]
    have : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    congr 5
    push_cast; field_simp
  have h := integral_comp_inner hd hb h0 hm hc h1 F
  simp_rw [e1] at h
  rw [intervalIntegral.integral_ofReal, intervalIntegral.integral_ofReal, ofReal_inj,
    integral_norm_one_sub_exp] at h
  rw [← h]
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [h1] with θ hθ _
  have := norm_mul_exp_arg_mul_I (w (exp (θ * I)))
  rw [hθ, ofReal_one, one_mul] at this
  rw [this]

-- With `D = n Q - z Q'` and `w = -z Q' / D`, one has `n Q = D (1 - w)` and `|D| ≤ n / 2`.
private lemma integral_norm_eval_le {Q : ℂ[X]} (hd : 0 < Q.natDegree)
    (hr : ∀ r ∈ Q.roots, ‖r‖ = 1) (hb : ∀ z : ℂ, ‖z‖ = 1 → ‖Q.eval z‖ ≤ 1) :
    ∫ θ in (0 : ℝ)..(2 * π), ‖Q.eval (exp (θ * I))‖ ≤ 4 := by
  have hQ : Q ≠ 0 := by rintro rfl; simp at hd
  have hn0 : (0 : ℝ) < Q.natDegree := Nat.cast_pos.2 hd
  set N : ℂ → ℂ := fun z => z * Q.derivative.eval z with hN
  set D : ℂ → ℂ := fun z => Q.natDegree * Q.eval z - z * Q.derivative.eval z with hD
  have hNc : Differentiable ℂ N := by fun_prop
  have hDc : Differentiable ℂ D := by fun_prop
  have hD0 : ∀ z : ℂ, ‖z‖ < 1 → D z ≠ 0 := fun z hz h => by
    have h1 : ‖N z‖ < ‖D z‖ := norm_lt_in_disc hd hr hz
    rw [h, norm_zero] at h1
    exact h1.not_ge (norm_nonneg _)
  have hD1 : ∀ z : ℂ, ‖z‖ = 1 → Q.eval z ≠ 0 → D z ≠ 0 := fun z hz hq h => by
    have h1 : ‖D z‖ = ‖N z‖ := norm_eq_on_circle hr hz
    rw [h, norm_zero, eq_comm, norm_eq_zero] at h1
    have h2 : (Q.natDegree : ℂ) * Q.eval z = D z + N z := by simp only [hD, hN]; ring
    rw [h, h1, add_zero] at h2
    exact mul_ne_zero (Nat.cast_ne_zero.2 hd.ne') hq h2
  -- The sharp bound `‖D z‖ ≤ n / 2` on the unit circle.
  have hhalf : ∀ z : ℂ, ‖z‖ = 1 → 2 * ‖D z‖ ≤ Q.natDegree := fun z hz => by
    have h1 : ‖D z‖ = ‖N z‖ := norm_eq_on_circle hr hz
    by_cases h : N z = 0
    · rw [h1, h, norm_zero, mul_zero]; exact hn0.le
    · have h2 := norm_reverse_add_le hd le_rfl hb hz (v := D z / N z)
        (by rw [norm_div, h1, div_self (norm_ne_zero_iff.2 h)])
      change ‖D z + D z / N z * N z‖ ≤ _ at h2
      rwa [div_mul_cancel₀ _ h, ← two_mul, norm_mul, Complex.norm_ofNat] at h2
  set w : ℂ → ℂ := fun z => -N z / D z with hw
  have hae : ∀ᵐ θ : ℝ, Q.eval (exp (θ * I)) ≠ 0 := by
    have h1 : (circleMap 0 1 ⁻¹' {z | Q.IsRoot z}).Countable :=
      (Q.finite_setOfPred_isRoot hQ).countable.preimage_circleMap 0 one_ne_zero
    filter_upwards [h1.ae_notMem volume] with θ hθ h
    exact hθ (by simpa [circleMap] using h)
  have hmain := integral_norm_one_sub_inner (w := w)
    (fun z hz => ((hNc z).neg.div (hDc z)
      (hD0 z (mem_ball_zero_iff.1 hz))).differentiableWithinAt)
    (fun z hz => by
      have h1 : ‖N z‖ < ‖D z‖ := norm_lt_in_disc hd hr (mem_ball_zero_iff.1 hz)
      rw [hw, norm_div, norm_neg]
      exact div_le_one_of_le₀ h1.le (norm_nonneg _))
    (by simp [hw, hN])
    (hNc.continuous.measurable.neg.div hDc.continuous.measurable)
    (by
      filter_upwards [hae] with θ hθ
      exact (hNc.continuous.continuousAt.neg).div hDc.continuous.continuousAt
        (hD1 _ (norm_exp_ofReal_mul_I θ) hθ))
    (by
      filter_upwards [hae] with θ hθ
      have h1 : ‖D _‖ = ‖N _‖ := norm_eq_on_circle hr (norm_exp_ofReal_mul_I θ)
      rw [hw, norm_div, norm_neg, ← h1,
        div_self (norm_ne_zero_iff.2 (hD1 _ (norm_exp_ofReal_mul_I θ) hθ))])
  have hint : IntervalIntegrable (fun θ : ℝ => ‖1 - w (exp (θ * I))‖) volume 0 (2 * π) := by
    by_contra h
    rw [intervalIntegral.integral_undef h] at hmain
    norm_num at hmain
  calc ∫ θ in (0 : ℝ)..(2 * π), ‖Q.eval (exp (θ * I))‖
      ≤ ∫ θ in (0 : ℝ)..(2 * π), 1 / 2 * ‖1 - w (exp (θ * I))‖ := by
        refine intervalIntegral.integral_mono_on (by positivity)
          (Continuous.intervalIntegrable (by fun_prop) _ _) (hint.const_mul _) fun θ _ => ?_
        have hz := norm_exp_ofReal_mul_I θ
        by_cases hq : Q.eval (exp (θ * I)) = 0
        · rw [hq, norm_zero]; positivity
        · have h1 := hD1 _ hz hq
          have h2 : (Q.natDegree : ℂ) * Q.eval (exp (θ * I)) =
              D (exp (θ * I)) * (1 - w (exp (θ * I))) := by
            rw [hw, mul_sub, mul_div_cancel₀ _ h1]; simp only [hD, hN]; ring
          have h3 := congrArg norm h2
          rw [norm_mul, norm_mul, Complex.norm_natCast] at h3
          refine le_of_mul_le_mul_left ?_ hn0
          rw [h3]
          nlinarith [hhalf _ hz, norm_nonneg (1 - w (exp (θ * I)))]
    _ = 4 := by rw [intervalIntegral.integral_const_mul, hmain]; norm_num

/--
Resolved true: Saff and Sheil-Small proved the bound for complex coefficients (Kristiansen
independently for real coefficients); equality holds for `f(θ) = (e^{iθ} - 1) / 2`.
erdosproblems.com/225 lists the problem as proved. Source: T. F. Bloom, Erdős Problems, Problem
#225, https://www.erdosproblems.com/225 (status PROVED); resolution: E. B. Saff and T. Sheil-Small,
Coefficient and integral mean estimates for algebraic and trigonometric polynomials with restricted
zeros, J. London Math. Soc. (2) 9 (1974), 16-22, erdosproblems.com/225: solved by Saff and
Sheil-Small for complex c_k (Kristiansen for real c_k), https://doi.org/10.1112/jlms/s2-9.1.16.
-/
public theorem realRootedTrigPolynomialIntegralLeFour_holds :
    realRootedTrigPolynomialIntegralLeFour := by
  intro n c ⟨θ₀, hθ₀⟩ hreal hle ⟨θ₁, _, hθ₁⟩
  set P : ℂ[X] := ∑ k ∈ Finset.range (n + 1), Polynomial.C (c k) * X ^ k with hP
  have hf : ∀ θ : ℂ, trigPoly n c θ = P.eval (exp (θ * I)) := fun θ => by
    rw [hP, eval_finsetSum, trigPoly]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [eval_C_mul, eval_X_pow, ← Complex.exp_nat_mul]
    congr 2; ring
  have hP0 : P ≠ 0 := fun h => by
    rw [hf, h, eval_zero, norm_zero] at hθ₁
    exact zero_ne_one hθ₁
  obtain ⟨Q, hPQ, hQ⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd P hP0 0
  rw [Polynomial.C_0, sub_zero] at hPQ hQ
  set m := P.rootMultiplicity 0
  have hPe : ∀ z : ℂ, P.eval z = z ^ m * Q.eval z := fun z => by
    conv_lhs => rw [hPQ]
    rw [eval_mul, eval_X_pow]
  have hQ0 : Q ≠ 0 := by rintro rfl; exact hQ (dvd_zero _)
  have hnorm : ∀ z : ℂ, ‖z‖ = 1 → ‖P.eval z‖ = ‖Q.eval z‖ := fun z hz => by
    rw [hPe, norm_mul, norm_pow, hz, one_pow, one_mul]
  have hroots : ∀ r ∈ Q.roots, ‖r‖ = 1 := fun r hr => by
    have hr' : Q.eval r = 0 := (mem_roots hQ0).1 hr
    have hr0 : r ≠ 0 := by
      rintro rfl
      exact hQ (X_dvd_iff.2 (by rwa [coeff_zero_eq_eval_zero]))
    have h1 : exp (-I * log r * I) = r := by
      rw [show -I * log r * I = log r by linear_combination -(log r) * I_mul_I, exp_log hr0]
    have h2 := hreal (-I * log r) (by rw [hf, h1, hPe, hr', mul_zero])
    rw [← h1, norm_exp, mul_I_re, h2, neg_zero, Real.exp_zero]
  have hdeg : 0 < Q.natDegree := by
    refine natDegree_pos_iff_degree_pos.2 (degree_pos_of_root hQ0 (a := exp (θ₀ * I)) ?_)
    rw [hf, hPe] at hθ₀
    exact (mul_eq_zero.1 hθ₀).resolve_left (pow_ne_zero _ (exp_ne_zero _))
  have hbound : ∀ z : ℂ, ‖z‖ = 1 → ‖Q.eval z‖ ≤ 1 := fun z hz => by
    have h2 : (0 : ℝ) < 2 * π := by positivity
    have h1 : exp ((toIcoMod h2 0 (arg z) : ℝ) * I) = z := by
      have h3 : exp (arg z * I) = z := by simpa [hz] using norm_mul_exp_arg_mul_I z
      have h4 := exp_int_mul_two_pi_mul_I (toIcoDiv h2 0 (arg z))
      rw [toIcoMod, zsmul_eq_mul]
      push_cast
      rw [sub_mul, Complex.exp_sub, mul_assoc _ (2 * (π : ℂ)) I, h4, div_one, h3]
    have h3 := toIcoMod_mem_Ico h2 0 (arg z)
    rw [zero_add] at h3
    have h4 := hle _ (Ico_subset_Icc_self h3)
    rwa [hf, h1, hnorm z hz] at h4
  have h := integral_norm_eval_le hdeg hroots hbound
  refine le_of_eq_of_le (intervalIntegral.integral_congr fun θ _ => ?_) h
  rw [hf, hnorm _ (norm_exp_ofReal_mul_I θ)]

end MathlibExt.Analysis.RealRootedTrigPolynomialIntegralErdosProblem225Wanted
