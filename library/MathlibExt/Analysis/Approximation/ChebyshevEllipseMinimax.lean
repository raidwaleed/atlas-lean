/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Approximation.ChebyshevMinimax
public import MathlibExt.Analysis.Approximation.ChebyshevSeries

import Mathlib.Algebra.Field.GeomSum
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# The monic minimax polynomial on a filled ellipse

On the closed filled ellipse with semiaxes `c cosh u` and `c sinh u`, the scaled Chebyshev
polynomial `2^{1-n} c^n T_n(z / c)` is the only monic complex polynomial of degree `n` with the
least maximum modulus, and that maximum is `2^{1-n} c^n cosh (n u)`.

Every point of the plane is `cosh (s + i θ)` for some real `s` and `θ`, and `c cosh (s + i θ)` is in
the ellipse exactly when `|s| ≤ u`. This gives the maximum of the scaled Chebyshev polynomial, as
`T_n (cosh w) = cosh (n w)`. For the lower bound, the alternating sum of a polynomial of degree less
than `n` over the `2 n` points `c cosh (u + i π j / n)` is `0`, by geometric sums of roots of unity.

## Main result

* `MathlibExt.Analysis.Approximation.ChebyshevMinimax.chebyshevMonic_unique_minimax_on_ellipse`
-/

open Filter Polynomial Topology

open Polynomial.Chebyshev (T T_complex_cosh map_T)

namespace MathlibExt.Analysis.Approximation.ChebyshevMinimax

open ChebyshevInterpolationWanted

section Parametrization

private theorem cosh_re (s θ : ℝ) :
    (Complex.cosh (s + θ * Complex.I)).re = Real.cosh s * Real.cos θ := by
  rw [Complex.cosh_add, Complex.cosh_mul_I, Complex.sinh_mul_I, ← Complex.ofReal_cosh,
    ← Complex.ofReal_sinh, ← Complex.ofReal_cos, ← Complex.ofReal_sin, ← Complex.ofReal_mul,
    ← mul_assoc, ← Complex.ofReal_mul, Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul,
    Complex.I_re, mul_zero, add_zero]

private theorem cosh_im (s θ : ℝ) :
    (Complex.cosh (s + θ * Complex.I)).im = Real.sinh s * Real.sin θ := by
  rw [Complex.cosh_add, Complex.cosh_mul_I, Complex.sinh_mul_I, ← Complex.ofReal_cosh,
    ← Complex.ofReal_sinh, ← Complex.ofReal_cos, ← Complex.ofReal_sin, ← Complex.ofReal_mul,
    ← mul_assoc, ← Complex.ofReal_mul, Complex.add_im, Complex.ofReal_im, Complex.im_ofReal_mul,
    Complex.I_im, mul_one, zero_add]

private theorem exists_cosh_eq (z : ℂ) :
    ∃ s θ : ℝ, Complex.cosh (s + θ * Complex.I) = z := by
  obtain ⟨w, hw⟩ := Complex.cos_surjective z
  refine ⟨-w.im, w.re, ?_⟩
  rw [← hw, ← Complex.cosh_mul_I]
  congr 1
  apply Complex.ext <;> simp

private theorem norm_cosh_le (s θ : ℝ) :
    ‖Complex.cosh (s + θ * Complex.I)‖ ≤ Real.cosh s := by
  refine le_of_sq_le_sq ?_ (Real.cosh_pos s).le
  rw [Complex.sq_norm, Complex.normSq_apply, cosh_re, cosh_im]
  nlinarith [Real.sinh_sq s, Real.sin_sq θ, sq_nonneg (Real.sin θ)]

/-- The distances of `cosh (s + i θ)` from the foci. -/
private theorem norm_cosh_sub_add (s θ : ℝ) :
    ‖Complex.cosh (s + θ * Complex.I) - 1‖ + ‖Complex.cosh (s + θ * Complex.I) + 1‖ =
      2 * Real.cosh s := by
  have h1 : ‖Complex.cosh (s + θ * Complex.I) - 1‖ = Real.cosh s - Real.cos θ := by
    refine (sq_eq_sq₀ (norm_nonneg _)
      (by linarith [Real.one_le_cosh s, Real.cos_le_one θ])).mp ?_
    rw [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im, cosh_re, cosh_im,
      Complex.one_re, Complex.one_im]
    linear_combination Real.sin θ ^ 2 * Real.sinh_sq s + (Real.cosh s ^ 2 - 1) * Real.sin_sq θ
  have h2 : ‖Complex.cosh (s + θ * Complex.I) + 1‖ = Real.cosh s + Real.cos θ := by
    refine (sq_eq_sq₀ (norm_nonneg _)
      (by linarith [Real.one_le_cosh s, Real.neg_one_le_cos θ])).mp ?_
    rw [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im, cosh_re, cosh_im,
      Complex.one_re, Complex.one_im]
    linear_combination Real.sin θ ^ 2 * Real.sinh_sq s + (Real.cosh s ^ 2 - 1) * Real.sin_sq θ
  rw [h1, h2]
  ring

variable {u : ℝ}

private theorem ellipse_sub_one (hu : 0 < u) (s θ : ℝ) :
    (Real.cosh s * Real.cos θ / Real.cosh u) ^ 2 +
        (Real.sinh s * Real.sin θ / Real.sinh u) ^ 2 - 1 =
      (Real.cosh s ^ 2 - Real.cosh u ^ 2) *
        (Real.cos θ ^ 2 / Real.cosh u ^ 2 + Real.sin θ ^ 2 / Real.sinh u ^ 2) := by
  have h1 : Real.sinh u ≠ 0 := (Real.sinh_pos_iff.mpr hu).ne'
  have h2 : Real.cosh u ≠ 0 := (Real.cosh_pos u).ne'
  field_simp
  linear_combination Real.sin θ ^ 2 * Real.cosh u ^ 2 * (Real.sinh_sq s - Real.sinh_sq u) +
    Real.cosh u ^ 2 * Real.sinh u ^ 2 * Real.sin_sq θ

private theorem ellipse_le_one_iff (hu : 0 < u) (s θ : ℝ) :
    (Real.cosh s * Real.cos θ / Real.cosh u) ^ 2 +
        (Real.sinh s * Real.sin θ / Real.sinh u) ^ 2 ≤ 1 ↔ |s| ≤ u := by
  have h1 : 0 < Real.sinh u ^ 2 := pow_pos (Real.sinh_pos_iff.mpr hu) 2
  have h2 : 0 < Real.cosh u ^ 2 := pow_pos (Real.cosh_pos u) 2
  have h3 : 0 < Real.cos θ ^ 2 / Real.cosh u ^ 2 + Real.sin θ ^ 2 / Real.sinh u ^ 2 := by
    have h4 : Real.sin θ ^ 2 / Real.cosh u ^ 2 ≤ Real.sin θ ^ 2 / Real.sinh u ^ 2 :=
      div_le_div_of_nonneg_left (sq_nonneg _) h1 (by linarith [Real.sinh_sq u])
    have h5 : Real.cos θ ^ 2 / Real.cosh u ^ 2 + Real.sin θ ^ 2 / Real.cosh u ^ 2 =
        1 / Real.cosh u ^ 2 := by
      rw [← add_div, Real.cos_sq_add_sin_sq]
    have h6 : 0 < 1 / Real.cosh u ^ 2 := by positivity
    linarith
  have h7 : (Real.cosh s ^ 2 - Real.cosh u ^ 2) *
      (Real.cos θ ^ 2 / Real.cosh u ^ 2 + Real.sin θ ^ 2 / Real.sinh u ^ 2) ≤ 0 ↔
        Real.cosh s ^ 2 - Real.cosh u ^ 2 ≤ 0 := by
    refine ⟨fun h => ?_, fun h => mul_nonpos_of_nonpos_of_nonneg h h3.le⟩
    by_contra! h0
    exact absurd h (not_le.mpr (mul_pos h0 h3))
  rw [← sub_nonpos, ellipse_sub_one hu, h7, sub_nonpos,
    pow_le_pow_iff_left₀ (Real.cosh_pos s).le (Real.cosh_pos u).le two_ne_zero, Real.cosh_le_cosh,
    abs_of_pos hu]

private theorem cosh_mem_closure_iff (hu : 0 < u) (s θ : ℝ) :
    Complex.cosh (s + θ * Complex.I) ∈ closure (bernsteinEllipse (Real.exp u)) ↔ |s| ≤ u := by
  have hρ : Real.exp u + (Real.exp u)⁻¹ = 2 * Real.cosh u := by
    rw [← Real.exp_neg, Real.cosh_eq]
    ring
  constructor
  · intro h
    have h1 : closure (bernsteinEllipse (Real.exp u)) ⊆
        {z : ℂ | ‖z - 1‖ + ‖z + 1‖ ≤ Real.exp u + (Real.exp u)⁻¹} := by
      refine closure_minimal (fun z hz => ?_) (isClosed_le (by fun_prop) continuous_const)
      change ‖z - 1‖ + ‖z + 1‖ ≤ Real.exp u + (Real.exp u)⁻¹
      exact le_of_lt hz
    have h2 : ‖Complex.cosh (s + θ * Complex.I) - 1‖ + ‖Complex.cosh (s + θ * Complex.I) + 1‖ ≤
      Real.exp u + (Real.exp u)⁻¹ := h1 h
    rw [norm_cosh_sub_add, hρ, mul_le_mul_iff_right₀ two_pos, Real.cosh_le_cosh,
      abs_of_pos hu] at h2
    exact h2
  · intro h
    have h1 : Tendsto (fun t : ℝ => Complex.cosh (((t * s : ℝ) : ℂ) + θ * Complex.I)) (𝓝[<] 1)
        (𝓝 (Complex.cosh (s + θ * Complex.I))) := by
      have h2 : Continuous fun t : ℝ => Complex.cosh (((t * s : ℝ) : ℂ) + θ * Complex.I) := by
        fun_prop
      simpa only [one_mul] using (h2.tendsto 1).mono_left nhdsWithin_le_nhds
    refine mem_closure_of_tendsto h1 ?_
    filter_upwards [Ioo_mem_nhdsLT (zero_lt_one : (0 : ℝ) < 1)] with t ht
    change ‖_ - 1‖ + ‖_ + 1‖ < _
    rw [norm_cosh_sub_add, hρ, mul_lt_mul_iff_right₀ two_pos, Real.cosh_lt_cosh, abs_of_pos hu,
      abs_mul, abs_of_pos ht.1]
    nlinarith [ht.1, ht.2, abs_nonneg s]

end Parametrization

section AlternatingSum

variable {n : ℕ} {ω : ℂ}

private theorem pow_eq_neg_one (hn : 0 < n) (hω : IsPrimitiveRoot ω (2 * n)) : ω ^ n = -1 := by
  have h1 : ω ^ n ≠ 1 := hω.pow_ne_one_of_pos_of_lt hn.ne' (by lia)
  have h2 : ω ^ n * ω ^ n = 1 := by rw [← pow_add, ← two_mul, hω.pow_eq_one]
  exact (mul_self_eq_one_iff.mp h2).resolve_left h1

/-- The alternating sum of a power below `n` at the points `a ω ^ j + b ω ^ (-j)`. -/
private theorem alternating_sum_pow (hn : 0 < n) (hω : IsPrimitiveRoot ω (2 * n)) (a b : ℂ) {k : ℕ}
    (hk : k < n) :
    ∑ j ∈ Finset.range (2 * n), (-1) ^ j * (a * ω ^ j + b * ω⁻¹ ^ j) ^ k = 0 := by
  have hω0 : ω ≠ 0 := hω.ne_zero (by lia)
  simp_rw [add_pow, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun l hl => ?_
  have hl' : l ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
  have h1 (j : ℕ) : (-1) ^ j * ((a * ω ^ j) ^ l * (b * ω⁻¹ ^ j) ^ (k - l) * (k.choose l : ℂ)) =
      a ^ l * b ^ (k - l) * (k.choose l : ℂ) * (-1 * (ω ^ l * ω⁻¹ ^ (k - l))) ^ j := by
    rw [mul_pow, mul_pow, mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul,
      mul_comm l j, mul_comm (k - l) j]
    ring
  simp_rw [h1]
  rw [← Finset.mul_sum, geom_sum_eq, mul_pow, mul_pow, ← pow_mul, ← pow_mul, mul_comm l, pow_mul ω,
    mul_comm (k - l), pow_mul ω⁻¹, inv_pow, hω.pow_eq_one, pow_mul]
  · norm_num
  · intro h
    have h2 : ω ^ l = ω ^ (n + (k - l)) := by
      have h3 : ω⁻¹ ^ (k - l) * ω ^ (k - l) = 1 := by
        rw [← mul_pow, inv_mul_cancel₀ hω0, one_pow]
      rw [pow_add, pow_eq_neg_one hn hω]
      linear_combination -ω ^ (k - l) * h - ω ^ l * h3
    have h4 := hω.pow_inj (by lia) (by lia) h2
    lia

private theorem alternating_sum_eval (hn : 0 < n) (hω : IsPrimitiveRoot ω (2 * n)) (a b : ℂ)
    {r : ℂ[X]} (hr : r.natDegree < n) :
    ∑ j ∈ Finset.range (2 * n), (-1) ^ j * r.eval (a * ω ^ j + b * ω⁻¹ ^ j) = 0 := by
  simp_rw [eval_eq_sum_range' hr, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun k hk => ?_
  simp_rw [mul_left_comm _ (r.coeff k)]
  rw [← Finset.mul_sum, alternating_sum_pow hn hω a b (Finset.mem_range.mp hk), mul_zero]

end AlternatingSum

/-- **The unique monic minimax polynomial on a filled ellipse.** Let `c > 0`, `u > 0` and `n ≥ 1`,
and let `K` be the closed filled ellipse with semiaxes `c cosh u` on the real axis and `c sinh u` on
the imaginary axis. It is `c` times the closure of the Bernstein ellipse of parameter `e ^ u`. Let
`Q` be `c ^ n` times the monic Chebyshev polynomial of degree `n` at `z / c`, so that
`Q z = 2 ^ (1 - n) c ^ n T_n (z / c)`, let `M = 2 ^ (1 - n) c ^ n cosh (n u)`, and write `maxNorm p`
for the supremum of `‖p z‖` over `z ∈ K`, which is attained for every complex polynomial `p`. Then:

* `Q` is monic of degree `n` and `maxNorm Q = M`;
* every other monic complex polynomial `p` of degree `n` has `M < maxNorm p`;
* the points `z j = c cosh (u + i π j / n)` are on the boundary of `K`, and every monic complex
  polynomial `p` of degree `n` satisfies `(1 / (2 n)) ∑ (-1) ^ j p (z j) = M`, with the sum over
  `0 ≤ j < 2 n`.

As `n ≥ 1`, the natural number `n - 1` in `(2 ^ (n - 1))⁻¹ = 2 ^ (1 - n)` is the usual difference.

Source: derived here. For the confocal ellipses and their parametrization see V. Ivrii, *Partial
Differential Equations*, University of Toronto,
https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf, §6.3.4. -/
public theorem chebyshevMonic_unique_minimax_on_ellipse {c u : ℝ} (hc : 0 < c) (hu : 0 < u) {n : ℕ}
    (hn : 1 ≤ n) :
    let K : Set ℂ := {z | (z.re / (c * Real.cosh u)) ^ 2 + (z.im / (c * Real.sinh u)) ^ 2 ≤ 1}
    let Q : ℂ[X] := C ((c : ℂ) ^ n) *
      ((chebyshevMonic n).map Complex.ofRealHom).comp (C (c : ℂ)⁻¹ * X)
    let M : ℝ := (2 ^ (n - 1))⁻¹ * c ^ n * Real.cosh (n * u)
    let maxNorm : ℂ[X] → ℝ := fun p => sSup ((fun z => ‖p.eval z‖) '' K)
    let z : ℕ → ℂ := fun j => c * Complex.cosh (u + Complex.I * (Real.pi * j / n))
    K = (fun w => (c : ℂ) * w) '' closure (bernsteinEllipse (Real.exp u)) ∧
    (∀ w, Q.eval w = (2 ^ (n - 1))⁻¹ * (c : ℂ) ^ n * (T ℂ n).eval (w / c)) ∧
    (∀ p : ℂ[X], IsGreatest ((fun w => ‖p.eval w‖) '' K) (maxNorm p)) ∧
    (Q.Monic ∧ Q.natDegree = n ∧ maxNorm Q = M) ∧
    (∀ p : ℂ[X], p.Monic → p.natDegree = n → p ≠ Q → M < maxNorm p) ∧
    (∀ j, z j ∈ frontier K) ∧
    ∀ p : ℂ[X], p.Monic → p.natDegree = n →
      1 / (2 * n) * ∑ j ∈ Finset.range (2 * n), (-1) ^ j * p.eval (z j) = (M : ℂ) := by
  intro K Q M maxNorm z
  have hc' : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc.ne'
  have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by lia)
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hM : 0 < M := by
    have := Real.cosh_pos (n * u)
    positivity
  have hre (w : ℂ) (a : ℝ) : ((c : ℂ) * w).re / (c * a) = w.re / a := by
    rw [Complex.re_ofReal_mul, mul_div_mul_left _ _ hc.ne']
  have him (w : ℂ) (a : ℝ) : ((c : ℂ) * w).im / (c * a) = w.im / a := by
    rw [Complex.im_ofReal_mul, mul_div_mul_left _ _ hc.ne']
  have hmem (s θ : ℝ) : (c : ℂ) * Complex.cosh (s + θ * Complex.I) ∈ K ↔ |s| ≤ u := by
    rw [← ellipse_le_one_iff hu s θ]
    change (_ / _) ^ 2 + (_ / _) ^ 2 ≤ 1 ↔ _
    rw [hre, him, cosh_re, cosh_im]
  have hparam (w : ℂ) : ∃ s θ : ℝ, w = (c : ℂ) * Complex.cosh (s + θ * Complex.I) := by
    obtain ⟨s, θ, h⟩ := exists_cosh_eq (w / c)
    exact ⟨s, θ, by rw [h, mul_div_cancel₀ _ hc']⟩
  have hK : K = (fun w => (c : ℂ) * w) '' closure (bernsteinEllipse (Real.exp u)) := by
    ext w
    obtain ⟨s, θ, rfl⟩ := hparam w
    rw [hmem, (mul_right_injective₀ hc').mem_set_image, cosh_mem_closure_iff hu]
  have hKcompact : IsCompact K := by
    refine Metric.isCompact_of_isClosed_isBounded
      (isClosed_le (by fun_prop) continuous_const) ?_
    refine (Metric.isBounded_closedBall (x := (0 : ℂ)) (r := c * Real.cosh u)).subset fun w hw => ?_
    obtain ⟨s, θ, rfl⟩ := hparam w
    rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hc.le]
    refine mul_le_mul_of_nonneg_left ((norm_cosh_le s θ).trans ?_) hc.le
    rw [Real.cosh_le_cosh, abs_of_pos hu]
    exact (hmem s θ).mp hw
  have hKne : K.Nonempty := ⟨_, (hmem u 0).mpr (abs_of_pos hu).le⟩
  have hmax (p : ℂ[X]) : IsGreatest ((fun w => ‖p.eval w‖) '' K) (maxNorm p) :=
    (hKcompact.image (by fun_prop)).isGreatest_sSup (hKne.image _)
  have hQ (w : ℂ) : Q.eval w = (2 ^ (n - 1))⁻¹ * (c : ℂ) ^ n * (T ℂ n).eval (w / c) := by
    simp only [Q, chebyshevMonic, Polynomial.map_mul, Polynomial.map_C, map_T, eval_mul, eval_C,
      eval_comp, eval_X]
    rw [div_eq_inv_mul]
    push_cast [Complex.ofRealHom_eq_coe]
    ring
  have hQcosh (v : ℂ) : Q.eval ((c : ℂ) * Complex.cosh v) =
      (2 ^ (n - 1))⁻¹ * (c : ℂ) ^ n * Complex.cosh (n * v) := by
    rw [hQ, mul_div_cancel_left₀ _ hc', T_complex_cosh]
    norm_cast
  have hcinv : (c : ℂ)⁻¹ ≠ 0 := inv_ne_zero hc'
  have hQdeg : Q.natDegree = n := by
    rw [natDegree_C_mul (pow_ne_zero _ hc'), natDegree_comp, natDegree_C_mul_X _ hcinv, mul_one,
      natDegree_map, natDegree_chebyshevMonic]
  have hQmonic : Q.Monic := by
    have h1 : ((chebyshevMonic n).map Complex.ofRealHom).Monic := (chebyshevMonic_monic n).map _
    rw [Monic, leadingCoeff_mul, leadingCoeff_C, leadingCoeff_comp
      (by rw [natDegree_C_mul_X _ hcinv]; exact one_ne_zero), h1.leadingCoeff, one_mul,
      leadingCoeff_C_mul_X, natDegree_map, natDegree_chebyshevMonic, ← mul_pow,
      mul_inv_cancel₀ hc', one_pow]
  have hz (j : ℕ) : z j =
      (c : ℂ) * Complex.cosh ((u : ℂ) + ((j * Real.pi / n : ℝ) : ℂ) * Complex.I) := by
    simp only [z]
    congr 2
    push_cast
    ring
  have hzK (j : ℕ) : z j ∈ K := by
    rw [hz, hmem]
    exact (abs_of_pos hu).le
  have hQz (j : ℕ) : Q.eval (z j) = (-1) ^ j * (M : ℂ) := by
    have h1 : (n : ℂ) * ((u : ℂ) + ((j * Real.pi / n : ℝ) : ℂ) * Complex.I) =
        ((n * u : ℝ) : ℂ) + ((j * Real.pi : ℝ) : ℂ) * Complex.I := by
      push_cast
      field_simp
    have h2 : Complex.cosh (((n * u : ℝ) : ℂ) + ((j * Real.pi : ℝ) : ℂ) * Complex.I) =
        (-1) ^ j * (Real.cosh (n * u) : ℂ) := by
      apply Complex.ext
      · rw [cosh_re, Real.cos_nat_mul_pi]
        norm_cast
        ring
      · rw [cosh_im, Real.sin_nat_mul_pi, mul_zero]
        norm_cast
    rw [hz, hQcosh, h1, h2]
    simp only [M]
    push_cast
    ring
  have hQmax : maxNorm Q = M := by
    refine (hmax Q).unique ⟨⟨z 0, hzK 0, ?_⟩, ?_⟩
    · beta_reduce
      rw [hQz, pow_zero, one_mul, Complex.norm_real, Real.norm_of_nonneg hM.le]
    · rintro _ ⟨w, hw, rfl⟩
      obtain ⟨s, θ, rfl⟩ := hparam w
      have h1 : (n : ℂ) * ((s : ℂ) + θ * Complex.I) =
          ((n * s : ℝ) : ℂ) + ((n * θ : ℝ) : ℂ) * Complex.I := by
        push_cast
        ring
      have h2 : ((2 : ℂ) ^ (n - 1))⁻¹ * (c : ℂ) ^ n = (((2 ^ (n - 1))⁻¹ * c ^ n : ℝ) : ℂ) := by
        push_cast
        rfl
      beta_reduce
      rw [hQcosh, h1, h2, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      refine mul_le_mul_of_nonneg_left ((norm_cosh_le _ _).trans ?_) (by positivity)
      rw [Real.cosh_le_cosh, abs_mul, abs_mul, abs_of_pos hu]
      exact mul_le_mul_of_nonneg_left ((hmem s θ).mp hw) (abs_nonneg _)
  -- The certificate.
  have hdiff {p : ℂ[X]} (hp : p.Monic) (hpn : p.natDegree = n) : (p - Q).degree < n := by
    have h1 : p.degree = Q.degree := by
      rw [degree_eq_natDegree hp.ne_zero, degree_eq_natDegree hQmonic.ne_zero, hpn, hQdeg]
    have h2 := degree_sub_lt_left h1 hp.ne_zero (hp.leadingCoeff.trans hQmonic.leadingCoeff.symm)
    rwa [degree_eq_natDegree hp.ne_zero, hpn] at h2
  have hsum {p : ℂ[X]} (hp : p.Monic) (hpn : p.natDegree = n) :
      ∑ j ∈ Finset.range (2 * n), (-1) ^ j * p.eval (z j) = 2 * n * (M : ℂ) := by
    have hω : IsPrimitiveRoot (Complex.exp (2 * Real.pi * Complex.I / (2 * n : ℕ))) (2 * n) :=
      Complex.isPrimitiveRoot_exp (2 * n) (by lia)
    have hzω (j : ℕ) : z j = c / 2 * Complex.exp u *
        Complex.exp (2 * Real.pi * Complex.I / (2 * n : ℕ)) ^ j + c / 2 * Complex.exp (-u) *
          (Complex.exp (2 * Real.pi * Complex.I / (2 * n : ℕ)))⁻¹ ^ j := by
      have h1 : (j : ℂ) * (2 * Real.pi * Complex.I / (2 * n : ℕ)) =
          Complex.I * (Real.pi * j / n) := by
        push_cast
        field_simp
      rw [inv_pow, ← Complex.exp_nat_mul, h1, ← Complex.exp_neg, mul_assoc, mul_assoc,
        ← Complex.exp_add, ← Complex.exp_add]
      simp only [z]
      rw [show -(u : ℂ) + -(Complex.I * (Real.pi * j / n)) =
        -(u + Complex.I * (Real.pi * j / n)) by ring, ← mul_add, ← Complex.two_cosh]
      ring
    have hr : (p - Q).natDegree < n := by
      by_cases h0 : p - Q = 0
      · rw [h0, natDegree_zero]
        exact hn
      · exact (natDegree_lt_iff_degree_lt h0).mpr (hdiff hp hpn)
    have h1 := alternating_sum_eval hn hω (c / 2 * Complex.exp u) (c / 2 * Complex.exp (-u)) hr
    simp only [← hzω, eval_sub, mul_sub, Finset.sum_sub_distrib, hQz] at h1
    rw [sub_eq_zero.mp h1]
    have h2 (j : ℕ) : (-1 : ℂ) ^ j * ((-1) ^ j * (M : ℂ)) = M := by
      rw [← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]
    simp only [h2, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    push_cast
    ring
  refine ⟨hK, hQ, hmax, ⟨hQmonic, hQdeg, hQmax⟩, fun p hp hpn hne => ?_, fun j => ?_,
    fun p hp hpn => ?_⟩
  · -- Uniqueness: equality in the certificate fixes the values at the points.
    by_contra! hle
    apply hne
    have hbound (j : ℕ) : ‖(-1) ^ j * p.eval (z j)‖ ≤ M := by
      rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
      exact ((hmax p).2 ⟨z j, hzK j, rfl⟩).trans hle
    have hreal : ∑ j ∈ Finset.range (2 * n), ((-1) ^ j * p.eval (z j)).re =
        ∑ _j ∈ Finset.range (2 * n), M := by
      rw [← Complex.re_sum, hsum hp hpn, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      norm_cast
    have hall := (Finset.sum_eq_sum_iff_of_le fun j _ =>
      (Complex.re_le_norm _).trans (hbound j)).mp hreal
    have hval (j : ℕ) (hj : j < 2 * n) : p.eval (z j) = Q.eval (z j) := by
      have h1 := hall j (Finset.mem_range.mpr hj)
      have h2 : ((-1) ^ j * p.eval (z j)).im = 0 := by
        have h3 := Complex.sq_norm_sub_sq_re ((-1) ^ j * p.eval (z j))
        have h4 := pow_le_pow_left₀ (norm_nonneg _) (hbound j) 2
        rw [h1] at h3
        exact pow_eq_zero_iff two_ne_zero |>.mp (le_antisymm (by linarith) (sq_nonneg _))
      have h5 : (-1) ^ j * p.eval (z j) = (M : ℂ) := Complex.ext h1 h2
      rw [hQz, ← h5, ← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]
    have hinj : Set.InjOn z (Finset.range n) := by
      intro i hi j hj hij
      have hi' : i < n := by simpa using hi
      have hj' : j < n := by simpa using hj
      have harg {k : ℕ} (hk : k < n) : (k * Real.pi / n : ℝ) ∈ Set.Icc 0 Real.pi := by
        refine ⟨by positivity, ?_⟩
        rw [div_le_iff₀ hnR, mul_comm]
        exact mul_le_mul_of_nonneg_left (by exact_mod_cast hk.le) Real.pi_pos.le
      have h1 := congrArg Complex.re hij
      rw [hz, hz, Complex.re_ofReal_mul, Complex.re_ofReal_mul, cosh_re, cosh_re] at h1
      have h2 := mul_left_cancel₀ (Real.cosh_pos u).ne' (mul_left_cancel₀ hc.ne' h1)
      have h3 := Real.injOn_cos (harg hi') (harg hj') h2
      rw [div_left_inj₀ hnR.ne', mul_left_inj' Real.pi_ne_zero] at h3
      exact_mod_cast h3
    classical
    refine eq_of_degree_sub_lt_of_eval_finset_eq ((Finset.range n).image z) ?_ fun w hw => ?_
    · rw [Finset.card_image_of_injOn hinj, Finset.card_range]
      exact hdiff hp hpn
    · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hw
      exact hval j (by have := Finset.mem_range.mp hj; lia)
  · have hone : ((z j).re / (c * Real.cosh u)) ^ 2 + ((z j).im / (c * Real.sinh u)) ^ 2 = 1 := by
      have h1 := ellipse_sub_one hu u (j * Real.pi / n)
      rw [sub_self, zero_mul, sub_eq_zero] at h1
      rw [hz, hre, him, cosh_re, cosh_im, h1]
    rw [hKcompact.isClosed.frontier_eq]
    refine ⟨hzK j, fun hint => ?_⟩
    -- A point of the interior stays in the ellipse when it is moved outwards a little.
    have h1 : Tendsto (fun t : ℝ => (t : ℂ) * z j) (𝓝 1) (𝓝 (z j)) := by
      have h2 : Continuous fun t : ℝ => (t : ℂ) * z j := by fun_prop
      simpa using h2.tendsto 1
    have h2 : ∀ᶠ t : ℝ in 𝓝[>] 1, (t : ℂ) * z j ∈ K :=
      (h1.eventually (mem_interior_iff_mem_nhds.mp hint)).filter_mono nhdsWithin_le_nhds
    obtain ⟨t, ht, ht1⟩ := (h2.and self_mem_nhdsWithin).exists
    have ht1' : 1 < t := ht1
    have h3 : (((t : ℂ) * z j).re / (c * Real.cosh u)) ^ 2 +
        (((t : ℂ) * z j).im / (c * Real.sinh u)) ^ 2 ≤ 1 := ht
    rw [Complex.re_ofReal_mul, Complex.im_ofReal_mul, mul_div_assoc, mul_div_assoc, mul_pow,
      mul_pow, ← mul_add, hone] at h3
    nlinarith
  · rw [hsum hp hpn]
    field_simp

end MathlibExt.Analysis.Approximation.ChebyshevMinimax
