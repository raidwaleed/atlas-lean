/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-!
# Numerical dispersion of the leapfrog oscillator

Proves the exact discrete dispersion relation $\cos \theta = 1 - \frac{1}{2} \omega^2 h^2$
with $\theta = 2 \arcsin(\omega h / 2) \in (0, \pi)$, the exact trigonometric representation
$x_n = A \cos(n \theta + \varphi)$, phase advance $\omega_h = \theta / h > \omega$, the
small-step expansion
$\frac{2 \arcsin(u / 2)}{u} = 1 + \frac{u^2}{24} + \frac{3 u^4}{640} + O(u^6)$ as $u \to 0^+$,
and the uniform global accumulated phase-advance error bound
$|(\omega_h - \omega) T - \frac{1}{24} \omega^3 h^2 T| \le C \omega^5 h^4 T$ for all
$0 < \omega$, $0 < h$, $\omega h < 2$, and $N \in \mathbb{N}$ ($T = N h$).
-/

open Asymptotics Filter Topology Set

namespace WantedExt.Physics

open Real

private lemma arcsin_lower_fifth {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2) :
    t + t ^ 3 / 6 + 3 * t ^ 5 / 40 ≤ arcsin t := by
  let f : ℝ → ℝ := fun s => arcsin s - (s + s ^ 3 / 6 + 3 * s ^ 5 / 40)
  have hcont : ContinuousOn f (Icc 0 (1 / 2)) :=
    (continuous_arcsin.sub (by fun_prop)).continuousOn
  have hderiv : ∀ s ∈ interior (Icc (0 : ℝ) (1 / 2)), 0 ≤ deriv f s := by
    intro s hs
    rw [interior_Icc] at hs
    have hfd : HasDerivAt f
        (1 / √(1 - s ^ 2) - (1 + s ^ 2 / 2 + 3 * s ^ 4 / 8)) s := by
      have h1 : HasDerivAt arcsin (1 / √(1 - s ^ 2)) s :=
        hasDerivAt_arcsin (by linarith [hs.1]) (by linarith [hs.2])
      have h2 : HasDerivAt (fun x : ℝ => x + x ^ 3 / 6 + 3 * x ^ 5 / 40)
          (1 + s ^ 2 / 2 + 3 * s ^ 4 / 8) s := by
        have hp1 : HasDerivAt (fun x : ℝ => x) 1 s := hasDerivAt_id s
        have hp3 : HasDerivAt (fun x : ℝ => x ^ 3 / 6) (3 * s ^ 2 / 6) s :=
          (hasDerivAt_pow 3 s).div_const 6
        have hp5 : HasDerivAt (fun x : ℝ => 3 * x ^ 5 / 40) (3 * (5 * s ^ 4) / 40) s :=
          ((hasDerivAt_pow 5 s).const_mul 3).div_const 40
        convert (hp1.add hp3).add hp5 using 1
        ring
      exact h1.sub h2
    rw [hfd.deriv]
    have hsq_pos : 0 < 1 - s ^ 2 := by nlinarith [hs.1, hs.2]
    have hrt_pos : 0 < √(1 - s ^ 2) := sqrt_pos.mpr hsq_pos
    have hsq_le : (1 - s ^ 2) * (1 + s ^ 2 / 2 + 3 * s ^ 4 / 8) ^ 2 ≤ 1 := by
      have hdiff : 1 - (1 - s ^ 2) * (1 + s ^ 2 / 2 + 3 * s ^ 4 / 8) ^ 2 =
          s ^ 6 * (5 / 8 + 15 / 64 * s ^ 2 + 9 / 64 * s ^ 4) := by ring
      have hnonneg : 0 ≤ s ^ 6 * (5 / 8 + 15 / 64 * s ^ 2 + 9 / 64 * s ^ 4) := by positivity
      linarith
    have hmul_le : √(1 - s ^ 2) * (1 + s ^ 2 / 2 + 3 * s ^ 4 / 8) ≤ 1 := by
      nlinarith [sq_sqrt hsq_pos.le,
        mul_pos hrt_pos (by positivity : 0 < 1 + s ^ 2 / 2 + 3 * s ^ 4 / 8)]
    have hinv : 1 + s ^ 2 / 2 + 3 * s ^ 4 / 8 ≤ 1 / √(1 - s ^ 2) :=
      (le_div_iff₀' hrt_pos).mpr hmul_le
    linarith
  have hmono : MonotoneOn f (Icc 0 (1 / 2)) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 2)) hcont
      (fun s hs => by
        rw [interior_Icc] at hs
        have h1 : DifferentiableAt ℝ arcsin s :=
          (hasDerivAt_arcsin (by linarith [hs.1]) (by linarith [hs.2])).differentiableAt
        exact (h1.sub (by fun_prop)).differentiableWithinAt)
      hderiv
  have h0 : f 0 ≤ f t := hmono ⟨le_rfl, by norm_num⟩ ⟨ht0, ht1⟩ ht0
  simp only [f, arcsin_zero] at h0
  linarith

private lemma arcsin_upper_seventh {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2) :
    arcsin t ≤ t + t ^ 3 / 6 + 3 * t ^ 5 / 40 + (2 / 7) * t ^ 7 := by
  let g : ℝ → ℝ := fun s =>
    arcsin s - (s + s ^ 3 / 6 + 3 * s ^ 5 / 40 + (2 / 7) * s ^ 7)
  have hcont : ContinuousOn g (Icc 0 (1 / 2)) :=
    (continuous_arcsin.sub (by fun_prop)).continuousOn
  have hderiv : ∀ s ∈ interior (Icc (0 : ℝ) (1 / 2)), deriv g s ≤ 0 := by
    intro s hs
    rw [interior_Icc] at hs
    have hgd : HasDerivAt g
        (1 / √(1 - s ^ 2) - (1 + s ^ 2 / 2 + 3 * s ^ 4 / 8 + 2 * s ^ 6)) s := by
      have h1 : HasDerivAt arcsin (1 / √(1 - s ^ 2)) s :=
        hasDerivAt_arcsin (by linarith [hs.1]) (by linarith [hs.2])
      have h2 : HasDerivAt (fun x : ℝ => x + x ^ 3 / 6 + 3 * x ^ 5 / 40 + (2 / 7) * x ^ 7)
          (1 + s ^ 2 / 2 + 3 * s ^ 4 / 8 + 2 * s ^ 6) s := by
        have hp1 : HasDerivAt (fun x : ℝ => x) 1 s := hasDerivAt_id s
        have hp3 : HasDerivAt (fun x : ℝ => x ^ 3 / 6) (3 * s ^ 2 / 6) s :=
          (hasDerivAt_pow 3 s).div_const 6
        have hp5 : HasDerivAt (fun x : ℝ => 3 * x ^ 5 / 40) (3 * (5 * s ^ 4) / 40) s :=
          ((hasDerivAt_pow 5 s).const_mul 3).div_const 40
        have hp7 : HasDerivAt (fun x : ℝ => (2 / 7) * x ^ 7) ((2 / 7) * (7 * s ^ 6)) s :=
          (hasDerivAt_pow 7 s).const_mul (2 / 7)
        convert ((hp1.add hp3).add hp5).add hp7 using 1
        ring
      exact h1.sub h2
    rw [hgd.deriv]
    have hsq_ge : (3 / 4 : ℝ) ≤ 1 - s ^ 2 := by nlinarith [hs.1, hs.2]
    have hrt_pos : 0 < √(1 - s ^ 2) := sqrt_pos.mpr (by linarith)
    set P : ℝ := 1 + s ^ 2 / 2 + 3 * s ^ 4 / 8
    have hnum_le : 1 - (1 - s ^ 2) * P ^ 2 ≤ s ^ 6 := by
      have hid : 1 - (1 - s ^ 2) * P ^ 2 =
          s ^ 6 * (5 / 8 + 15 / 64 * s ^ 2 + 9 / 64 * s ^ 4) := by simp only [P]; ring
      rw [hid]
      have hs2_le : s ^ 2 ≤ 1 / 4 := by nlinarith [hs.1, hs.2]
      have hs4_le : s ^ 4 ≤ 1 / 16 := by nlinarith [sq_nonneg s]
      nlinarith [pow_nonneg hs.1.le 6]
    have hmul_ge : 1 ≤ √(1 - s ^ 2) * (P + 2 * s ^ 6) := by
      have hsq : 1 ≤ (1 - s ^ 2) * (P + 2 * s ^ 6) ^ 2 := by
        have hexp : (1 - s ^ 2) * (P + 2 * s ^ 6) ^ 2 - 1 =
            (4 * (1 - s ^ 2) * P * s ^ 6 + 4 * (1 - s ^ 2) * s ^ 12) -
              (1 - (1 - s ^ 2) * P ^ 2) := by ring
        have hP_ge : 1 ≤ P := by simp only [P]; linarith [sq_nonneg s, pow_nonneg hs.1.le 4]
        have h4 : s ^ 6 ≤ 4 * (1 - s ^ 2) * P * s ^ 6 := by
          have : 1 ≤ 4 * (1 - s ^ 2) * P := by nlinarith
          nlinarith [pow_nonneg hs.1.le 6]
        have h12 : 0 ≤ 4 * (1 - s ^ 2) * s ^ 12 := by positivity
        linarith
      nlinarith [sq_sqrt (by linarith : (0 : ℝ) ≤ 1 - s ^ 2),
        mul_pos hrt_pos (by positivity : 0 < P + 2 * s ^ 6)]
    have hinv : 1 / √(1 - s ^ 2) ≤ P + 2 * s ^ 6 :=
      (div_le_iff₀' hrt_pos).mpr hmul_ge
    linarith
  have hanti : AntitoneOn g (Icc 0 (1 / 2)) :=
    antitoneOn_of_deriv_nonpos (convex_Icc 0 (1 / 2)) hcont
      (fun s hs => by
        rw [interior_Icc] at hs
        have h1 : DifferentiableAt ℝ arcsin s :=
          (hasDerivAt_arcsin (by linarith [hs.1]) (by linarith [hs.2])).differentiableAt
        exact (h1.sub (by fun_prop)).differentiableWithinAt)
      hderiv
  have h0 : g t ≤ g 0 := hanti ⟨le_rfl, by norm_num⟩ ⟨ht0, ht1⟩ ht0
  simp only [g, arcsin_zero] at h0
  linarith

private lemma arcsin_lower_third {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    t + t ^ 3 / 6 ≤ arcsin t := by
  let f : ℝ → ℝ := fun s => arcsin s - (s + s ^ 3 / 6)
  have hcont : ContinuousOn f (Icc 0 t) :=
    (continuous_arcsin.sub (by fun_prop)).continuousOn
  have hderiv : ∀ s ∈ interior (Icc (0 : ℝ) t), 0 ≤ deriv f s := by
    intro s hs
    rw [interior_Icc] at hs
    have hfd : HasDerivAt f (1 / √(1 - s ^ 2) - (1 + s ^ 2 / 2)) s := by
      have h1 : HasDerivAt arcsin (1 / √(1 - s ^ 2)) s :=
        hasDerivAt_arcsin (by linarith [hs.1]) (by linarith [hs.2])
      have h2 : HasDerivAt (fun x : ℝ => x + x ^ 3 / 6) (1 + s ^ 2 / 2) s := by
        have hp1 : HasDerivAt (fun x : ℝ => x) 1 s := hasDerivAt_id s
        have hp3 : HasDerivAt (fun x : ℝ => x ^ 3 / 6) (3 * s ^ 2 / 6) s :=
          (hasDerivAt_pow 3 s).div_const 6
        convert hp1.add hp3 using 1
        ring
      exact h1.sub h2
    rw [hfd.deriv]
    have hsq_pos : 0 < 1 - s ^ 2 := by nlinarith [hs.1, hs.2]
    have hrt_pos : 0 < √(1 - s ^ 2) := sqrt_pos.mpr hsq_pos
    have hsq_le : (1 - s ^ 2) * (1 + s ^ 2 / 2) ^ 2 ≤ 1 := by
      have hid : 1 - (1 - s ^ 2) * (1 + s ^ 2 / 2) ^ 2 = s ^ 4 * (3 / 4 + s ^ 2 / 4) := by ring
      have hnn : 0 ≤ s ^ 4 * (3 / 4 + s ^ 2 / 4) := by positivity
      linarith
    have hmul_le : √(1 - s ^ 2) * (1 + s ^ 2 / 2) ≤ 1 := by
      nlinarith [sq_sqrt hsq_pos.le,
        mul_pos hrt_pos (by positivity : 0 < 1 + s ^ 2 / 2)]
    have hinv : 1 + s ^ 2 / 2 ≤ 1 / √(1 - s ^ 2) :=
      (le_div_iff₀' hrt_pos).mpr hmul_le
    linarith
  have hmono : MonotoneOn f (Icc 0 t) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 t) hcont
      (fun s hs => by
        rw [interior_Icc] at hs
        have h1 : DifferentiableAt ℝ arcsin s :=
          (hasDerivAt_arcsin (by linarith [hs.1]) (by linarith [hs.2])).differentiableAt
        exact (h1.sub (by fun_prop)).differentiableWithinAt)
      hderiv
  have h0 : f 0 ≤ f t := hmono ⟨le_rfl, ht0⟩ ⟨ht0, le_rfl⟩ ht0
  simp only [f, arcsin_zero] at h0
  linarith

private lemma arcsin_global_bound {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    |arcsin t - (t + t ^ 3 / 6)| ≤ 64 * t ^ 5 := by
  have hlo : 0 ≤ arcsin t - (t + t ^ 3 / 6) := sub_nonneg.mpr (arcsin_lower_third ht0.le ht1)
  rw [abs_of_nonneg hlo]
  by_cases hhalf : t ≤ 1 / 2
  · have hup := arcsin_upper_seventh ht0.le hhalf
    have ht2 : t ^ 2 ≤ 1 / 4 := by nlinarith
    have h5 : 0 ≤ t ^ 5 := by positivity
    nlinarith
  · push Not at hhalf
    have hpi : arcsin t ≤ 2 := by
      have h1 : arcsin t ≤ π / 2 := arcsin_le_pi_div_two t
      linarith [pi_lt_four]
    have ht5 : (1 / 32 : ℝ) ≤ t ^ 5 := by
      have : (1 / 2 : ℝ) ^ 5 ≤ t ^ 5 := pow_le_pow_left₀ (by norm_num) hhalf.le 5
      norm_num at this
      exact this
    have ht3 : 0 ≤ t + t ^ 3 / 6 := by positivity
    linarith

private lemma linear_comb_cos_sin_eq_amp_cos (c d : ℝ) :
    ∃ A φ : ℝ, ∀ α : ℝ, c * cos α - d * sin α = A * cos (α + φ) := by
  by_cases hcd : c = 0 ∧ d = 0
  · exact ⟨0, 0, fun α => by simp [hcd.1, hcd.2]⟩
  · set A : ℝ := √(c ^ 2 + d ^ 2)
    have hA2 : 0 < c ^ 2 + d ^ 2 := by
      rcases not_and_or.mp hcd with hc | hd
      · positivity
      · positivity
    have hA_pos : 0 < A := sqrt_pos.mpr hA2
    have hA_sq : A ^ 2 = c ^ 2 + d ^ 2 := sq_sqrt hA2.le
    have hc_le : |c / A| ≤ 1 := by
      rw [abs_div, abs_of_pos hA_pos, div_le_one hA_pos]
      have : |c| ^ 2 ≤ A ^ 2 := by rw [sq_abs, hA_sq]; linarith [sq_nonneg d]
      nlinarith [abs_nonneg c]
    have hc_mem : c / A ∈ Icc (-1 : ℝ) 1 := abs_le.mp hc_le
    let φ : ℝ := if 0 ≤ d then arccos (c / A) else -arccos (c / A)
    have hcosφ : cos φ = c / A := by
      dsimp only [φ]
      split_ifs
      · exact cos_arccos hc_mem.1 hc_mem.2
      · rw [cos_neg]; exact cos_arccos hc_mem.1 hc_mem.2
    have hsinφ : sin φ = d / A := by
      have hrt : √(1 - (c / A) ^ 2) = |d| / A := by
        have h1 : 1 - (c / A) ^ 2 = (|d| / A) ^ 2 := by
          field_simp [hA_pos.ne']
          rw [sq_abs, hA_sq]; ring
        rw [h1, sqrt_sq (div_nonneg (abs_nonneg d) hA_pos.le)]
      dsimp only [φ]
      split_ifs with hd
      · rw [sin_arccos, hrt, abs_of_nonneg hd]
      · push Not at hd
        rw [sin_neg, sin_arccos, hrt, abs_of_neg hd]
        ring
    refine ⟨A, φ, fun α => ?_⟩
    rw [cos_add, hcosφ, hsinφ]
    field_simp [hA_pos.ne']

/-- Let `ω > 0` and `h > 0` with `ω * h < 2`. The half-step (leapfrog) scheme for `x'' = -ω² x` is
`x (n + 1) = x n + h * v n` and `v (n + 1) = v n - h * ω ^ 2 * x (n + 1)` for `n ≥ 0`, where `v n`
is the velocity `v_{n + 1/2}`; the initial data `x 0` and `v 0 = v_{1/2}` are arbitrary reals. Put
`θ = 2 * arcsin (ω * h / 2)` and `ωₕ = θ / h`. Then:

* `θ ∈ (0, π)` and `cos θ = 1 - ω ^ 2 * h ^ 2 / 2`, and there are real `A` and `φ` with
  `x n = A * cos (n * θ + φ)` for all `n ≥ 0`;
* `ωₕ > ω`: the numerical solution runs ahead in phase;
* `2 * arcsin (u / 2) / u = 1 + u ^ 2 / 24 + 3 * u ^ 4 / 640 + O (u ^ 6)` as `u → 0⁺`, which is
  `ωₕ = ω * (1 + (ω h) ^ 2 / 24 + 3 * (ω h) ^ 4 / 640 + O ((ω h) ^ 6))` for `u = ω * h`;
* after `N` steps, `T = N * h`, the accumulated phase advance `N * θ` exceeds the exact one
  `ω * T` by `(ωₕ - ω) * T = ω ^ 3 * h ^ 2 * T / 24 + O (ω ^ 5 * h ^ 4 * T)`, which is strictly
  positive for `N > 0` and zero for `N = 0`; this excess is not the absolute phase of the
  trajectory, which includes the initial phase `φ`. There is an absolute constant `C`
  in `|(ωₕ - ω) * T - ω ^ 3 * h ^ 2 * T / 24| ≤ C * ω ^ 5 * h ^ 4 * T`, valid for all `ω, h, N`
  with `0 < ω`, `0 < h`, `ω * h < 2`.

Sources: R. P. Feynman, R. B. Leighton and M. Sands, *The Feynman Lectures on Physics*, Volume I,
New Millennium Edition, Sections 9-6 and 9-7; L. Verlet, *Computer "Experiments" on Classical
Fluids. I.*, Physical Review 159 (1967), 98–103; E. Hairer, C. Lubich and G. Wanner, *Geometric
numerical integration illustrated by the Störmer–Verlet method*, Acta Numerica 12 (2003),
399–450. -/
public theorem leapfrog_dispersion {ω h : ℝ} (hω : 0 < ω) (hh : 0 < h)
    (hωh : ω * h < 2) (x v : ℕ → ℝ)
    (hx : ∀ n, x (n + 1) = x n + h * v n)
    (hv : ∀ n, v (n + 1) = v n - h * ω ^ 2 * x (n + 1)) :
    let θ : ℝ := 2 * arcsin (ω * h / 2)
    (θ ∈ Ioo 0 π ∧ cos θ = 1 - ω ^ 2 * h ^ 2 / 2 ∧
      ∃ A φ : ℝ, ∀ n : ℕ, x n = A * cos (n * θ + φ)) ∧
    ω < θ / h ∧
    ((fun u : ℝ => 2 * arcsin (u / 2) / u - (1 + u ^ 2 / 24 + 3 * u ^ 4 / 640)) =O[𝓝[>] 0]
      fun u : ℝ => u ^ 6) ∧
    ∃ C : ℝ, ∀ (ω' h' : ℝ) (N : ℕ), 0 < ω' → 0 < h' → ω' * h' < 2 →
      |(2 * arcsin (ω' * h' / 2) / h' - ω') * (N * h') - ω' ^ 3 * h' ^ 2 * (N * h') / 24| ≤
        C * ω' ^ 5 * h' ^ 4 * (N * h') := by
  intro θ
  set s : ℝ := ω * h / 2
  have hs0 : 0 < s := by positivity
  have hs1 : s < 1 := by simp only [s]; linarith
  have hθ0 : 0 < θ := by
    have : 0 < arcsin s := arcsin_pos.mpr hs0
    simp only [θ]; linarith
  have hθπ : θ < π := by
    have : arcsin s < π / 2 := arcsin_lt_pi_div_two.mpr hs1
    simp only [θ]; linarith
  have hcosθ : cos θ = 1 - ω ^ 2 * h ^ 2 / 2 := by
    simp only [θ]
    rw [cos_two_mul', cos_sq', sin_arcsin (by linarith) hs1.le]
    simp only [s]; ring
  refine ⟨⟨⟨hθ0, hθπ⟩, hcosθ, ?_⟩, ?_, ?_, ?_⟩
  · -- Part 1b: exact oscillatory form `x n = A * cos (n * θ + φ)`
    have hrec : ∀ n : ℕ, x (n + 2) = 2 * cos θ * x (n + 1) - x n := by
      intro n
      have h1 := hx (n + 1)
      have h2 := hv n
      have h3 := hx n
      rw [hcosθ, h1, h2]
      linarith
    have hsinθ : 0 < sin θ := sin_pos_of_pos_of_lt_pi hθ0 hθπ
    set c : ℝ := x 0
    set d : ℝ := (x 0 * cos θ - x 1) / sin θ
    have hsol : ∀ n : ℕ, x n = c * cos (n * θ) - d * sin (n * θ) := by
      intro n
      induction n using Nat.strong_induction_on with
      | ind n ih =>
        match n with
        | 0 => simp [c]
        | 1 =>
          simp only [Nat.cast_one, one_mul, c, d]
          field_simp [hsinθ.ne']
          ring
        | m + 2 =>
          rw [hrec m, ih (m + 1) (by omega), ih m (by omega)]
          have hcos_rec : cos ((↑(m + 2) : ℝ) * θ) =
              2 * cos θ * cos ((↑(m + 1) : ℝ) * θ) - cos ((↑m : ℝ) * θ) := by
            have h1 : (↑(m + 2) : ℝ) * θ = (↑(m + 1) : ℝ) * θ + θ := by push_cast; ring
            have h2 : (↑m : ℝ) * θ = (↑(m + 1) : ℝ) * θ - θ := by push_cast; ring
            rw [h1, h2, cos_add, cos_sub]; ring
          have hsin_rec : sin ((↑(m + 2) : ℝ) * θ) =
              2 * cos θ * sin ((↑(m + 1) : ℝ) * θ) - sin ((↑m : ℝ) * θ) := by
            have h1 : (↑(m + 2) : ℝ) * θ = (↑(m + 1) : ℝ) * θ + θ := by push_cast; ring
            have h2 : (↑m : ℝ) * θ = (↑(m + 1) : ℝ) * θ - θ := by push_cast; ring
            rw [h1, h2, sin_add, sin_sub]; ring
          rw [hcos_rec, hsin_rec]; ring
    obtain ⟨A, φ, hAφ⟩ := linear_comb_cos_sin_eq_amp_cos c d
    exact ⟨A, φ, fun n => (hsol n).trans (hAφ (n * θ))⟩
  · -- Part 2: `ω < θ / h`
    rw [lt_div_iff₀ hh]
    have hsin_lt : sin (arcsin s) < arcsin s := sin_lt (arcsin_pos.mpr hs0)
    rw [sin_arcsin (by linarith) hs1.le] at hsin_lt
    simp only [θ, s] at hsin_lt ⊢
    linarith
  · -- Part 3: small-step Big-O expansion as `u → 0⁺`
    refine IsBigO.of_bound (2 / (7 * 64) : ℝ) ?_
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with u hu
    have hu0 : 0 < u := hu.1
    have ht0 : 0 < u / 2 := by linarith
    have ht1 : u / 2 ≤ 1 / 2 := by linarith [hu.2]
    have hlo := arcsin_lower_fifth ht0.le ht1
    have hup := arcsin_upper_seventh ht0.le ht1
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ u ^ 6)]
    have hdiv_lo : 0 ≤ 2 * arcsin (u / 2) / u - (1 + u ^ 2 / 24 + 3 * u ^ 4 / 640) := by
      have hmul : u * (1 + u ^ 2 / 24 + 3 * u ^ 4 / 640) ≤ 2 * arcsin (u / 2) := by
        have hid : u * (1 + u ^ 2 / 24 + 3 * u ^ 4 / 640) =
            2 * (u / 2 + (u / 2) ^ 3 / 6 + 3 * (u / 2) ^ 5 / 40) := by ring
        linarith
      have : 1 + u ^ 2 / 24 + 3 * u ^ 4 / 640 ≤ 2 * arcsin (u / 2) / u :=
        (le_div_iff₀' hu0).mpr hmul
      linarith
    rw [abs_of_nonneg hdiv_lo]
    have hmul_up : 2 * arcsin (u / 2) ≤
        u * (1 + u ^ 2 / 24 + 3 * u ^ 4 / 640 + 2 / (7 * 64) * u ^ 6) := by
      have hid : u * (1 + u ^ 2 / 24 + 3 * u ^ 4 / 640 + 2 / (7 * 64) * u ^ 6) =
          2 * (u / 2 + (u / 2) ^ 3 / 6 + 3 * (u / 2) ^ 5 / 40 + 2 / 7 * (u / 2) ^ 7) := by ring
      linarith
    have : 2 * arcsin (u / 2) / u ≤ 1 + u ^ 2 / 24 + 3 * u ^ 4 / 640 + 2 / (7 * 64) * u ^ 6 :=
      (div_le_iff₀' hu0).mpr hmul_up
    linarith
  · -- Part 4: uniform global accumulated phase-advance error bound with `C = 4`
    refine ⟨4, fun ω' h' N hω' hh' hωh' => ?_⟩
    set t : ℝ := ω' * h' / 2
    have ht0 : 0 < t := by positivity
    have ht1 : t < 1 := by simp only [t]; linarith
    have hgb := arcsin_global_bound ht0 ht1
    have hrewrite :
        (2 * arcsin (ω' * h' / 2) / h' - ω') * (N * h') - ω' ^ 3 * h' ^ 2 * (N * h') / 24 =
          2 * (N : ℝ) * (arcsin t - (t + t ^ 3 / 6)) := by
      simp only [t]
      field_simp [hh'.ne']
      ring
    rw [hrewrite, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * (N : ℝ))]
    have hrhs : 4 * ω' ^ 5 * h' ^ 4 * (N * h') = 2 * (N : ℝ) * (64 * t ^ 5) := by
      simp only [t]; ring
    rw [hrhs]
    exact mul_le_mul_of_nonneg_left hgb (by positivity)

end WantedExt.Physics
