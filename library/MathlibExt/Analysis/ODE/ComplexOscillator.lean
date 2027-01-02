/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! # Complex-valued solutions of the harmonic equation on an open interval -/

open Set

namespace MathlibExt

private lemma oscillator_const {s : Set ℝ} (ho : IsOpen s) (hc : Convex ℝ s) {f : ℝ → ℂ}
    (hf : ∀ x ∈ s, HasDerivAt f 0 x) : ∃ c, ∀ x ∈ s, f x = c :=
  ho.exists_is_const_of_deriv_eq_zero hc.isPreconnected
    (fun x hx => (hf x hx).differentiableAt.differentiableWithinAt) (fun _ hx => (hf _ hx).deriv)

private lemma oscillator_exp_deriv (z : ℂ) (x : ℝ) :
    HasDerivAt (fun t : ℝ => Complex.exp (z * t)) (z * Complex.exp (z * x)) x := by
  simpa only [Complex.ofReal_one, mul_one, mul_comm] using
    ((hasDerivAt_id' x).ofReal_comp.const_mul z).cexp

-- For either root of the characteristic equation, the integrating factor gives a constant.
private lemma oscillator_first_integral {s : Set ℝ} (ho : IsOpen s) (hc : Convex ℝ s)
    {y : ℝ → ℂ} (hy : DifferentiableOn ℝ y s) (hy' : DifferentiableOn ℝ (deriv y) s)
    (z : ℂ) (h : ∀ x ∈ s, deriv (deriv y) x = z ^ 2 * y x) :
    ∃ c : ℂ, ∀ x ∈ s, deriv y x + z * y x = c * Complex.exp (z * x) := by
  obtain ⟨c, hconst⟩ := oscillator_const ho hc
    (f := fun x => (deriv y x + z * y x) * Complex.exp (-z * x)) (by
      intro x hx
      have h₁ := (hy.differentiableAt (ho.mem_nhds hx)).hasDerivAt
      have h₂ := (hy'.differentiableAt (ho.mem_nhds hx)).hasDerivAt.congr_deriv (h x hx)
      exact ((h₂.add (h₁.const_mul z)).mul (oscillator_exp_deriv (-z) x)).congr_deriv (by
        simp only [Pi.add_apply]
        ring))
  refine ⟨c, fun x hx => ?_⟩
  rw [← hconst x hx, mul_assoc, neg_mul, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero,
    mul_one]

-- The exponential coefficients (P,Q) give cosine and sine coefficients (P+Q,i(P-Q)).
private noncomputable def oscillatorCoeffs : (ℂ × ℂ) ≃ (ℂ × ℂ) where
  toFun a := (a.1 + a.2, (a.1 - a.2) * Complex.I)
  invFun a := ((a.1 + a.2 / Complex.I) / 2, (a.1 - a.2 / Complex.I) / 2)
  left_inv a := by
    apply Prod.ext <;> dsimp <;> field_simp [Complex.I_ne_zero] <;> ring
  right_inv a := by
    apply Prod.ext <;> dsimp <;> field_simp [Complex.I_ne_zero] <;> ring

/-- **Complex-valued solutions of the harmonic equation.** On a nonempty open interval `s` in
`ℝ`, consider functions `y : ℝ → ℂ` twice differentiable on `s` with `y'' = -k²y` there, for a
complex parameter `k`. If `k ≠ 0`, every solution has unique coefficients in each of the forms
`A cos(kx) + B sin(kx)` and `P exp(ikx) + Q exp(-ikx)`. Both forms always solve the equation,
and the two exponentials are linearly independent on `s`. If `k = 0`, the solutions are exactly
`A + Bx`, again with unique coefficients. All equalities of functions are restricted to `s`. -/
public theorem complex_oscillator_solution_iff (s : Set ℝ) (k : ℂ) (ho : IsOpen s)
    (hc : Convex ℝ s) (hne : s.Nonempty) :
    let sol := fun y : ℝ → ℂ => DifferentiableOn ℝ y s ∧ DifferentiableOn ℝ (deriv y) s ∧
      ∀ x ∈ s, deriv (deriv y) x = -(k ^ 2) * y x
    let t := fun (a : ℂ × ℂ) (x : ℝ) => a.1 * Complex.cos (k * x) + a.2 * Complex.sin (k * x)
    let e := fun (a : ℂ × ℂ) (x : ℝ) =>
      a.1 * Complex.exp (Complex.I * k * x) + a.2 * Complex.exp (-Complex.I * k * x)
    let l := fun (a : ℂ × ℂ) (x : ℝ) => a.1 + a.2 * x
    (k ≠ 0 → (∀ y, sol y → (∃! a, EqOn y (t a) s) ∧ (∃! a, EqOn y (e a) s)) ∧
      (∀ a, sol (t a) ∧ sol (e a)) ∧ (∀ a, EqOn (e a) 0 s → a = (0, 0))) ∧
    (k = 0 → (∀ y, sol y → ∃! a, EqOn y (l a) s) ∧ ∀ a, sol (l a)) := by
  intro sol t e l
  obtain ⟨x₀, hx₀⟩ := hne
  constructor
  · intro hk
    let w := Complex.I * k
    have hw : w ≠ 0 := mul_ne_zero Complex.I_ne_zero hk
    have hw₂ : w ^ 2 = -(k ^ 2) := by simp [w, mul_pow, Complex.I_sq]
    let u := fun (a : ℂ × ℂ) (x : ℝ) =>
      a.1 * Complex.exp (w * x) + a.2 * Complex.exp (-w * x)
    have heu : e = u := by
      funext a x
      dsimp only [e, u, w]
      rw [neg_mul Complex.I k]
    rw [heu]
    let D := fun a : ℂ × ℂ => (a.1 * w, a.2 * -w)
    have du (a : ℂ × ℂ) (x : ℝ) : HasDerivAt (u a) (u (D a) x) x := by
      exact (((oscillator_exp_deriv w x).const_mul a.1).add
        ((oscillator_exp_deriv (-w) x).const_mul a.2)).congr_deriv (by dsimp [u, D]; ring)
    have du' (a) : deriv (u a) = u (D a) := funext fun x => (du a x).deriv
    have hu (a) : sol (u a) := by
      dsimp only [sol]
      rw [du' a, du' (D a)]
      refine ⟨fun x _ => (du a x).differentiableAt.differentiableWithinAt,
        fun x _ => (du (D a) x).differentiableAt.differentiableWithinAt, fun x _ => ?_⟩
      rw [← hw₂]
      dsimp only [u, D]
      ring
    -- The value and derivative at any interior point determine both coefficients.
    have inj {a b} (h : EqOn (u a) (u b) s) : a = b := by
      have h₀ := h hx₀
      have h₁ := h.deriv ho hx₀
      rw [du' a, du' b] at h₁
      dsimp only [u, D] at h₀ h₁
      have h2w := mul_ne_zero (two_ne_zero : (2 : ℂ) ≠ 0) hw
      apply Prod.ext
      · apply mul_right_cancel₀ (Complex.exp_ne_zero (w * x₀))
        apply mul_left_cancel₀ h2w
        linear_combination w * h₀ + h₁
      · apply mul_right_cancel₀ (Complex.exp_ne_zero (-w * x₀))
        apply mul_left_cancel₀ h2w
        linear_combination w * h₀ - h₁
    have ht (a) : t (oscillatorCoeffs a) = u a := by
      funext x
      dsimp only [oscillatorCoeffs, Equiv.coe_fn_mk, t, u, w]
      rw [show Complex.I * k * x = k * x * Complex.I by ring,
        show -(Complex.I * k) * x = -(k * x) * Complex.I by ring,
        ← Complex.cos_add_sin_I, ← Complex.cos_sub_sin_I]
      ring
    refine ⟨?_, ?_, ?_⟩
    · rintro y ⟨hy, hy', hode⟩
      obtain ⟨P, hP⟩ := oscillator_first_integral ho hc hy hy' w (by rwa [hw₂])
      obtain ⟨Q, hQ⟩ := oscillator_first_integral ho hc hy hy' (-w) (by rwa [neg_sq, hw₂])
      have hex : ∃! a, EqOn y (u a) s := by
        let a := (P / (2 * w), -Q / (2 * w))
        have ha : EqOn y (u a) s := by
          intro x hx
          calc
            y x = ((deriv y x + w * y x) - (deriv y x + -w * y x)) / (2 * w) := by
              field_simp
              ring
            _ = u a x := by rw [hP x hx, hQ x hx]; dsimp [a, u]; ring
        exact ⟨a, ha, fun _ hb => inj (hb.symm.trans ha)⟩
      refine ⟨?_, hex⟩
      apply oscillatorCoeffs.existsUnique_congr_right.mp
      simpa only [ht] using hex
    · intro a
      refine ⟨?_, hu a⟩
      obtain ⟨b, rfl⟩ := oscillatorCoeffs.surjective a
      rw [ht]
      exact hu b
    · intro a ha
      exact inj (ha.trans (by intro x _; simp [u]))
  · intro hk
    have dl (a : ℂ × ℂ) (x : ℝ) : HasDerivAt (l a) a.2 x := by
      simpa only [l, Complex.ofReal_one, mul_one] using
        (((hasDerivAt_id' x).ofReal_comp.const_mul a.2).const_add a.1)
    have dl' (a) : deriv (l a) = fun _ => a.2 := funext fun x => (dl a x).deriv
    constructor
    · rintro y ⟨hy, hy', hode⟩
      obtain ⟨B, hB⟩ := ho.exists_is_const_of_deriv_eq_zero hc.isPreconnected hy'
        (fun x hx => by simp [hode x hx, hk])
      obtain ⟨A, hA⟩ := oscillator_const ho hc (f := fun x => y x - B * x) (by
        intro x hx
        have hyx := (hy.differentiableAt (ho.mem_nhds hx)).hasDerivAt
        exact (hyx.sub ((hasDerivAt_id' x).ofReal_comp.const_mul B)).congr_deriv (by
          simp [hB x hx]))
      refine ⟨(A, B), fun x hx => sub_eq_iff_eq_add.mp (hA x hx), ?_⟩
      intro a ha
      have hb := ha.deriv ho hx₀
      rw [dl', hB x₀ hx₀] at hb
      have hv := ha hx₀
      dsimp only [l] at hv
      exact Prod.ext (by rw [← hA x₀ hx₀, hv, hb, add_sub_cancel_right]) hb.symm
    · intro a
      dsimp only [sol]
      rw [dl' a]
      refine ⟨fun x _ => (dl a x).differentiableAt.differentiableWithinAt,
        differentiableOn_const _, fun x _ => ?_⟩
      simp [hk]

end MathlibExt
