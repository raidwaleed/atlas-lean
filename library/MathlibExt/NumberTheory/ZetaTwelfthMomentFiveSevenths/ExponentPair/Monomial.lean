/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Monomials in two positive variables

For `ρ, m > 0`, the monomials `mono ρ m c p q = c ρ^p m^q` with real exponents are closed under
products and, for `c > 0`, under real powers; they track the exponents in the exponential sum
estimates of this chapter.
-/

noncomputable section

namespace MetaMathlibExt.ZetaTwelfthMomentFiveSevenths.Internal

/- The monomial `c ρ^p m^q`. -/
@[expose] public def mono (ρ m c p q : ℝ) : ℝ := c * ρ ^ p * m ^ q

section

variable {ρ m : ℝ} (hρ : 0 < ρ) (hm : 0 < m)
include hρ hm

public lemma mono_pos {c p q : ℝ} (hc : 0 < c) : 0 < mono ρ m c p q := by
  unfold mono; positivity

public lemma mono_mul (c₁ p₁ q₁ c₂ p₂ q₂ : ℝ) :
    mono ρ m c₁ p₁ q₁ * mono ρ m c₂ p₂ q₂ = mono ρ m (c₁ * c₂) (p₁ + p₂) (q₁ + q₂) := by
  unfold mono
  rw [Real.rpow_add hρ, Real.rpow_add hm]; ring

public lemma mono_rpow {c : ℝ} (hc : 0 < c) (p q e : ℝ) :
    mono ρ m c p q ^ e = mono ρ m (c ^ e) (p * e) (q * e) := by
  unfold mono
  rw [Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow hc.le (by positivity),
    ← Real.rpow_mul hρ.le, ← Real.rpow_mul hm.le]

/- A power of a quantity squeezed by monomials. -/
public lemma rpow_le_mono_pos {x c p q e : ℝ} (hx : 0 ≤ x) (hc : 0 < c) (he : 0 ≤ e)
    (h : x ≤ mono ρ m c p q) : x ^ e ≤ mono ρ m (c ^ e) (p * e) (q * e) := by
  rw [← mono_rpow hρ hm hc]
  exact Real.rpow_le_rpow hx h he

public lemma rpow_le_mono_neg {x c p q e : ℝ} (hc : 0 < c) (he : e ≤ 0)
    (h : mono ρ m c p q ≤ x) : x ^ e ≤ mono ρ m (c ^ e) (p * e) (q * e) := by
  rw [← mono_rpow hρ hm hc]
  exact Real.rpow_le_rpow_of_nonpos (mono_pos hρ hm hc) h he

end

end MetaMathlibExt.ZetaTwelfthMomentFiveSevenths.Internal
