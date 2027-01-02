/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`Theorems/Thm_FreyPackage_frey_isSemistableModel.lean`,
`Theorems/Thm_FreyCurve_isPeuRamifieeAt_odd_of_integralForm.lean`,
`Definitions/Def_FLTPrelim_FreyPackage.lean`,
`Definitions/Def_FLTPrelim_Modularity.lean`,
`Definitions/Def_WeierstrassCurve_PeuRamifiee.lean`
and
`P2M/Sol/S_FreyPackage_frey_isSemistableModel.lean`,
`P2M/Sol/S_FreyCurve_isPeuRamifieeAt_odd_of_integralForm.lean`
(https://github.com/anthropics/fermats-last-theorem):
Compared with the source files at commit
`6e837e75355538c7f80bab5b956861e86c4eacc2`.
Copyright 2026 Anthropic, PBC
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
The upstream NOTICE also credits:
Mathlib — https://github.com/leanprover-community/mathlib4
Copyright (c) the respective Mathlib authors, as recorded in the headers of the
Mathlib source files.
Released under the Apache License, Version 2.0.
The source is machine-generated proof code built around a proof-extraction
framework; the statements and proofs are reused here with that machinery
removed and the names restated in Mathlib style.

`Definitions/Def_FLTPrelim_FreyPackage.lean` carries its own header:
Copyright (c) 2024 Kevin Buzzard, Ruben Van de Velde, Pietro Monticone. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Ported from the Imperial College London FLT formalization
(https://github.com/ImperialCollegeLondon/FLT, blueprint §2.5–2.6).
-/

module

public import Mathlib.AlgebraicGeometry.EllipticCurve.Weierstrass
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.NumberTheory.Padics.PadicVal.Basic

import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.Algebra.GCDMonoid.Nat
import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import Mathlib.RingTheory.Int.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.ModCases
import Mathlib.Tactic.Ring

@[expose] public section

open WeierstrassCurve

/-- A Weierstrass curve over `ℤ` is semistable when, at every prime dividing
its discriminant, the prime does not divide `c₄`. -/
def WeierstrassCurve.IsSemistableModel (W : WeierstrassCurve ℤ) : Prop :=
  ∀ p : ℕ, p.Prime → (p : ℤ) ∣ W.Δ → ¬ (p : ℤ) ∣ W.c₄

/-- A Weierstrass curve over `ℚ` is *peu ramifiée* at `ℓ` with respect to
`p` when `p` divides `padicValRat ℓ` of its discriminant: the multiplicity of `ℓ` in the
numerator minus that in the denominator. This integer is `0` when the discriminant is `0` and
when `ℓ` is `0` or `1`; it agrees with the `ℓ`-adic valuation only for prime `ℓ` and nonzero
discriminant. -/
def WeierstrassCurve.IsPeuRamifieeAt (W : WeierstrassCurve ℚ) (p ℓ : ℕ) : Prop :=
  (p : ℤ) ∣ padicValRat ℓ W.Δ

/-- The numerical data of a Frey curve: nonzero integers `a`, `b`, `c` and a
prime `p ≥ 5` with `a ^ p + b ^ p = c ^ p`, `gcd a b = 1`, `a ≡ 3 [ZMOD 4]`
and `b ≡ 0 [ZMOD 2]`. -/
structure FreyPackage where
  a : ℤ
  b : ℤ
  c : ℤ
  ha0 : a ≠ 0
  hb0 : b ≠ 0
  hc0 : c ≠ 0
  p : ℕ
  pp : Nat.Prime p
  hp5 : 5 ≤ p
  hFLT : a ^ p + b ^ p = c ^ p
  hgcdab : gcd a b = 1
  ha4 : (a : ZMod 4) = 3
  hb2 : (b : ZMod 2) = 0

namespace FreyPackage

/-- The Frey curve over `ℤ` attached to the data, with equation
`y² + xy = x³ + ((bᵖ - 1 - aᵖ) / 4) x² - (aᵖ bᵖ / 16) x`. -/
def freyCurveInt (P : FreyPackage) : WeierstrassCurve ℤ where
  a₁ := 1
  a₂ := (P.b ^ P.p - 1 - P.a ^ P.p) / 4
  a₃ := 0
  a₄ := -(P.a ^ P.p) * (P.b ^ P.p) / 16
  a₆ := 0

/-- The Frey curve over `ℚ` attached to the data. -/
def freyCurve (P : FreyPackage) : WeierstrassCurve ℚ where
  a₁ := 1
  a₂ := (P.b ^ P.p - 1 - P.a ^ P.p) / 4
  a₃ := 0
  a₄ := -(P.a ^ P.p) * (P.b ^ P.p) / 16
  a₆ := 0

private theorem habc0 (P : FreyPackage) : P.a * P.b * P.c ≠ 0 :=
  mul_ne_zero (mul_ne_zero P.ha0 P.hb0) P.hc0

private theorem freyCurveInt_map (P : FreyPackage) :
    (freyCurveInt P).map (algebraMap ℤ ℚ) = freyCurve P := by
  have two_dvd_b : 2 ∣ P.b := (ZMod.intCast_zmod_eq_zero_iff_dvd P.b 2).1 P.hb2
  have h16 : 16 ∣ P.b ^ P.p :=
    (pow_dvd_pow_of_dvd two_dvd_b 4).trans (pow_dvd_pow P.b (by linarith [P.hp5]))
  ext
  · rfl
  · change (((P.b ^ P.p - 1 - P.a ^ P.p) / 4 : ℤ) : ℚ) = (P.b ^ P.p - 1 - P.a ^ P.p) / 4
    rw [Rat.intCast_div]
    · norm_cast
    · rw [sub_sub]
      apply Int.dvd_sub
      · exact dvd_trans (by norm_num : (4 : ℤ) ∣ 16) h16
      · apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).1
        push_cast
        rw [P.ha4, show (3 : ZMod 4) = -1 from rfl, neg_one_pow_eq_ite, ite_eq_right]
        · norm_num
        · rw [Nat.Prime.even_iff P.pp]
          linarith [P.hp5]
  · rfl
  · change ((-(P.a ^ P.p) * (P.b ^ P.p) / 16 : ℤ) : ℚ) = -(P.a ^ P.p) * (P.b ^ P.p) / 16
    rw [Rat.intCast_div]
    · norm_cast
    · exact dvd_mul_of_dvd_right h16 _
  · rfl

private theorem freyCurve_Δ (P : FreyPackage) :
    P.freyCurve.Δ = (P.a * P.b * P.c) ^ (2 * P.p) / 2 ^ 8 := by
  trans (P.a ^ P.p) ^ 2 * (P.b ^ P.p) ^ 2 * (P.c ^ P.p) ^ 2 / 2 ^ 8
  · field_simp
    norm_cast
    simp [← P.hFLT, WeierstrassCurve.Δ, freyCurve, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈]
    ring
  · simp [← mul_pow, ← pow_mul, mul_comm 2]

private def c₄Int (P : FreyPackage) : ℤ :=
  (P.a ^ P.p) ^ 2 + P.a ^ P.p * P.b ^ P.p + (P.b ^ P.p) ^ 2

private theorem freyCurve_c₄_eq_intCast (P : FreyPackage) : P.freyCurve.c₄ = (c₄Int P : ℚ) := by
  simp only [WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄, freyCurve, c₄Int]
  push_cast
  field_simp
  ring

private theorem c₄Int_eq_sub (P : FreyPackage) :
    c₄Int P = (P.c ^ P.p) ^ 2 - (P.a * P.b) ^ P.p := by
  rw [c₄Int, ← P.hFLT, mul_pow]
  ring

/-- For a Frey package `(a, b, c, p)`, the powers `(ab)ᵖ` and `cᵖ` are coprime. -/
private theorem coprime_pow_mul_pow (P : FreyPackage) :
    IsCoprime ((P.a * P.b) ^ P.p) (P.c ^ P.p) := by
  have hab : IsCoprime P.a P.b := Int.isCoprime_iff_gcd_eq_one.mpr (Int.ofNat_inj.mp P.hgcdab)
  have h : IsCoprime (P.a ^ P.p) (P.b ^ P.p) := hab.pow
  rw [mul_pow, ← P.hFLT]
  apply IsCoprime.mul_left
  · simpa only [mul_one] using h.mul_add_left_right 1
  · simpa only [mul_one] using h.symm.add_mul_left_right 1

private theorem not_dvd_c₄Int (P : FreyPackage) {q : ℤ} (hq : Prime q)
    (hqbad : q ∣ P.a * P.b * P.c) : ¬q ∣ c₄Int P := by
  rw [c₄Int_eq_sub]
  intro hdvd
  have h := dvd_iff_dvd_of_dvd_sub hdvd
  have hab : q ∣ (P.a * P.b) ^ P.p := by
    rcases hq.dvd_mul.mp hqbad with hab | hc
    · exact dvd_pow hab P.pp.ne_zero
    · exact h.mp (dvd_pow (dvd_pow hc P.pp.ne_zero) two_ne_zero)
  exact hq.not_isUnit (P.coprime_pow_mul_pow.pow_right.isUnit_of_dvd' hab (h.mpr hab))

private theorem freyCurveInt_c₄ (P : FreyPackage) : (freyCurveInt P).c₄ = c₄Int P := by
  have h : (algebraMap ℤ ℚ) (freyCurveInt P).c₄ = ((c₄Int P : ℤ) : ℚ) := by
    rw [← map_c₄, freyCurveInt_map, ← freyCurve_c₄_eq_intCast]
  rw [eq_intCast] at h
  exact_mod_cast h

private theorem freyCurveInt_Δ_mul (P : FreyPackage) :
    (freyCurveInt P).Δ * 2 ^ 8 = (P.a * P.b * P.c) ^ (2 * P.p) := by
  have hΔ : (algebraMap ℤ ℚ) (freyCurveInt P).Δ
      = (P.a * P.b * P.c : ℚ) ^ (2 * P.p) / 2 ^ 8 := by
    rw [← map_Δ, freyCurveInt_map, freyCurve_Δ]
  rw [eq_intCast] at hΔ
  have h : ((((freyCurveInt P).Δ * 2 ^ 8 : ℤ)) : ℚ)
      = (((P.a * P.b * P.c) ^ (2 * P.p) : ℤ) : ℚ) := by
    push_cast
    rw [hΔ]
    field_simp
    norm_num
  exact_mod_cast h

private theorem dvd_abc_of_dvd_freyCurveInt_Δ (P : FreyPackage) {q : ℕ} (hq : q.Prime)
    (hdvd : (q : ℤ) ∣ (freyCurveInt P).Δ) : (q : ℤ) ∣ P.a * P.b * P.c := by
  have hqZ : Prime (q : ℤ) := Nat.prime_iff_prime_int.mp hq
  exact hqZ.dvd_of_dvd_pow (n := 2 * P.p)
    (freyCurveInt_Δ_mul P ▸ hdvd.mul_right (2 ^ 8))

private theorem freyCurveInt_Δ_ne_zero (P : FreyPackage) :
    (freyCurveInt P).Δ ≠ 0 := by
  intro h
  have hmul := freyCurveInt_Δ_mul P
  rw [h, zero_mul] at hmul
  exact pow_ne_zero _ P.habc0 hmul.symm

private theorem padicValInt_freyCurveInt_Δ (P : FreyPackage) {q : ℕ}
    (hq : q.Prime) (hq2 : q ≠ 2) :
    padicValInt q (freyCurveInt P).Δ =
      2 * P.p * padicValInt q (P.a * P.b * P.c) := by
  have : Fact q.Prime := ⟨hq⟩
  have h := congrArg (padicValInt q) P.freyCurveInt_Δ_mul
  rw [padicValInt.mul P.freyCurveInt_Δ_ne_zero (by norm_num)] at h
  have h₂ : padicValInt q (2 ^ 8) = 0 := multiplicity_prime_prime_pow 8 hq2
  rw [h₂, add_zero] at h
  simpa only [padicValInt, Int.natAbs_pow, Nat.multiplicity_pow] using h

private theorem p_dvd_padicValInt_freyCurveInt_discr (P : FreyPackage) {q : ℕ}
    (hq : q.Prime) (hq2 : q ≠ 2) :
    P.p ∣ padicValInt q (freyCurveInt P).Δ :=
  ⟨2 * padicValInt q (P.a * P.b * P.c), by
    rw [padicValInt_freyCurveInt_Δ P hq hq2]; ring⟩

private theorem freyCurve_Δ_eq_cast (P : FreyPackage) :
    P.freyCurve.Δ = (P.freyCurveInt.Δ : ℚ) := by
  rw [← freyCurveInt_map, WeierstrassCurve.map_Δ]
  rfl

private theorem p_dvd_padicValRat_freyCurve_discr (P : FreyPackage) {q : ℕ}
    (hq : q.Prime) (hq2 : q ≠ 2) :
    (P.p : ℤ) ∣ padicValRat q P.freyCurve.Δ := by
  rw [freyCurve_Δ_eq_cast, padicValRat.of_int]
  exact Int.natCast_dvd_natCast.mpr
    (p_dvd_padicValInt_freyCurveInt_discr P hq hq2)

/-- The Frey curve over `ℤ` is a semistable model: at every prime dividing
its discriminant, the prime does not divide `c₄`. -/
public theorem frey_isSemistableModel (P : FreyPackage) :
    P.freyCurveInt.IsSemistableModel := by
  intro q hq hdvdΔ
  rw [freyCurveInt_c₄]
  exact not_dvd_c₄Int P (Nat.prime_iff_prime_int.mp hq)
    (dvd_abc_of_dvd_freyCurveInt_Δ P hq hdvdΔ)

end FreyPackage

namespace FreyCurve

/-- For every odd prime `q`, the rational Frey curve attached to a Frey
package is peu ramifiée at `q` with respect to its exponent `p`: `p`
divides the `q`-adic valuation of the discriminant, since over `ℤ` that
valuation is `2 * p` times the valuation of `a * b * c`. -/
public theorem isPeuRamifieeAt_odd_of_integralForm (P : FreyPackage)
    {q : ℕ} [Fact q.Prime] (hq2 : q ≠ 2) :
    P.freyCurve.IsPeuRamifieeAt P.p q :=
  FreyPackage.p_dvd_padicValRat_freyCurve_discr P Fact.out hq2

end FreyCurve
