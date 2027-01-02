/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`OpenConjectures/NumberTheory/OeisA179537` (Formal Conjectures), for the definitions and statement.
Copyright 2026 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Authors: The Formal Conjectures Authors
-/

module

public import MathlibExt.NumberTheory.OeisA179537
import Mathlib.NumberTheory.Padics.Hensel
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.RingTheory.PowerSeries.WellKnown
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum.LegendreSymbol
import MathlibExt.RingTheory.Polynomial.ShiftedLegendreSquare

/-!
# The split-prime congruence for OEIS A179537

`MathlibExt.NumberTheory.OeisA179537Wanted.splitPrimeCongruence_holds` proves
`MathlibExt.NumberTheory.OeisA179537Wanted.splitPrimeCongruence`, Zhi-Wei Sun's congruence
for a prime `p` with Legendre symbol `(p/7) = 1` and a representation `p = x² + 7y²`.

The congruence follows from two published results. Z.-W. Sun showed that the sum is congruent to
`∑_{k<p} C(2k,k)³` modulo `p²`, and Kibelbek, Long, Moss, Sheller and Yuan proved his conjecture
that this second sum is congruent to `4x² - 2p` modulo `p²`.

Pairing binomial terms reduces the alternating sum modulo `p²` to a Legendre polynomial
squared. For a p-adic square root `s` of `-7`, the corresponding generating function is
the reciprocal square root of `1 - 6sX² + X⁴`. The addition law on this quartic gives a
map of degree `p` with multiplier divisible by `p`. Comparing coefficients at degrees
`p` and `2p` identifies the square with `4x² - 2p` modulo `p²`.

## References

* Zhi-Wei Sun, [A179537](https://oeis.org/A179537), clause 1.
* Zhi-Wei Sun, [*On sums of Apéry polynomials and related congruences*](https://arxiv.org/abs/1101.1946),
  Theorem 1.1 (i), equation (1.3) with `x = 16`.
* J. Kibelbek, L. Long, K. Moss, B. Sheller and H. Yuan,
  [*Supercongruences and Complex Multiplication*](https://arxiv.org/abs/1210.4489), Theorem 2 with
  `λ = 64`.
-/


namespace MathlibExt.NumberTheory.OeisA179537Wanted

@[expose] public section

/-- Zhi-Wei Sun, July 17, 2010. Source clause 1: for every prime p with (p/7) = 1 and all integers
x, y with p = x² + 7y², ∑_{k<p} (−1)^k a(k) ≡ 4x² − 2p (mod p²). -/
def splitPrimeCongruence : Prop :=
  ∀ (p : ℕ) [Fact p.Prime],
    letI : Fact (Nat.Prime 7) := ⟨by decide⟩
    ∀ (_h_leg : legendreSym 7 p = 1)
      (x y : ℤ) (_h_sq : (p : ℤ) = x ^ 2 + 7 * y ^ 2),
    (∑ k ∈ Finset.range p, (-1 : ℤ) ^ k * a k) ≡
      4 * x ^ 2 - 2 * (p : ℤ) [ZMOD (p : ℤ) ^ 2]

end

noncomputable section

open PowerSeries Finset

variable {R : Type} [CommRing R] [IsDomain R] [CharZero R]

private def quart (t x : R) := 1 - 2 * t * x ^ 2 + x ^ 4

private structure Sol (t c : R) (Y f v : R⟦X⟧) : Prop where
  z : constantCoeff f = 0
  o : constantCoeff v = 1
  eq : v ^ 2 = quart (C t) f
  dx : Y * derivative f = C c * v

variable {t c d : R} {Y f g v w : R⟦X⟧}

omit [IsDomain R] in
private lemma nz {a : R⟦X⟧} (h : constantCoeff a = 1) : a ≠ 0 :=
  fun e => one_ne_zero (h.symm.trans (by rw [e, map_zero]))

private lemma Sol.dv (h : Sol t c Y f v) :
    Y * derivative v = C c * (2 * f ^ 3 - 2 * C t * f) := by
  have e := congrArg derivative h.eq
  simp only [quart, map_add, map_sub, derivative_pow, Derivation.leibniz,
    derivative_C, smul_eq_mul, show derivative (2 : R⟦X⟧) = 0 by
      rw [← map_ofNat (C (R := R)) 2, derivative_C]] at e
  apply mul_left_cancel₀ (mul_ne_zero (by
    intro he
    have hh := congrArg constantCoeff he
    rw [map_ofNat, map_zero] at hh
    norm_num at hh) (nz h.o) : 2 * v ≠ 0)
  norm_num at e
  linear_combination Y * e + (4 * f ^ 3 - 4 * C t * f) * h.dx

omit [IsDomain R] [CharZero R] in
private lemma Sol.neg (h : Sol t c Y f v) : Sol t (-c) Y (-f) v :=
  ⟨by simp [h.z], h.o, by rw [h.eq]; unfold quart; ring, by simp [h.dx]⟩

private def den (x y : R) := 1 - x ^ 2 * y ^ 2

private def vel (t x y a b : R) :=
  (a * b + y * (2 * x ^ 3 - 2 * t * x)) * den x y +
    (x * b + y * a) * (2 * x * a * y ^ 2)

set_option maxHeartbeats 2000000 in
-- Reduction of the quartic identity involves products of degree sixteen.
omit [IsDomain R] [CharZero R] in
private lemma vel_sq (t x y a b : R) (ha : a ^ 2 = quart t x) (hb : b ^ 2 = quart t y) :
    vel t x y a b ^ 2 =
    den x y ^ 4 - 2 * t * (x * b + y * a) ^ 2 * den x y ^ 2 + (x * b + y * a) ^ 4 := by
  unfold vel den
  unfold quart at *
  grind only

omit [IsDomain R] [CharZero R] in
private lemma quotient (u b : R⟦X⟧) (hb : constantCoeff b = 1) :
    ∃ q, q * b = u := by
  refine ⟨u * invOfUnit b 1, ?_⟩
  rw [mul_assoc, invOfUnit_mul _ _ hb, mul_one]

private lemma Sol.add (h : Sol t c Y f v) (k : Sol t d Y g w) :
    ∃ l r, Sol t (c + d) Y l r ∧ l * den f g = f * w + g * v := by
  have hb : constantCoeff (den f g) = 1 := by simp [den, h.z]
  obtain ⟨l, hl⟩ := quotient (f * w + g * v) _ hb
  obtain ⟨r, hr⟩ := quotient (vel (C t) f g v w) (den f g ^ 2) (by simp [hb])
  refine ⟨l, r, ⟨?_, ?_, ?_, ?_⟩, hl⟩
  · simpa [hb, h.z, k.z] using congrArg constantCoeff hl
  · simpa [vel, hb, h.z, k.z, h.o, k.o] using congrArg constantCoeff hr
  · apply mul_right_cancel₀ (pow_ne_zero 4 (nz hb))
    rw [show r ^ 2 * den f g ^ 4 = (r * den f g ^ 2) ^ 2 by ring, hr,
      vel_sq _ _ _ _ _ h.eq k.eq, ← hl]
    unfold quart
    ring
  · have e := congrArg derivative hl
    simp only [den, map_add, map_sub, Derivation.leibniz, derivative_pow,
      smul_eq_mul] at e
    norm_num at e
    have vs : vel (C t) f g v w = vel (C t) g f w v := by
      unfold vel den
      have a := h.eq
      have b := k.eq
      unfold quart at a b
      linear_combination 2 * f * g ^ 3 * a - 2 * g * f ^ 3 * b
    apply mul_right_cancel₀ (pow_ne_zero 2 (nz hb))
    rw [map_add, mul_assoc (C c + C d), hr, add_mul (C c)]
    conv_rhs => rhs; rw [vs]
    unfold vel den at *
    linear_combination Y * (1 - f ^ 2 * g ^ 2) * e +
      (2 * f * g ^ 2 * C c * v + 2 * g * f ^ 2 * C d * w) * hl +
      (1 - f ^ 2 * g ^ 2) * ((w + l * 2 * f * g ^ 2) * h.dx + g * h.dv +
        (v + l * 2 * g * f ^ 2) * k.dx + f * k.dv)

private lemma Sol.unique_sq (h : Sol t c Y f v) (k : Sol t c Y g w)
    (hy : constantCoeff Y = 1) : f ^ 2 = g ^ 2 := by
  obtain ⟨l, r, a, b⟩ := h.add k.neg
  have dl := (mul_right_injective₀ (nz hy)) (show Y * derivative l = Y * 0 by
    rw [a.dx, add_neg_cancel, map_zero, zero_mul, mul_zero])
  have hl : l = 0 := by
    ext n
    cases n with
    | zero => simpa using a.z
    | succ n =>
      have e := coeff_derivative l n
      rw [dl, map_zero] at e
      simpa using (mul_eq_zero.mp e.symm).resolve_right
        (show (n : R) + 1 ≠ 0 by exact_mod_cast Nat.succ_ne_zero n)
  have e : f * w = g * v := by rw [hl] at b; linear_combination -b
  apply mul_right_cancel₀ (nz (show constantCoeff (1 - f ^ 2 * g ^ 2) = 1 by simp [h.z]))
  have q := congrArg (· ^ 2) e
  rw [mul_pow, mul_pow, h.eq, k.eq] at q
  unfold quart at q
  linear_combination q

private def middle (t a b c d : R) :=
  2 * (a * b * (c ^ 2 + d ^ 2) + c * d * (a ^ 2 + b ^ 2) - 4 * t * a * b * c * d)

private lemma Sol.pair (h : Sol t c Y f v) (k : Sol t d Y g w)
    {u z : R⟦X⟧} (a : Sol t (c - d) Y u z) (hy : constantCoeff Y = 1) :
    ∃ l r, Sol t (c + d) Y l r ∧
      (f ^ 2 - g ^ 2) ^ 2 = u ^ 2 * l ^ 2 * den f g ^ 2 ∧
      middle (C t) (f ^ 2) 1 (g ^ 2) 1 = (u ^ 2 + l ^ 2) * den f g ^ 2 := by
  obtain ⟨l, r, hl, el⟩ := h.add k
  obtain ⟨m, s, hm, em⟩ := h.add k.neg
  rw [← sub_eq_add_neg] at hm
  rw [show den f (-g) = den f g by simp [den]] at em
  refine ⟨l, r, hl, ?_⟩
  rw [a.unique_sq hm hy]
  have e : f ^ 2 - g ^ 2 = m * l * den f g := by
    apply mul_right_cancel₀ (nz (show constantCoeff (den f g) = 1 by simp [den, h.z]))
    rw [show m * l * den f g * den f g = m * den f g * (l * den f g) by ring, el, em]
    have hv := h.eq
    have hw := k.eq
    unfold quart at hv hw
    unfold den
    linear_combination g ^ 2 * hv - f ^ 2 * hw
  refine ⟨by rw [e, mul_pow, mul_pow], ?_⟩
  rw [add_mul, ← mul_pow, ← mul_pow, em, el]
  have hv := h.eq
  have hw := k.eq
  unfold quart at hv hw
  unfold middle
  linear_combination -2 * g ^ 2 * hv - 2 * f ^ 2 * hw

section
omit [CharZero R] [IsDomain R]
private lemma primitive {a b : R}
    (h : ∀ (K : Type) [Field K] (φ : R →+* K), φ a = 0 → φ b = 0 → False) :
    IsCoprime a b := by
  rw [← Ideal.isCoprime_span_singleton_iff, Ideal.isCoprime_iff_sup_eq]
  by_contra hn
  obtain ⟨I, hi, hI⟩ := Ideal.exists_le_maximal _ hn
  apply @h (R ⧸ I) (Ideal.Quotient.field I) (Ideal.Quotient.mk I)
  · exact Ideal.Quotient.eq_zero_iff_mem.mpr
      ((sup_le_iff.mp hI).1 (Ideal.subset_span (Set.mem_singleton a)))
  · exact Ideal.Quotient.eq_zero_iff_mem.mpr
      ((sup_le_iff.mp hI).2 (Ideal.subset_span (Set.mem_singleton b)))

private lemma noBase {K : Type} [Field K] {a b c d t : K}
    (h : IsCoprime a b) (k : IsCoprime c d) (ht : 2 * (t ^ 2 - 1) ≠ 0)
    (h₁ : (a * d - b * c) ^ 2 = 0) (h₂ : (b * d - a * c) ^ 2 = 0)
    (h₃ : middle t a b c d = 0) : False := by
  have e := sq_eq_zero_iff.mp h₁
  have f := sq_eq_zero_iff.mp h₂
  obtain ⟨u,v,h⟩ := h
  obtain ⟨w,z,k⟩ := k
  unfold middle at h₃
  have ha : a ≠ 0 := by intro; grind
  have hb : b ≠ 0 := by intro; grind
  have hc : c ≠ 0 := by intro; grind
  have hd : d ≠ 0 := by intro; grind
  have hs : a ^ 2 = b ^ 2 := by
    apply mul_right_cancel₀ hd
    linear_combination a * e - b * f
  have hu : c ^ 2 = d ^ 2 := by
    apply mul_right_cancel₀ hb
    linear_combination -c * e - d * f
  have hg : 8 * (a - t * b) * b * d ^ 2 = 0 := by
    linear_combination h₃ - 2 * a * b * hu - 2 * c * d * hs +
      (4 * b * d + 8 * t * b * c) * e + 8 * t * b ^ 2 * hu
  have h2 := left_ne_zero_of_mul ht
  have h4 : (8 : K) ≠ 0 := by rw [show (8 : K) = 2 ^ 3 by ring]; exact pow_ne_zero 3 h2
  have hq : a - t * b = 0 := by simpa [hb, hd, h4] using hg
  apply ht
  apply mul_right_cancel₀ (pow_ne_zero 2 hb)
  linear_combination 2 * hs - 2 * (a + t * b) * hq

private lemma primStep {a b c d i j x y t : R}
    (h : IsCoprime a b) (k : IsCoprime c d) (ht : IsUnit (2 * (t ^ 2 - 1)))
    (e : (a * d - b * c) ^ 2 = i * x) (f : (b * d - a * c) ^ 2 = j * y)
    (g : middle t a b c d = j * x + i * y) : IsCoprime x y := by
  apply primitive
  intro K _ φ hx hy
  apply noBase (h.map φ) (k.map φ) (t := φ t)
  · simpa [map_ofNat] using (ht.map φ).ne_zero
  · simpa [hx] using congrArg φ e
  · simpa [hy] using congrArg φ f
  · simpa [middle, map_ofNat, hx, hy] using congrArg φ g
end

open scoped Polynomial
private structure Top (a : R[X]) (m : ℕ) (u : R) : Prop where
  bound : a.natDegree ≤ m
  val : a.coeff m = u

section
variable {a b : R[X]} {m n : ℕ} {i j : R}

section
omit [CharZero R] [IsDomain R]

private lemma Top.mul (h : Top a m i) (k : Top b n j) : Top (a * b) (m + n) (i * j) :=
  ⟨Polynomial.natDegree_mul_le.trans (Nat.add_le_add h.bound k.bound),
    by rw [Polynomial.coeff_mul_add_eq_of_natDegree_le h.bound k.bound, h.val, k.val]⟩

private lemma Top.sub (h : Top a m i) (k : Top b m j) : Top (a - b) m (i - j) :=
  ⟨(Polynomial.natDegree_sub_le _ _).trans (max_le h.bound k.bound),
    by rw [Polynomial.coeff_sub, h.val, k.val]⟩

private lemma Top.square (h : Top a m i) : Top (a ^ 2) (m + m) (i * i) := by
  rw [sq]; exact h.mul h

private lemma Top.add (h : Top a m i) (k : Top b m j) : Top (a + b) m (i + j) :=
  ⟨(Polynomial.natDegree_add_le _ _).trans (max_le h.bound k.bound),
    by rw [Polynomial.coeff_add, h.val, k.val]⟩
end

omit [CharZero R] in
private lemma Top.cancel (h : Top a m 1) (k : Top (a * b) (m + n) j) : Top b n j := by
  have hd : a.natDegree = m :=
    h.bound.antisymm (Polynomial.le_natDegree_of_ne_zero (by rw [h.val]; exact one_ne_zero))
  have l : b.natDegree ≤ n := by
    by_cases hb : b = 0
    · simp [hb]
    have ha : a ≠ 0 := fun e => by simpa [e] using h.val
    have hx := k.bound
    rw [Polynomial.natDegree_mul ha hb, hd] at hx
    omega
  exact ⟨l, by simpa [Polynomial.coeff_mul_add_eq_of_natDegree_le h.bound l, h.val] using k.val⟩


private def bit (m : ℕ) : R := if m % 2 = 0 then 0 else 1

private structure Rep (f : R⟦X⟧) (m : ℕ) (a b : R[X]) : Prop where
  eq : (a : R⟦X⟧) = f ^ 2 * b
  one : constantCoeff (b : R⟦X⟧) = 1
  cop : IsCoprime a b
  num : Top a (2 * m) (bit m)
  denom : Top b (2 * m) (1 - bit m)

private def Good (t : R) (Y : R⟦X⟧) (c : R) (m : ℕ) :=
  ∃ f v a b, Sol t c Y f v ∧ Rep f m a b

omit [IsDomain R] [CharZero R] in
private lemma splitPair {u l : R⟦X⟧} {A B E F G : R[X]}
    (h : IsCoprime A B) (hA : (A : R⟦X⟧) = u ^ 2 * B)
    (hE : (E : R⟦X⟧) = u ^ 2 * l ^ 2 * F) (hG : (G : R⟦X⟧) = (u ^ 2 + l ^ 2) * F) :
    ∃ x y : R[X], E = A * x ∧ F = B * y ∧ G = B * x + A * y ∧
      (x : R⟦X⟧) = l ^ 2 * y := by
  obtain ⟨r,s,hrs⟩ := h
  let y := (s + s) * F + r * G - B * (s ^ 2 * F + r * s * G + r ^ 2 * E)
  let x := (r + r) * E + s * G - A * (s ^ 2 * F + r * s * G + r ^ 2 * E)
  have hr := congrArg Polynomial.toPowerSeries hrs
  simp only [Polynomial.coe_mul, Polynomial.coe_add, Polynomial.coe_one, hA] at hr
  have hy : (F : R⟦X⟧) = B * (y : R⟦X⟧) := by
    simp only [y, Polynomial.coe_mul, Polynomial.coe_add, Polynomial.coe_sub, Polynomial.coe_pow,
      hE, hG]
    grind only
  have hx : (x : R⟦X⟧) = l ^ 2 * y := by
    simp only [x, y, Polynomial.coe_mul, Polynomial.coe_add, Polynomial.coe_sub, Polynomial.coe_pow,
      hA, hE, hG]
    grind only
  refine ⟨x, y, ?_, Polynomial.coe_injective R (by rwa [Polynomial.coe_mul]), ?_, hx⟩
  · apply Polynomial.coe_injective R
    rw [Polynomial.coe_mul, hx, hA, hE, hy]
    ring
  · apply Polynomial.coe_injective R
    rw [Polynomial.coe_add, Polynomial.coe_mul, Polynomial.coe_mul, hx, hA, hG, hy]
    ring


omit [IsDomain R] [CharZero R] in
private lemma Top.scale (h : Top a m i) (s : R) :
    Top (Polynomial.C s * a) m (s * i) := by
  simpa using (show Top (Polynomial.C s) 0 s by constructor <;> simp).mul h

omit [CharZero R] in
private lemma repStep {A B D E x y : R[X]} {u : R⟦X⟧} {k r : ℕ}
    (h : Rep f m a b) (l : Rep g n D E) (q : Rep u k A B)
    (e : (a * E - b * D) ^ 2 = A * x)
    (d : (b * E - a * D) ^ 2 = B * y)
    (z : middle (Polynomial.C t) a b D E = B * x + A * y)
    (hr : m + m + (n + n) = k + r) (hk : k % 2 = (m + n) % 2) :
    Top x (2 * r) (bit r) ∧ Top y (2 * r) (1 - bit r) := by
  have h₁ := ((h.num.mul l.denom).sub (h.denom.mul l.num)).square
  have h₂ := ((h.denom.mul l.denom).sub (h.num.mul l.num)).square
  have h₃ := (((h.num.mul h.denom).mul (l.num.square.add l.denom.square)).add
    ((h.num.square.add h.denom.square).mul (l.num.mul l.denom))).sub
    (((h.num.mul h.denom).mul (l.num.mul l.denom)).scale (4 * t))
  have h₄ := h₃.scale 2
  have hz : middle (Polynomial.C t) a b D E =
      Polynomial.C 2 * (a * b * (D ^ 2 + E ^ 2) + (a ^ 2 + b ^ 2) * (D * E) -
        Polynomial.C (4 * t) * (a * b * (D * E))) := by
    simp only [middle, map_mul, map_ofNat]; ring
  rw [← hz, z,
    show 2 * m + 2 * m + (2 * n + 2 * n) = 2 * k + 2 * r by omega] at h₄
  rw [e, show 2 * m + 2 * n + (2 * m + 2 * n) = 2 * k + 2 * r by omega] at h₁
  rw [d, show 2 * m + 2 * n + (2 * m + 2 * n) = 2 * k + 2 * r by omega] at h₂
  have he : Top (A * x) (2 * k + 2 * r) (bit r) ∧
      Top (B * y) (2 * k + 2 * r) (1 - bit r) ∧
      Top (B * x + A * y) (2 * k + 2 * r) 0 := by
    unfold bit at h₁ h₂ h₄ ⊢
    split_ifs at h₁ h₂ h₄ ⊢ <;> first | omega | exact ⟨by simpa using h₁, by simpa using h₂,
      by simpa using h₄⟩
  by_cases ho : k % 2 = 0
  · have hb : Top B (2 * k) 1 := by simpa [bit, ho] using q.denom
    have hy := hb.cancel he.2.1
    have hu := he.2.2.sub (q.num.mul hy)
    rw [add_sub_cancel_right] at hu
    exact ⟨hb.cancel (by simpa [bit, ho, show r % 2 = 0 by omega] using hu), hy⟩
  · have ha : Top A (2 * k) 1 := by simpa [bit, ho] using q.num
    have hx := ha.cancel he.1
    have hu := he.2.2.sub (q.denom.mul hx)
    rw [add_sub_cancel_left] at hu
    exact ⟨hx, ha.cancel (by simpa [bit, ho, show r % 2 ≠ 0 by omega] using hu)⟩

private lemma Good.step {k r : ℕ} (hy : constantCoeff Y = 1)
    (ht : IsUnit (2 * (t ^ 2 - 1)))
    (h : Good t Y c m) (l : Good t Y d n) (q : Good t Y (c - d) k)
    (hr : m + m + (n + n) = k + r) (hk : k % 2 = (m + n) % 2) :
    Good t Y (c + d) r := by
  obtain ⟨f,v,a,b,hf,ha⟩ := h
  obtain ⟨g,w,D,E,hg,hD⟩ := l
  obtain ⟨u,z,A,B,hu,hA⟩ := q
  obtain ⟨l,s,hl,he,hm⟩ := hf.pair hg hu hy
  obtain ⟨x,y,ex,ey,ez,hxy⟩ := splitPair (l := l) hA.cop hA.eq
    (E := (a * E - b * D) ^ 2) (F := (b * E - a * D) ^ 2)
    (G := middle (Polynomial.C t) a b D E) (by
      simp only [Polynomial.coe_pow, Polynomial.coe_sub, Polynomial.coe_mul, ha.eq, hD.eq]
      unfold den at he
      linear_combination (b : R⟦X⟧) ^ 2 * (E : R⟦X⟧) ^ 2 * he) (by
      unfold middle at *
      simp only [Polynomial.coe_add, Polynomial.coe_pow, Polynomial.coe_sub, Polynomial.coe_mul,
        Polynomial.coe_C, ha.eq, hD.eq, show ((2 : R[X]) : R⟦X⟧) = 2 from
          map_ofNat Polynomial.coeToPowerSeries.ringHom 2,
        show ((4 : R[X]) : R⟦X⟧) = 4 from map_ofNat Polynomial.coeToPowerSeries.ringHom 4]
      unfold den at hm
      linear_combination (b : R⟦X⟧) ^ 2 * (E : R⟦X⟧) ^ 2 * hm)
  obtain ⟨hx,hy'⟩ := repStep ha hD hA ex ey ez hr hk
  refine ⟨l,s,x,y,hl,hxy,?_,primStep ha.cop hD.cop ?_ ex ey ez,hx,hy'⟩
  · have e := congrArg (fun p : R[X] => constantCoeff (p : R⟦X⟧)) ey
    simpa [ha.eq, hf.z, ha.one, hD.one, hA.one] using e.symm
  · simpa [map_ofNat] using ht.map Polynomial.C

section
omit [IsDomain R] [CharZero R]

private def num7 (s x : R) := s * x - 21 * x ^ 3 - 5 * s * x ^ 5 + x ^ 7
private def den7 (s x : R) := 1 - 5 * s * x ^ 2 - 21 * x ^ 4 + s * x ^ 6
private def slope7 (s x : R) :=
  1 + 14 * s * x ^ 2 + 143 * x ^ 4 + 132 * s * x ^ 6 + 143 * x ^ 8 + 14 * s * x ^ 10 +
    x ^ 12
private def num8 (s x : R) :=
  (1 + s) * x + (-5 + 11 * s) * x ^ 3 + (-5 + 11 * s) * x ^ 5 + (1 + s) * x ^ 7
private def den8 (s x : R) := 1 - (5 + 2 * s) * x ^ 2 + (5 + 2 * s) * x ^ 4 - x ^ 6

set_option maxHeartbeats 2000000 in
-- Expand the degree-28 polynomial identity for multiplication by a square root of -7.
private lemma norm7 (s x : R) (hs : s ^ 2 = -7) :
    quart (3 * s) x * slope7 s x ^ 2 =
    den7 s x ^ 4 - 2 * (3 * s) * num7 s x ^ 2 * den7 s x ^ 2 + num7 s x ^ 4 := by
  unfold quart slope7 num7 den7
  grind only

private lemma diff7 {s : R} (hs : s ^ 2 = -7) :
    derivative (num7 (C s) X) * den7 (C s) X - num7 (C s) X * derivative (den7 (C s) X) =
      C s * slope7 (C s) X := by
  have e : C s ^ 2 = (-7 : R⟦X⟧) := by rw [← map_pow, hs, map_neg, map_ofNat]
  unfold num7 den7 slope7
  simp only [map_add, map_sub, Derivation.leibniz, derivative_pow, derivative_X, derivative_C,
    smul_eq_mul, show derivative (5 : R⟦X⟧) = 0 by
      rw [← map_ofNat (C (R := R)) 5, derivative_C],
    show derivative (21 : R⟦X⟧) = 0 by rw [← map_ofNat (C (R := R)) 21, derivative_C],
    show derivative (1 : R⟦X⟧) = 0 by simp]
  norm_num
  grind only

private lemma factor8 (s x : R) (hs : s ^ 2 = -7) :
    quart (3 * s) x * den8 s x * (num7 s x * den7 s x + x * slope7 s x) =
    num8 s x * (den7 s x ^ 2 - num7 s x ^ 2 * x ^ 2) := by
  unfold num7 den7 slope7 quart num8 den8
  grind only

private lemma top7 (s : R) : Top (num7 (Polynomial.C s) Polynomial.X) 7 1 := by
  unfold num7
  constructor
  · compute_degree!
  · simp [Polynomial.coeff_X_pow, Polynomial.coeff_mul_X_pow']

end
section
omit [IsDomain R] [CharZero R]

private lemma bez {a b : R} (h : IsUnit (2 : R)) (u v : R) (n : ℕ)
    (e : u * a + v * b = 2 ^ n) : IsCoprime a b := by
  obtain ⟨w,hw⟩ := isUnit_iff_exists_inv.mp (h.pow n)
  exact ⟨u * w, v * w, by rw [← e] at hw; linear_combination hw⟩

private lemma cop7 {s : R} (hs : s ^ 2 = -7) (h2 : IsUnit (2 : R)) (x : R) :
    IsCoprime (num7 s x) (den7 s x) := by
  unfold num7
  rw [show s * x - 21 * x ^ 3 - 5 * s * x ^ 5 + x ^ 7 =
    x * (s - 21 * x ^ 2 - 5 * s * x ^ 4 + x ^ 6) by ring]
  apply IsCoprime.mul_left
  · exact ⟨5 * s * x + 21 * x ^ 3 - s * x ^ 5, 1, by unfold den7; ring⟩
  apply bez h2 (-193 * s - 742 * x ^ 2 + 35 * s * x ^ 4)
    (697 + 174 * s * x ^ 2 - 35 * x ^ 4) 11
  unfold den7
  grind only

private lemma cop8 {s : R} (hs : s ^ 2 = -7) (h2 : IsUnit (2 : R)) (x : R) :
    IsCoprime (num8 s x) (quart (3 * s) x * den8 s x ^ 2) := by
  rw [show num8 s x = x * (1 + s + (-5 + 11 * s) * x ^ 2 +
    (-5 + 11 * s) * x ^ 4 + (1 + s) * x ^ 6) by unfold num8; ring]
  apply IsCoprime.mul_left
  · apply IsCoprime.mul_right
    · exact ⟨6 * s * x - x ^ 3, 1, by unfold quart; ring⟩
    · apply IsCoprime.pow_right
      exact ⟨(5 + 2 * s) * x - (5 + 2 * s) * x ^ 3 + x ^ 5, 1, by unfold den8; ring⟩
  apply IsCoprime.mul_right
  · apply bez h2 (717 - 271 * s + (45 + 17 * s) * x ^ 2)
      (1482 - 446 * s + (1524 - 412 * s) * x ^ 2 + (74 - 62 * s) * x ^ 4) 12
    unfold quart
    grind only
  · apply IsCoprime.pow_right
    apply bez h2 (159 - 96 * s + (-151 + 99 * s) * x ^ 2 + (-12 - 15 * s) * x ^ 4)
      (1217 - 63 * s + (1214 - 58 * s) * x ^ 2 + (93 - 27 * s) * x ^ 4) 11
    unfold den8
    grind only
end

private lemma start {s : R} (hs : s ^ 2 = -7) (h2 : IsUnit (2 : R))
    (hy : constantCoeff Y = 1) (hq : Y ^ 2 = quart (C (3 * s)) X) :
    Good (3 * s) Y s 7 ∧ Good (3 * s) Y (1 + s) 8 := by
  let N := num7 (C s) X
  let D := den7 (C s) X
  let S := slope7 (C s) X
  have hd : constantCoeff D = 1 := by simp [D, den7]
  obtain ⟨g,hg⟩ := quotient N D hd
  obtain ⟨w,hw⟩ := quotient (Y * S) (D ^ 2) (by simp [hd])
  have ek : C s ^ 2 = (-7 : R⟦X⟧) := by rw [← map_pow, hs, map_neg, map_ofNat]
  have hg0 : constantCoeff g = 0 := by
    simpa [hd, N, num7] using congrArg constantCoeff hg
  have h : Sol (3 * s) s Y g w := by
    refine ⟨hg0, by simpa [hd, hy, S, slope7] using congrArg constantCoeff hw, ?_, ?_⟩
    · apply mul_right_cancel₀ (pow_ne_zero 4 (nz hd))
      rw [show w ^ 2 * D ^ 4 = (w * D ^ 2) ^ 2 by ring, hw, mul_pow, hq, map_mul, map_ofNat,
        norm7 _ _ ek, ← show g * D = num7 (C s) X from hg]
      change D ^ 4 - _ * _ * D ^ 2 + _ = _
      unfold quart
      ring
    · apply mul_right_cancel₀ (pow_ne_zero 2 (nz hd))
      have u : derivative N * D - N * derivative D = C s * S := diff7 hs
      rw [← hg] at u
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul] at u
      rw [mul_assoc (C s), hw]
      linear_combination Y * u
  have cn (n : ℕ) [n.AtLeastTwo] :
      ((ofNat(n) : R[X]) : R⟦X⟧) = ofNat(n) :=
    map_ofNat Polynomial.coeToPowerSeries.ringHom n
  have castN : ((num7 (Polynomial.C s) Polynomial.X : R[X]) : R⟦X⟧) = N := by
    simp [N, num7, cn]
  have castD : ((den7 (Polynomial.C s) Polynomial.X : R[X]) : R⟦X⟧) = D := by
    simp [D, den7, cn]
  constructor
  · refine ⟨g,w,num7 (Polynomial.C s) Polynomial.X ^ 2, den7 (Polynomial.C s) Polynomial.X ^ 2,
      h,?_,?_,((cop7 (s := Polynomial.C s) (by rw [← map_pow, hs, map_neg,
      map_ofNat]) (by simpa only [map_ofNat] using h2.map Polynomial.C) Polynomial.X).pow_left
        ).pow_right,
      ?_,?_⟩
    · rw [Polynomial.coe_pow, Polynomial.coe_pow, castN, castD, ← hg, mul_pow]
    · rw [Polynomial.coe_pow, castD, map_pow, hd, one_pow]
    · simpa [bit] using (top7 s).square
    · have hd' : Top (den7 (Polynomial.C s) Polynomial.X) 7 0 := by
        unfold den7
        constructor
        · compute_degree!
        · apply Polynomial.coeff_eq_zero_of_natDegree_lt
          compute_degree!
      simpa [bit] using hd'.square
  have idSol : Sol (3 * s) 1 Y X Y := ⟨by simp,hy,hq,by simp⟩
  obtain ⟨l,r,hl,he⟩ := idSol.add h
  let U := num8 (C s) X
  let V := den8 (C s) X
  have hv : constantCoeff V = 1 := by simp [V, den8]
  have el : l * (Y * V) = U := by
    have e : Y ^ 2 * V * (N * D + X * S) = U * (D ^ 2 - N ^ 2 * X ^ 2) := by
      rw [hq, map_mul, map_ofNat]
      exact factor8 _ _ ek
    rw [← hg] at e
    apply mul_right_cancel₀ (mul_ne_zero (nz (show constantCoeff (den X g) = 1 by simp [den]))
      (pow_ne_zero 2 (nz hd)))
    rw [show l * (Y * V) * (den X g * D ^ 2) = l * den X g * (Y * V * D ^ 2) by ring, he]
    unfold den
    linear_combination e + X * Y * V * hw
  let T := Polynomial.C s
  let Z := (Polynomial.X : R[X])
  let Q := quart (3 * T) Z * den8 T Z ^ 2
  have eqQ : (Q : R⟦X⟧) = (Y * V) ^ 2 := by
    rw [mul_pow, hq]
    simp [Q, Z, T, V, quart, den8, cn, map_ofNat]
  have eqU : ((num8 T Z : R[X]) : R⟦X⟧) = U := by simp [U, T, Z, num8, cn]
  refine ⟨l,r,num8 T Z ^ 2,Q,hl,?_,?_,(cop8 (s := T) (by
    unfold T; rw [← map_pow, hs, map_neg, map_ofNat])
    (by simpa only [map_ofNat] using h2.map Polynomial.C) Z).pow_left,?_,?_⟩
  · rw [Polynomial.coe_pow, eqU, eqQ, ← el, mul_pow]
  · rw [eqQ, map_pow, map_mul, hy, hv, one_mul, one_pow]
  · have hu : Top (num8 T Z) 8 0 := by
      unfold num8 Z T
      constructor
      · compute_degree!
      · apply Polynomial.coeff_eq_zero_of_natDegree_lt
        compute_degree!
    simpa [bit] using hu.square
  · have hq' : Top (quart (3 * T) Z) 4 1 := by
      unfold quart Z T
      constructor
      · compute_degree!
      · simp [Polynomial.coeff_X_pow, Polynomial.coeff_mul_X_pow', Polynomial.coeff_one]
    have hv' : Top (den8 T Z) 6 (-1) := by
      unfold den8 Z T
      constructor
      · compute_degree!
      · simp [Polynomial.coeff_X_pow, Polynomial.coeff_mul_X_pow', Polynomial.coeff_one]
    simpa [bit, Q] using hq'.mul hv'.square


private lemma progress (hy : constantCoeff Y = 1) (ht : IsUnit (2 * (t ^ 2 - 1)))
    (h : Good t Y c m) (l : Good t Y d n) (q : Good t Y (c + d) (m + n)) (k : ℕ) :
    Good t Y (c + k * d) (m + k ^ 2 * n) := by
  induction k using Nat.twoStepInduction with
  | zero => simpa
  | one => simpa
  | more k ih ik =>
    rw [show c + ((k + 2 : ℕ) : R) * d = c + ↑(k+1 : ℕ) * d + d by push_cast; ring]
    apply Good.step hy ht ik l (k := m + k ^ 2 * n)
    · rw [show c + ↑(k+1 : ℕ) * d - d = c + k * d by push_cast; ring]
      exact ih
    · ring
    · rw [show m + (k + 1) ^ 2 * n + n = m + k ^ 2 * n + 2 * (k * n + n) by ring]
      omega

private lemma grid {s : R} (hs : s ^ 2 = -7) (h2 : IsUnit (2 : R))
    (hy : constantCoeff Y = 1) (hq : Y ^ 2 = quart (C (3 * s)) X) (x y : ℕ) :
    Good (3 * s) Y (x + y * s) (x ^ 2 + 7 * y ^ 2) := by
  have ht : IsUnit (2 * ((3 * s) ^ 2 - 1)) := by
    rw [show 2 * ((3 * s) ^ 2 - 1) = -(2 ^ 7) by linear_combination 18 * hs]
    exact (h2.pow 7).neg
  have h0 : Good (3 * s) Y 0 0 := by
    refine ⟨0,1,0,1,⟨by simp,by simp,by simp [quart],by simp⟩,by simp,by simp,
      ⟨0,1,by simp⟩,⟨by simp,by simp [bit]⟩,⟨by simp,by simp [bit]⟩⟩
  have h1 : Good (3 * s) Y 1 1 := by
    refine ⟨X,Y,Polynomial.X ^ 2,1,⟨by simp,hy,hq,by simp⟩,by simp,by simp,⟨0,1,by simp⟩,
      ⟨by simp,by simp [bit]⟩,⟨by simp,by simp [bit, Polynomial.coeff_one]⟩⟩
  obtain ⟨h7,h8⟩ := start hs h2 hy hq
  have a := progress hy ht h0 h1 (by simpa) x
  have b := progress hy ht h7 h1 (by rw [add_comm]; exact h8) x
  simp only [zero_add, mul_one] at a b
  rw [mul_comm 7]
  exact progress hy ht a h7 (by rw [add_comm, Nat.add_comm]; exact b) y


end

section
open Polynomial (shiftedLegendre)

private lemma upChoose (n k : ℕ) :
    ((n+1).choose (k+1) : ℤ) * (k+1) = (n.choose k : ℤ) * (n+1) := by
  by_cases h : k ≤ n
  · rw [Nat.choose_succ_succ, Nat.cast_add, add_mul]
    have e := congrArg (Nat.cast : ℕ → ℤ) (Nat.choose_succ_right_eq n k)
    push_cast [h] at e
    linear_combination e
  · simp [Nat.choose_eq_zero_of_lt (show n < k by omega),
      Nat.choose_eq_zero_of_lt (show n+1 < k+1 by omega)]

private lemma legRow (n k : ℕ) :
    (shiftedLegendre (n+1)).coeff k * (n+1-k : ℤ) =
      (shiftedLegendre n).coeff k * (n+1+k : ℤ) := by
  rw [Polynomial.coeff_shiftedLegendre, Polynomial.coeff_shiftedLegendre,
    Nat.choose_symm_add, Nat.choose_symm_add, show n+1+k = n+k+1 by omega]
  by_cases h : k ≤ n+1
  · have e := congrArg (Nat.cast : ℕ → ℤ) (Nat.choose_mul_succ_eq n k)
    have f := congrArg (Nat.cast : ℕ → ℤ) (Nat.choose_mul_succ_eq (n+k) k)
    rw [show n+k+1-k = n+1 by omega] at f
    push_cast [h] at e f
    apply mul_right_cancel₀ (by positivity : (n+1 : ℤ) ≠ 0)
    linear_combination (-1 : ℤ) ^ k * (n+1) *
      (-((n+k+1).choose k : ℤ) * e - (n.choose k : ℤ) * f)
  · simp [Nat.choose_eq_zero_of_lt (show n+1 < k by omega),
      Nat.choose_eq_zero_of_lt (show n < k by omega)]

private lemma legDiag (n k : ℕ) :
    (shiftedLegendre (n+1)).coeff (k+1) * (k+1 : ℤ) ^ 2 =
      -(shiftedLegendre n).coeff k * (n+k+1) * (n+k+2) := by
  rw [Polynomial.coeff_shiftedLegendre, Polynomial.coeff_shiftedLegendre,
    Nat.choose_symm_add, Nat.choose_symm_add, show n+1+(k+1) = n+k+1+1 by omega, pow_succ]
  have e := congrArg (Nat.cast : ℕ → ℤ) (Nat.choose_mul_succ_eq (n+k) k)
  rw [show n+k+1-k = n+1 by omega] at e
  push_cast at e
  rw [show ∀ a b c d : ℤ, a * b * c * d ^ 2 = a * (b * d) * (c * d) by intros; ring,
    upChoose, upChoose]
  push_cast
  linear_combination (-1 : ℤ) ^ k * n.choose k * (n+k+2) * e

private lemma legRec (n : ℕ) :
    Polynomial.C (n+2 : ℤ) * shiftedLegendre (n+2) =
    Polynomial.C (2*n+3 : ℤ) * ((1 - Polynomial.C 2 * Polynomial.X) *
      shiftedLegendre (n+1)) - Polynomial.C (n+1 : ℤ) * shiftedLegendre n := by
  ext k
  rw [sub_mul, one_mul, mul_assoc (Polynomial.C 2)]
  cases k with
  | zero => simp [Polynomial.coeff_shiftedLegendre]; ring
  | succ k =>
    simp only [Polynomial.coeff_C_mul, Polynomial.coeff_sub, Polynomial.coeff_X_mul]
    have e := legRow (n+1) (k+1)
    have f := legRow n (k+1)
    have g := legDiag (n+1) k
    push_cast at e f g
    apply mul_right_cancel₀ (by positivity : ((n+k+3 : ℤ) * (n+k+2)) ≠ 0)
    linear_combination ((2*n+3) * (n+k+2) - (n+1 : ℤ) * ((n : ℤ)-k)) * e -
      (n+1 : ℤ) * (n+k+3) * f + 2 * (2*n+3 : ℤ) * g

private def legSeries (z : R) : R⟦X⟧ :=
  mk fun n => Polynomial.aeval z (shiftedLegendre n)

omit [IsDomain R] [CharZero R] in
private lemma legZero (z : R) : constantCoeff (legSeries z) = 1 := by
  rw [← coeff_zero_eq_constantCoeff, legSeries, coeff_mk]
  simp [shiftedLegendre]

omit [IsDomain R] [CharZero R] in
private lemma legDiff (z : R) (h : t = 1 - 2 * z) :
    (1 - 2 * C t * X + X ^ 2) * derivative (legSeries z) =
      (C t - X) * legSeries z := by
  have hx (B : R⟦X⟧) (n : ℕ) : coeff (n+1) (X * B) = coeff n B := by
    simp
  rw [add_mul, sub_mul, one_mul, sub_mul, mul_assoc (2 * C t),
    ← map_ofNat (C (R := R)) 2, ← map_mul]
  ext n
  cases n with
  | zero =>
    rw [map_add, map_sub, coeff_derivative]
    norm_num [coeff_zero_eq_constantCoeff, h, legSeries, shiftedLegendre, sum_range_succ]
    ring
  | succ n =>
    rw [map_add, map_sub, map_sub, coeff_C_mul, coeff_C_mul, hx, hx,
      show X ^ 2 * derivative (legSeries z) = X * (X * derivative (legSeries z)) by ring, hx]
    have he : coeff n (X * derivative (legSeries z)) = n * coeff n (legSeries z) := by
      cases n with
      | zero => simp [coeff_zero_eq_constantCoeff]
      | succ n => rw [hx, coeff_derivative, Nat.cast_succ, mul_comm]
    rw [he, coeff_derivative, coeff_derivative, h]
    have e := congrArg (Polynomial.aeval z) (legRec n)
    simp [map_ofNat] at e
    simp only [legSeries, coeff_mk, Nat.cast_succ]
    linear_combination e


private lemma gen (z : R) (h : t = 1 - 2 * z) :
    ∃ Y L : R⟦X⟧, constantCoeff Y = 1 ∧ Y ^ 2 = quart (C t) X ∧
      Y * L = 1 ∧ ∀ m, coeff (2 * m) L = Polynomial.aeval z (shiftedLegendre m) := by
  let F := legSeries z
  let P : R⟦X⟧ := 1 - 2 * C t * X + X ^ 2
  have de : derivative P = -2 * (C t - X) := by
    simp only [P, map_add, map_sub, Derivation.leibniz, derivative_pow, derivative_X,
      derivative_C, smul_eq_mul, show derivative (2 : R⟦X⟧) = 0 by
        rw [← map_ofNat (C (R := R)) 2, derivative_C]]
    norm_num
    ring
  have d : derivative (P * F ^ 2) = 0 := by
    rw [Derivation.leibniz, de, derivative_pow, smul_eq_mul, smul_eq_mul]
    norm_num
    have e : P * derivative F = (C t - X) * F := legDiff z h
    linear_combination 2 * F * e
  have e : P * F ^ 2 = 1 := by
    ext n
    cases n with
    | zero => simp [coeff_zero_eq_constantCoeff, P, F, legZero]
    | succ n =>
      have u := coeff_derivative (P * F ^ 2) n
      rw [d, map_zero] at u
      rw [coeff_one, ite_eq_right (Nat.succ_ne_zero n)]
      exact (mul_eq_zero.mp u.symm).resolve_right
        (show (n : R) + 1 ≠ 0 by exact_mod_cast Nat.succ_ne_zero n)
  let L := expand 2 (by decide) F
  have eq : quart (C t) X * L ^ 2 = 1 := by
    have u := congrArg (expand (R := R) 2 (by decide)) e
    simp only [P, map_mul, map_pow, map_add, map_sub, map_one, map_ofNat,
      expand_X, expand_C] at u
    rw [← pow_mul] at u
    exact u
  refine ⟨quart (C t) X * L, L, ?_, ?_, by rw [mul_assoc, ← sq, eq], ?_⟩
  · simp [quart, L, F, legZero]
  · linear_combination quart (C t) X * eq
  · intro m
    rw [show L = expand 2 (by decide) F from rfl, coeff_expand_mul]
    exact coeff_mk _ _
end


section
omit [CharZero R] [IsDomain R]

private lemma conv {A B : R⟦X⟧} {r : R} {n : ℕ}
    (h : ∀ i j, i + j = n → r ∣ coeff i A * coeff j B) :
    r ∣ coeff n (A * B) := by
  rw [coeff_mul]
  exact dvd_sum fun ⟨i,j⟩ hij => h i j (mem_antidiagonal.mp hij)

private lemma except {A B : R⟦X⟧} {r : R} {n a b : ℕ} (hab : a + b = n)
    (h : ∀ i j, i + j = n → i ≠ a → r ∣ coeff i A * coeff j B) :
    r ∣ coeff n (A * B) - coeff a A * coeff b B := by
  rw [coeff_mul]
  have hm : (a,b) ∈ antidiagonal n := mem_antidiagonal.mpr hab
  let F (u : ℕ × ℕ) := coeff u.1 A * coeff u.2 B
  change r ∣ ∑ u ∈ antidiagonal n, F u - F (a,b)
  rw [← sum_erase_eq_sub hm]
  apply dvd_sum
  rintro ⟨i,j⟩ hij
  obtain ⟨hne, hu⟩ := mem_erase.mp hij
  have eq := mem_antidiagonal.mp hu
  change i + j = n at eq
  exact h i j eq (by intro; apply hne; congr; omega)

private lemma lowMul {A B : R⟦X⟧} {r : R} {n : ℕ}
    (h : ∀ i ≤ n, r ∣ coeff i A) : r ∣ coeff n (A * B) :=
  conv fun i _ e => dvd_mul_of_dvd_left (h i (by omega)) _

private lemma doubleDvd {A : R⟦X⟧} {r : R} {p : ℕ} (h : ∀ i < p, r ∣ coeff i A)
    {n : ℕ} (hn : n < 2 * p) : r ∣ coeff n (A ^ 2) := by
  rw [sq]
  apply conv
  intro i j e
  by_cases hi : i < p
  · exact dvd_mul_of_dvd_left (h i hi) _
  · exact dvd_mul_of_dvd_right (h j (by omega)) _

private lemma leading {p : ℕ} (hp : 0 < p) {r : R} {A B : R⟦X⟧}
    (hzf : constantCoeff f = 0) (h : ∀ i < 2 * p, i ≠ p → r ∣ coeff i f)
    (h' : ∀ i, 2 * p < i → i < 3 * p → r ∣ coeff i (f ^ 2))
    (ha : A = f ^ 2 * B) (hb : constantCoeff B = 1)
    (ht : coeff (2 * p) A = 1) (hd : ∀ i, 2 * p < i → coeff i A = 0) :
    r ^ 2 ∣ 1 - coeff p f ^ 2 := by
  have small (i : ℕ) (hi : i < 2 * p) : r ∣ coeff i (f ^ 2) :=
    doubleDvd (p := p) (fun j hj => h j (by omega) (by omega)) hi
  have top : r ∣ 1 - coeff (2 * p) (f ^ 2) := by
    have e := except (A := f ^ 2) (B := B) (r := r) (Nat.add_zero (2 * p))
      (fun i _ hij hi => dvd_mul_of_dvd_left (small i (by omega)) _)
    rwa [← ha, ht, coeff_zero_eq_constantCoeff, hb, mul_one] at e
  have lowB (j : ℕ) (hj : 0 < j) (hj' : j < p) : r ∣ coeff j B := by
    have e := except (A := f ^ 2) (B := B) (r := r) (a := 2 * p) (b := j) rfl
      (fun i _ hij hi => dvd_mul_of_dvd_left (if u : i < 2 * p then small i u else
        h' i (by omega) (by omega)) _)
    rw [← ha, hd _ (by omega), zero_sub, dvd_neg] at e
    convert dvd_add (dvd_mul_of_dvd_left top (coeff j B)) e using 1
    ring
  have e : r ^ 2 ∣ 1 - coeff (2 * p) (f ^ 2) := by
    rw [← ht, ha]
    have he := except (A := f ^ 2) (B := B) (r := r ^ 2) (Nat.add_zero (2 * p)) (by
      intro i j hij hi
      rw [sq r]
      by_cases hj : j < p
      · exact mul_dvd_mul (small i (by omega)) (lowB j (by omega) hj)
      apply dvd_mul_of_dvd_left
      rw [sq]
      apply conv
      intro a b hab
      by_cases hz : a = 0 ∨ b = 0
      · rcases hz with e | e <;> simp [e, coeff_zero_eq_constantCoeff, hzf]
      exact mul_dvd_mul (h a (by omega) (by omega)) (h b (by omega) (by omega)))
    rwa [coeff_zero_eq_constantCoeff, hb, mul_one] at he
  have u : r ^ 2 ∣ coeff (2 * p) (f ^ 2) - coeff p f ^ 2 := by
    rw [sq, sq, sq]
    apply except (by omega)
    intro i j hij hi
    by_cases hz : i = 2 * p ∨ j = 2 * p
    · have : coeff 0 f = 0 := by rwa [coeff_zero_eq_constantCoeff]
      rcases hz with h₁ | h₂
      · simp [show j = 0 by omega, this]
      · simp [show i = 0 by omega, this]
    exact mul_dvd_mul (h i (by omega) hi) (h j (by omega) (by omega))
  simpa using dvd_add e u
end


section
variable {p : ℕ} [hp : Fact p.Prime]

private lemma pUnit {n : ℕ} (h : ¬p ∣ n) : IsUnit (n : ℤ_[p]) :=
  PadicInt.isUnit_iff.mpr (PadicInt.norm_natCast_eq_one_iff.mpr
    (hp.out.coprime_iff_not_dvd.mpr h))

private lemma derivDvd {F : ℤ_[p]⟦X⟧} (hd : ∀ i, (p : ℤ_[p]) ∣ coeff i (derivative F))
    (i : ℕ) (hi : ¬p ∣ i) : (p : ℤ_[p]) ∣ coeff i F := by
  cases i with
  | zero => exact (hi (dvd_zero p)).elim
  | succ i =>
    have e := hd i
    rw [coeff_derivative, ← Nat.cast_succ] at e
    exact (pUnit hi).dvd_mul_right.mp e

private lemma unitRoot {t c d : ℤ_[p]} {Y L : ℤ_[p]⟦X⟧}
    (ho : Odd p) (h : Good t Y c p) (hc : (p : ℤ_[p]) ∣ c)
    (he : c * d = p) (hl : Y * L = 1) {n : ℕ} (hn : n + 1 = p) :
    (p : ℤ_[p]) ^ 2 ∣ coeff n L ^ 2 - d ^ 2 := by
  obtain ⟨f,v,A,B,hf,ha⟩ := h
  have dx : derivative f = C c * (v * L) := by
    rw [← mul_assoc, ← hf.dx, mul_comm Y, mul_assoc, hl, mul_one]
  have df (i : ℕ) : (p : ℤ_[p]) ∣ coeff i (derivative f) := by
    rw [dx, coeff_C_mul]
    exact dvd_mul_of_dvd_left hc _
  have low (i : ℕ) (hi : i < p) : (p : ℤ_[p]) ∣ coeff i f := by
    by_cases hz : i = 0
    · simp [hz, coeff_zero_eq_constantCoeff, hf.z]
    exact derivDvd df i (fun e => hi.not_ge (Nat.le_of_dvd (by omega) e))
  have gap (i : ℕ) (hi : i < 2 * p) (hne : i ≠ p) : (p : ℤ_[p]) ∣ coeff i f := by
    by_cases h : i < p
    · exact low i h
    apply derivDvd df
    rintro ⟨k,hk⟩
    by_cases u : k < 2
    · interval_cases k <;> simp_all only [mul_zero, mul_one] <;> omega
    have := Nat.mul_le_mul_left p (by omega : 2 ≤ k)
    omega
  have more (i : ℕ) (hi : 2 * p < i) (hi' : i < 3 * p) : (p : ℤ_[p]) ∣ coeff i (f ^ 2) := by
    apply derivDvd
    · intro j
      rw [derivative_pow, mul_comm]
      exact lowMul fun k _ => df k
    rintro ⟨k,hk⟩
    by_cases u : k < 3
    · have := Nat.mul_le_mul_left p (by omega : k ≤ 2)
      omega
    have := Nat.mul_le_mul_left p (by omega : 3 ≤ k)
    omega
  have hodd := Nat.odd_iff.mp ho
  have lead := leading hp.out.pos hf.z gap more ha.eq ha.one (by
    rw [Polynomial.coeff_coe, ha.num.val, bit, ite_eq_right (by omega : p % 2 ≠ 0)]
    ) (fun i hi => by
      rw [Polynomial.coeff_coe]
      exact Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt ha.num.bound hi))
  have h2 : IsUnit (2 : ℤ_[p]) := by
    simpa using pUnit (hp.out.coprime_iff_not_dvd.mp ho.coprime_two_right)
  obtain ⟨W, hw⟩ := isUnit_iff_exists_inv.mp (isUnit_iff_constantCoeff.mpr
    (show IsUnit (constantCoeff (v + 1)) by
      rw [map_add, hf.o, map_one, one_add_one_eq_two]; exact h2))
  have ev : v * L - L = f ^ 2 * ((f ^ 2 - 2 * C t) * W * L) := by
    have q := hf.eq
    unfold quart at q
    linear_combination W * L * q - (v - 1) * L * hw
  have ed : (p : ℤ_[p]) ^ 2 ∣ coeff n (v * L) - coeff n L := by
    rw [← map_sub, ev]
    apply lowMul
    intro i hi
    rw [sq, sq]
    exact conv fun a b hab => mul_dvd_mul (low a (by omega)) (low b (by omega))
  have ec := congrArg (coeff n) dx
  rw [coeff_derivative, coeff_C_mul, ← Nat.cast_succ, hn] at ec
  have eh : coeff n (v * L) = coeff p f * d := by
    apply mul_left_cancel₀ (left_ne_zero_of_mul (show c * d ≠ 0 by
      rw [he]; exact_mod_cast hp.out.ne_zero))
    rw [← ec, mul_left_comm, he, show n.succ = p from hn]
  rw [eh] at ed
  have eu := dvd_add (dvd_mul_of_dvd_right ed (coeff p f * d + coeff n L))
    (dvd_mul_of_dvd_left lead (d ^ 2))
  convert dvd_neg.mpr eu using 1
  ring


private lemma rootSeven {x y : ℕ} (hx : ¬p ∣ x) (hy : ¬p ∣ y)
    (hp' : (p : ℤ_[p]) = (x : ℤ_[p]) ^ 2 + 7 * (y : ℤ_[p]) ^ 2)
    (h2 : IsUnit (2 : ℤ_[p])) :
    ∃ s : ℤ_[p], s ^ 2 = -7 ∧ (p : ℤ_[p]) ∣ x + y * s := by
  obtain ⟨u,hu⟩ := isUnit_iff_exists_inv.mp (pUnit hy)
  let a : ℤ_[p] := -(x * u)
  have ea : (y : ℤ_[p]) * a = -x := by unfold a; rw [mul_neg, mul_left_comm, hu, mul_one]
  have ua : IsUnit a :=
    ((pUnit hx).mul (isUnit_iff_exists_inv.mpr ⟨y, (mul_comm _ _).trans hu⟩)).neg
  let F : ℤ_[p][X] := Polynomial.X ^ 2 + 7
  have ev (z : ℤ_[p]) : Polynomial.aeval z F = z ^ 2 + 7 := by simp [F]
  have ed : Polynomial.aeval a (Polynomial.derivative F) = 2 * a := by
    norm_num [F, Polynomial.derivative_pow]
  have e : (p : ℤ_[p]) ∣ a ^ 2 + 7 := by
    apply ((pUnit hy).pow 2).dvd_mul_left.mp
    rw [mul_add, ← mul_pow, ea, neg_sq, mul_comm _ (7 : ℤ_[p]), ← hp']
  obtain ⟨s,hs,ha,_⟩ := hensels_lemma (F := F) (a := a) (by
    rw [ed, PadicInt.isUnit_iff.mp (h2.mul ua), one_pow, ev, PadicInt.norm_lt_one_iff_dvd]
    exact e)
  rw [ev] at hs
  rw [ed, PadicInt.isUnit_iff.mp (h2.mul ua), PadicInt.norm_lt_one_iff_dvd] at ha
  refine ⟨s, eq_neg_of_add_eq_zero_left hs, ?_⟩
  rw [show (x : ℤ_[p]) + y * s = y * (s - a) by rw [mul_sub, ea]; ring]
  exact dvd_mul_of_dvd_right ha _

private def value (m : ℕ) : ℤ :=
  ∑ k ∈ range (m + 1), (Polynomial.shiftedLegendre m).coeff k * (k.centralBinom * 16 ^ k)

private lemma evaluate {x y m : ℕ} (hx : ¬p ∣ x) (hy : ¬p ∣ y) (hm : 2 * m + 1 = p)
    (he : p = x ^ 2 + 7 * y ^ 2) :
    (value m : ZMod (p ^ 2)) = 4 * (x : ZMod (p ^ 2)) ^ 2 - 2 * p := by
  have ho : Odd p := ⟨m,hm.symm⟩
  have h2 : IsUnit (2 : ℤ_[p]) := by
    simpa using pUnit (hp.out.coprime_iff_not_dvd.mp ho.coprime_two_right)
  have hp' : (p : ℤ_[p]) = (x : ℤ_[p]) ^ 2 + 7 * (y : ℤ_[p]) ^ 2 := by exact_mod_cast he
  obtain ⟨s,hs,hc⟩ := rootSeven hx hy hp' h2
  obtain ⟨u,hu⟩ := isUnit_iff_exists_inv.mp h2
  let z := (1 - 3 * s) * u
  have ez : 3 * s = 1 - 2 * z := by unfold z; linear_combination (1 - 3 * s) * hu
  have ew : z * (1 - z) = 16 := by
    apply mul_left_cancel₀ (h2.pow 2).ne_zero
    linear_combination (3 * s + 1 - 2 * z) * ez - 9 * hs
  obtain ⟨Y,L,hy0,hq,hl,hlc⟩ := gen z ez
  have hg := grid hs h2 hy0 hq x y
  rw [← he] at hg
  let c : ℤ_[p] := x + y * s
  let d : ℤ_[p] := x - y * s
  have ecd : c * d = p := by
    unfold c d
    rw [hp']
    linear_combination -(y : ℤ_[p]) ^ 2 * hs
  have hd := unitRoot ho hg hc ecd hl hm
  have eq : coeff (2 * m) L ^ 2 = (value m : ℤ_[p]) := by
    rw [hlc, ← map_pow, Polynomial.shiftedLegendre_sq]
    simp [map_sum, ew, value, mul_assoc]
  rw [eq] at hd
  have hv : (p : ℤ_[p]) ^ 2 ∣ (value m : ℤ_[p]) - (4 * x ^ 2 - 2 * p : ℤ_[p]) := by
    have hb : (p : ℤ_[p]) ^ 2 ∣ c ^ 2 := pow_dvd_pow_of_dvd hc 2
    convert dvd_sub hd hb using 1
    unfold c d
    linear_combination 2 * hp' + 2 * (y : ℤ_[p]) ^ 2 * hs
  obtain ⟨b,hb⟩ := hv
  have hh := congrArg (PadicInt.toZModPow 2) hb
  have hz : (p : ZMod (p ^ 2)) ^ 2 = 0 := by rw [← Nat.cast_pow, ZMod.natCast_self]
  simpa only [map_sub, map_pow, map_mul, map_natCast, map_intCast, map_ofNat, hz, zero_mul,
    sub_eq_zero] using hh
end


section
variable {p : ℕ} [hp : Fact p.Prime]

-- Walk down Pascal's triangle on one side and up on the other.
private lemma opposite {b c : ℕ} (h : b + c + 1 = p) {j : ℕ} (hj : j ≤ b) :
    (b.choose j : ZMod p) = (-1) ^ j * ((c+j).choose j : ZMod p) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have e := congrArg (Nat.cast : ℕ → ZMod p) (Nat.choose_succ_right_eq b j)
    have f := congrArg (Int.castRingHom (ZMod p)) (upChoose (c+j) j)
    have h0 : (j : ZMod p) + 1 ≠ 0 := by
      rw [← Nat.cast_succ, Ne, ZMod.natCast_eq_zero_iff]
      exact fun hc => (show j.succ < p by omega).not_ge (Nat.le_of_dvd (by omega) hc)
    have hb : (b : ZMod p) - j = -(↑(c+j : ℕ) + 1) := by
      have hz : ((b + c + 1 : ℕ) : ZMod p) = 0 := by rw [h, ZMod.natCast_self]
      push_cast at hz ⊢
      linear_combination hz
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega), hb, Nat.cast_succ,
      ih (by omega)] at e
    simp only [map_mul, map_add, map_natCast, map_one] at f
    apply mul_right_cancel₀ h0
    rw [e, pow_succ, ← Nat.add_assoc c j 1]
    linear_combination (-1 : ZMod p) ^ j * f

private lemma squareError {b c j : ℕ} (h : b + c + 1 = p) (hj : 2 * j ≤ b) :
    ((b.choose (2 * j) : ZMod (p ^ 2)) - (c + 2 * j).choose (2 * j)) ^ 2 = 0 := by
  let u := (b.choose (2 * j) : ℤ) - (c + 2 * j).choose (2 * j)
  have hu : (p : ℤ) ∣ u := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simp only [u, Int.cast_sub, Int.cast_natCast, opposite h hj, pow_mul, neg_one_sq, one_pow,
      one_mul, sub_self]
  have e := (ZMod.intCast_zmod_eq_zero_iff_dvd (u ^ 2) (p ^ 2)).mpr (by
    rw [Nat.cast_pow]
    exact pow_dvd_pow_of_dvd hu 2)
  simpa [u] using e

omit hp in
private lemma evenPart {S : Type} [CommRing S] (j d : ℕ) (F : S⟦X⟧)
    (hf : F * (1 - X) ^ (j + 1) = 1) :
    (∑ i ∈ range (2 * d + 1), (-1 : S) ^ i * coeff i F * coeff (2 * d - i) F) =
      coeff d F := by
  have hd := congrArg (expand (R := S) 2 (by decide)) hf
  have hn := congrArg (rescale (-1 : S)) hf
  simp only [map_mul, map_pow, map_sub, map_one, rescale_X, map_neg, neg_mul,
    one_mul, sub_neg_eq_add] at hn
  simp only [map_mul, map_pow, map_sub, map_one, expand_X] at hd
  have he : rescale (-1) F * F = expand 2 (by decide) F := by
    apply (isUnit_iff_constantCoeff.mpr
      (show IsUnit (constantCoeff ((1 - X ^ 2 : S⟦X⟧) ^ (j+1))) by simp)).mul_left_inj.mp
    rw [hd, show (1 - X ^ 2 : S⟦X⟧) = (1 + X) * (1 - X) by ring,
      mul_pow, mul_mul_mul_comm, hf, hn, mul_one]
  rw [← coeff_expand_mul 2 (by decide) F d, ← he, coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i k => coeff i (rescale (-1) F) * coeff k F)]
  simp [coeff_rescale]

private lemma folded (j d : ℕ) (h : 2 * j + 2 * d + 1 = p) :
    (∑ n ∈ range p, (-1 : ZMod (p ^ 2)) ^ n * (n.choose (2 * j) : ZMod (p ^ 2)) ^ 2) =
      ((2 * j + d).choose (2 * j) : ZMod (p ^ 2)) := by
  let F : (ZMod (p ^ 2))⟦X⟧ := mk fun i => ((2 * j + i).choose (2 * j) : ZMod (p ^ 2))
  have ep := evenPart (2 * j) d F (mk_add_choose_mul_one_sub_pow_eq_one _ _)
  simp only [F, coeff_mk] at ep
  rw [← ep]
  conv_lhs => arg 1; rw [← h, Nat.add_assoc]
  rw [sum_range_add, sum_eq_zero (s := range (2 * j)) (fun i hi => by
    rw [Nat.choose_eq_zero_of_lt (mem_range.mp hi)]; simp), zero_add]
  have ho : Odd p := ⟨j+d, by omega⟩
  have hu : IsUnit (2 : ZMod (p ^ 2)) := by
    exact_mod_cast (ZMod.isUnit_iff_coprime 2 (p ^ 2)).mpr (ho.coprime_two_left.pow_right 2)
  apply hu.mul_right_inj.mp
  conv_lhs => rw [two_mul]; rhs; rw [← sum_range_reflect]
  rw [← sum_add_distrib, mul_sum]
  apply sum_congr rfl
  intro i hi
  have hi' := mem_range_succ_iff.mp hi
  have e := squareError (p := p) (j := j) (b := 2 * j + i) (c := 2 * d - i)
    (by omega) (by omega)
  have hs : (-1 : ZMod (p ^ 2)) ^ (2 * d - i) = (-1) ^ i := by
    rw [neg_one_pow_eq_pow_mod_two, neg_one_pow_eq_pow_mod_two i, show
      (2 * d - i) % 2 = i % 2 by omega]
  rw [Nat.add_comm (2 * d - i)] at e
  simp only [Nat.add_sub_cancel, pow_add, pow_mul, neg_one_sq, one_pow, one_mul, hs]
  linear_combination (-1 : ZMod (p ^ 2)) ^ i * e


omit hp in
private lemma padRow {m n : ℕ} (hn : n ≤ 2 * m) :
    (a n : ZMod (p ^ 2)) = ∑ j ∈ range (m + 1),
      (n.choose (2 * j) : ZMod (p ^ 2)) ^ 2 * (j.centralBinom ^ 2 * (-16) ^ j) := by
  let F (j : ℕ) : ZMod (p ^ 2) :=
    (n.choose (2 * j) : ZMod (p ^ 2)) ^ 2 * (j.centralBinom ^ 2 * (-16) ^ j)
  have eq : (a n : ZMod (p ^ 2)) = ∑ j ∈ range (n + 1), F j := by
    unfold a
    rw [Int.cast_sum]
    apply sum_congr rfl
    intro j _
    have e := Nat.choose_mul (n := n) (k := 2 * j) (s := j) (by omega)
    rw [show 2 * j - j = j by omega, ← Nat.centralBinom_eq_two_mul_choose] at e
    simp only [F, Int.cast_mul, Int.cast_pow, Int.cast_natCast, Int.cast_neg, Int.cast_ofNat,
      ← mul_pow, ← Nat.cast_mul, ← e]
    push_cast
    ring
  rw [eq]
  have hz (j : ℕ) (hj : n < 2 * j) : F j = 0 := by simp [F, Nat.choose_eq_zero_of_lt hj]
  rcases le_total n m with h | h
  · exact sum_subset (range_mono (Nat.succ_le_succ h)) fun j _ hj =>
      hz j (by rw [mem_range] at hj; omega)
  · exact (sum_subset (range_mono (Nat.succ_le_succ h)) (f := F) fun j _ hj =>
      hz j (by rw [mem_range] at hj; omega)).symm

private lemma transform {m : ℕ} (h : 2 * m + 1 = p) :
    ((∑ i ∈ range p, (-1 : ℤ) ^ i * a i : ℤ) : ZMod (p ^ 2)) = value m := by
  rw [Int.cast_sum, value, Int.cast_sum]
  have hr (i : ℕ) (hi : i ∈ range p) := padRow (p := p) (m := m) (n := i)
    (by rw [mem_range] at hi; omega)
  simp only [Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one]
  rw [sum_congr rfl (fun i hi => congrArg ((-1 : ZMod (p ^ 2)) ^ i * ·) (hr i hi))]
  simp only [mul_sum, ← mul_assoc]
  rw [sum_comm]
  apply sum_congr rfl
  intro j hj
  have hj' := mem_range_succ_iff.mp hj
  rw [← sum_mul, ← sum_mul, folded j (m - j) (by omega : 2 * j + 2 * (m - j) + 1 = p),
    show 2 * j + (m - j) = m + j by omega, Polynomial.coeff_shiftedLegendre]
  have e := Nat.choose_mul (n := m+j) (s := j) (k := 2*j) (by omega)
  rw [Nat.add_sub_cancel, show 2*j-j = j by omega, ← Nat.centralBinom_eq_two_mul_choose,
    ← Nat.choose_symm_add] at e
  have u := congrArg (Nat.cast : ℕ → ZMod (p ^ 2)) e
  push_cast at u ⊢
  rw [neg_pow]
  linear_combination (j.centralBinom : ZMod (p ^ 2)) * (-1) ^ j * 16 ^ j * u
end

private lemma coord {p x y : ℕ} [hp : Fact p.Prime] (hne : p ≠ 7)
    (he : p = x ^ 2 + 7 * y ^ 2) : ¬p ∣ x ∧ ¬p ∣ y ∧ p ≠ 2 := by
  have hy : y ≠ 0 := by
    intro e
    rw [e, zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero] at he
    have h := hp.out.dvd_of_dvd_pow (dvd_of_eq he)
    have hx : x ≠ 0 := by intro; subst x; simp [hp.out.ne_zero] at he
    have := Nat.le_of_dvd (Nat.pos_of_ne_zero hx) h
    have := hp.out.two_le
    nlinarith
  have hx : x ≠ 0 := by
    intro e
    rw [e, zero_pow (by decide : 2 ≠ 0), zero_add] at he
    have h := hp.out.eq_one_or_self_of_dvd 7 ⟨_,he⟩
    omega
  have hxy : x < p ∧ y < p ∧ p ≠ 2 := by
    have := Nat.pos_of_ne_zero hx
    have := Nat.pos_of_ne_zero hy
    constructor
    · nlinarith
    constructor
    · nlinarith
    · intro; nlinarith
  exact ⟨fun e => hxy.1.not_ge (Nat.le_of_dvd (by omega) e),
    fun e => hxy.2.1.not_ge (Nat.le_of_dvd (by omega) e), hxy.2.2⟩
end

/-- Zhi-Wei Sun, July 17, 2010. Source clause 1: for every prime p with (p/7) = 1 and all integers
x, y with p = x² + 7y², ∑_{k<p} (−1)^k a(k) ≡ 4x² − 2p (mod p²).

The congruence follows from Theorem 1.1 of [Z.-W. Sun](https://arxiv.org/abs/1101.1946) and
Theorem 2 of [Kibelbek, Long, Moss, Sheller and Yuan](https://arxiv.org/abs/1210.4489).

Moved from `OpenConjectures/NumberTheory/OeisA179537`. -/
public theorem splitPrimeCongruence_holds : splitPrimeCongruence := by
  intro p hp
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  intro hleg x y hsq
  have hne : p ≠ 7 := by
    rintro rfl
    norm_num at hleg
  have he : p = x.natAbs ^ 2 + 7 * y.natAbs ^ 2 := by
    have hs : (p : ℤ) = (x.natAbs : ℤ) ^ 2 + 7 * (y.natAbs : ℤ) ^ 2 := by
      rw [Int.natCast_natAbs, Int.natCast_natAbs, sq_abs, sq_abs]
      exact hsq
    exact_mod_cast hs
  obtain ⟨hx,hy,h2⟩ := coord hne he
  obtain ⟨m,hm⟩ := hp.out.odd_of_ne_two h2
  rw [← Nat.cast_pow, ← ZMod.intCast_eq_intCast_iff, transform hm.symm,
    evaluate hx hy hm.symm he]
  have ex : (x.natAbs : ℤ) ^ 2 = x ^ 2 := by rw [Int.natCast_natAbs, sq_abs]
  have e := congrArg (Int.castRingHom (ZMod (p ^ 2))) ex
  simp only [map_pow, map_natCast, Int.coe_castRingHom] at e
  push_cast
  rw [e]

end MathlibExt.NumberTheory.OeisA179537Wanted
