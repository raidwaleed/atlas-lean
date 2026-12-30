/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
The Meta notice covers the new proof, integration, and adaptation changes.
Original upstream statement declarations retain their original notice and license above.
-/

module

public import MathlibExt.NumberTheory.OeisA3625Defs
public import MathlibExt.NumberTheory.OeisA79727Defs
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import MathlibExt.RingTheory.Polynomial.ShiftedLegendreSquare
import Mathlib.Algebra.QuadraticAlgebra.Int
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.Data.Nat.Choose.Lucas
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Tactic.NormNum.Prime

/-!
# Bala's half-square supercongruence for OEIS A079727

Let `a(n) = ∑_{k=0}^{n} C(2k,k)³`
(`MathlibExt.NumberTheory.OeisA79727Wanted.centralBinomialCubeSum`).
For every prime `p ≡ 3, 5, 6 (mod 7)`,
`MathlibExt.NumberTheory.OeisA79727Wanted.central_binomial_cube_half_square_congruence_holds`
proves `a((p² − 1)/2) ≡ p² (mod p⁴)`
(`MathlibExt.NumberTheory.OeisA79727Wanted.central_binomial_cube_half_square_congruence`).

## Main results

* `MathlibExt.NumberTheory.OeisA79727Wanted.central_binomial_cube_half_square_congruence_holds`

## Proof outline

Write `L_n(x) = ∑ C(n,k) C(n+k,k) (-x)^k` for the shifted Legendre polynomial, `m = (p − 1)/2`,
and `x₀ = 2 − 3ω` in `ℤ[ω]`, `ω² = ω − 2`, so that `x₀² − x₀ = −16`.

* Clausen's identity `L_n(x)² = ∑ C(n+k,2k) C(2k,k)² (x² − x)^k`, so `L_n(x₀)²` is an integer sum;
  this is `Polynomial.shiftedLegendre_sq`.
* An explicit degree-7 Vélu isogeny identity and the Hasse-invariant coefficient extraction give
  `p ∣ L_m(x₀)` for primes inert in `ℚ(√−7)`; Schur's congruence
  `L_{qp+r}(x) ≡ L_q(x^p) L_r(x) (mod p)` for `r < p` propagates it to `p ∣ L_{qp+m}(x₀)`.
* The multiplication-by-`p` polynomials `A_p, B_p` of the Jacobi quartic `y² = 1 − 2zu² + u⁴`
  (built by a Montgomery ladder, with reflection symmetry and the formal logarithm) give
  `L_{(p²−1)/2}(x₀) ≡ (−1)^m p (mod p³)`, hence `L_{(p²−1)/2}(x₀)² ≡ p² (mod p⁴)`.
* Expanding `C(2(pq+r), pq+r)` to first order modulo `p²` (for `r < p`) and using
  `p² ∣ L_m(x₀)²` and `p² ∣ L_{p+m}(x₀)²` shows `p²` divides `∑_{r ≤ m} C(2(pq+r), pq+r)³`
  for every block with `q ≤ m = (p − 1)/2` (`p ≥ 5`). This compares the Clausen sum at
  `(p² − 1)/2` with `a((p² − 1)/2)` modulo `p⁴`;
  the prime `p = 3` is checked directly.

## References

Proof method credited to Sai Smaran S B, *Complete Resolution of Peter Bala's Supercongruence
Conjectures for sum C(2k,k)^3 via Zero-Division Jacobi Quartic Endomorphisms*, aiXiv:2612.01279 /
hexagonmath 2612.00230 (2026). This formalization makes no claim of independence or priority.

Statement provenance (Peter Bala, conjecture 3): https://oeis.org/A079727.
Upstream Lean statement:
https://github.com/google-deepmind/formal-conjectures/blob/62f56e8e4dab933a720f649721875c478b0ecf1c/FormalConjectures/OEIS/79727.lean.
Related bibliography context (not read; unverified):

* https://arxiv.org/abs/0911.5665
* https://arxiv.org/abs/1012.3898
-/

@[expose] public section

namespace MathlibExt.NumberTheory.OeisA79727Wanted

open MathlibExt.NumberTheory.OeisA3625Wanted

/-- Bala's conjecture 3 in OEIS A079727: for every prime p ≡ 3, 5 or 6 (mod 7), a((p² − 1)/2) ≡ p²
(mod p⁴). -/
def central_binomial_cube_half_square_congruence : Prop :=
  ∀ p : ℕ, IsPrimeThreeFiveSixModSeven p →
    Nat.ModEq (p ^ 4) (centralBinomialCubeSum ((p ^ 2 - 1) / 2)) (p ^ 2)

end MathlibExt.NumberTheory.OeisA79727Wanted

end

namespace MathlibExt.NumberTheory.OeisA79727Wanted

/-- `ℤ[ω]` with `ω² = ω - 2`, i.e. `ω = (1 + √-7)/2`. -/
local notation "Zw" => QuadraticAlgebra ℤ (-2) 1

section Defs

open Finset Polynomial

/-- Shifted Legendre polynomial evaluated at `x`: `L_n(x) = ∑ C(n,k) C(n+k,k) (-x)^k`. -/
private def Lg {R : Type*} [CommRing R] (n : ℕ) (x : R) : R :=
  ∑ k ∈ range (n + 1), ((n.choose k * (n + k).choose k : ℕ) : R) * (-x) ^ k

/-- Clausen sum `∑ C(n+k,2k) C(2k,k)^2 (-16)^k` (equals `L_n(x0)^2`). -/
private def Cl (n : ℕ) : ℤ :=
  ∑ k ∈ range (n + 1), (((n + k).choose (2 * k) * (2 * k).choose k ^ 2 : ℕ) : ℤ) * (-16) ^ k


/-- `x0 = 2 - 3ω`; it satisfies `x0^2 - x0 = -16`. -/
private def x0 : Zw := ⟨2, -3⟩

/-- The Jacobi quartic `Q(u) = 1 - 2 z u^2 + u^4`. -/
private noncomputable def Qp {R : Type*} [CommRing R] (z : R) : R[X] := 1 - 2 * C z * X ^ 2 + X ^ 4

/-- Doubling step from an odd index `m` (triple `(A, B, C)`) to `2m`. -/
private noncomputable def dblOdd {R : Type*} [CommRing R] (z : R) (t : R[X] × R[X] × R[X]) :
    R[X] × R[X] × R[X] :=
  (2 * t.1 * t.2.1 * t.2.2, t.2.1 ^ 4 - t.1 ^ 4,
    (t.2.1 ^ 4 + t.1 ^ 4) * (Qp z * t.2.2 ^ 2 - 2 * C z * t.1 ^ 2 * t.2.1 ^ 2) +
      4 * t.1 ^ 4 * t.2.1 ^ 4)

/-- Doubling step from an even index `m` to `2m`. -/
private noncomputable def dblEven {R : Type*} [CommRing R] (z : R) (t : R[X] × R[X] × R[X]) :
    R[X] × R[X] × R[X] :=
  (2 * t.1 * t.2.1 * t.2.2, t.2.1 ^ 4 - Qp z ^ 2 * t.1 ^ 4,
    (t.2.1 ^ 4 + Qp z ^ 2 * t.1 ^ 4) * (t.2.2 ^ 2 - 2 * C z * Qp z * t.1 ^ 2 * t.2.1 ^ 2) +
      4 * Qp z ^ 2 * t.1 ^ 4 * t.2.1 ^ 4)

/-- Addition step `[o] + [e]` from an odd-index triple `o` and an even-index triple `e`
(consecutive indices). -/
private noncomputable def addStep {R : Type*} [CommRing R] (z : R) (o e : R[X] × R[X] × R[X]) :
    R[X] × R[X] × R[X] :=
  (o.1 * o.2.1 * e.2.2 + Qp z * e.1 * e.2.1 * o.2.2,
    o.2.1 ^ 2 * e.2.1 ^ 2 - Qp z * o.1 ^ 2 * e.1 ^ 2,
    (o.2.1 ^ 2 * e.2.1 ^ 2 + Qp z * o.1 ^ 2 * e.1 ^ 2) *
        (o.2.2 * e.2.2 - 2 * C z * o.1 * e.1 * o.2.1 * e.2.1) +
      2 * o.1 * e.1 * o.2.1 * e.2.1 * (o.1 ^ 2 * e.2.1 ^ 2 + Qp z * e.1 ^ 2 * o.2.1 ^ 2))

/-- Montgomery-ladder polynomial triples `(A_n, B_n, C_n)` modeling multiplication by `n` on
the Jacobi quartic `y² = 1 − 2 z u² + u⁴` via the polynomial and formal-series identities proved
below (for odd `n`, `A_n / B_n` and `y C_n / B_n²`; for even `n`, `y A_n / B_n` and `C_n / B_n²`).
-/
private noncomputable def lad {R : Type*} [CommRing R] (z : R) : ℕ → R[X] × R[X] × R[X]
  | 0 => (0, 1, 1)
  | 1 => (X, 1, 1)
  | n + 2 =>
    if (n + 2) % 2 = 0 then
      if ((n + 2) / 2) % 2 = 1 then dblOdd z (lad z ((n + 2) / 2))
      else dblEven z (lad z ((n + 2) / 2))
    else
      if ((n + 1) / 2) % 2 = 1 then addStep z (lad z ((n + 1) / 2)) (lad z ((n + 1) / 2 + 1))
      else addStep z (lad z ((n + 1) / 2 + 1)) (lad z ((n + 1) / 2))
termination_by n => n
decreasing_by all_goals omega

/-- In characteristic zero, coefficients of the formal logarithm
`ℓ(u) = ∑ L_n(x) u^{2n+1} / (2n+1)` in `FractionRing R`. -/
private noncomputable def lc {R : Type*} [CommRing R] [IsDomain R] (x : R)
    (d : ℕ) : FractionRing R :=
  if d % 2 = 1 then algebraMap R (FractionRing R) (Lg ((d - 1) / 2) x) / (d : FractionRing R)
  else 0

/-- The even series `g(u) = ∑ L_n(x) u^{2n}` (invariant differential `du / y`). -/
private noncomputable def gS {R : Type*} [CommRing R] (x : R) : PowerSeries R :=
  PowerSeries.mk fun k => if k % 2 = 0 then Lg (k / 2) x else 0


end Defs

section Clausen

open Finset Polynomial

private theorem clausen_choose_mul (n k : ℕ) :
    n.choose k * (n + k).choose k = (n + k).choose (2 * k) * (2 * k).choose k := by
  rcases le_or_gt k n with h | h
  · have := Nat.choose_mul (n := n + k) (k := 2 * k) (s := k) (by omega)
    rw [show n + k - k = n by omega, show 2 * k - k = k by omega] at this
    rw [this]; ring
  · rw [Nat.choose_eq_zero_of_lt h, Nat.choose_eq_zero_of_lt (by omega : n + k < 2 * k)]
    simp

/-- `Lg n` evaluates Mathlib's shifted Legendre polynomial. -/
private theorem aeval_shiftedLegendre {R : Type*} [CommRing R] (n : ℕ) (x : R) :
    aeval x (shiftedLegendre n) = Lg n x := by
  rw [aeval_eq_sum_range, natDegree_shiftedLegendre, Lg]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [coeff_shiftedLegendre, zsmul_eq_mul, Nat.choose_symm_add, neg_pow x]
  push_cast
  ring

/-- Clausen's identity: `Polynomial.shiftedLegendre_sq` evaluated at `x`. -/
private theorem clausen {R : Type*} [CommRing R] (n : ℕ) (x : R) :
    Lg n x ^ 2 = ∑ k ∈ range (n + 1),
      (((n + k).choose (2 * k) * (2 * k).choose k ^ 2 : ℕ) : R) * (x ^ 2 - x) ^ k := by
  rw [← aeval_shiftedLegendre, ← map_pow, shiftedLegendre_sq, map_sum]
  refine sum_congr rfl fun k _ ↦ ?_
  have h := congrArg (Nat.cast (R := R)) (clausen_choose_mul n k)
  push_cast at h
  rw [coeff_shiftedLegendre, Nat.choose_symm_add, Nat.centralBinom_eq_two_mul_choose,
    show x ^ 2 - x = -1 * (x * (1 - x)) by ring, mul_pow (-1 : R)]
  simp only [map_mul, map_pow, map_sub, map_neg, map_one, map_natCast, aeval_X]
  push_cast
  linear_combination ((-1) ^ k * ((2 * k).choose k : R) * (x * (1 - x)) ^ k) * h

end Clausen

section Schur

open Finset

private theorem schur_lucas (p : ℕ) [Fact p.Prime] (n k : ℕ) :
    ((n.choose k : ℕ) : ZMod p) =
      ((n % p).choose (k % p) : ZMod p) * ((n / p).choose (k / p) : ZMod p) := by
  have h := Choose.choose_modEq_choose_mod_mul_choose_div_nat (n := n) (k := k) (p := p)
  rw [← ZMod.natCast_eq_natCast_iff] at h
  exact_mod_cast h

private theorem schur_coeff (p : ℕ) [Fact p.Prime] (q r s t : ℕ) (hr : r < p) (ht : t < p) :
    (((q * p + r).choose (s * p + t) * (q * p + r + (s * p + t)).choose (s * p + t) : ℕ) :
        ZMod p) =
      ((q.choose s * (q + s).choose s * (r.choose t * (r + t).choose t) : ℕ) : ZMod p) := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have e1 : (q * p + r) % p = r := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr]
  have e2 : (q * p + r) / p = q := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hp, Nat.div_eq_of_lt hr, zero_add]
  have e3 : (s * p + t) % p = t := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt ht]
  have e4 : (s * p + t) / p = s := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hp, Nat.div_eq_of_lt ht, zero_add]
  push_cast
  rw [schur_lucas p (q * p + r), schur_lucas p (q * p + r + (s * p + t)), e1, e2, e3, e4]
  by_cases hrt : r + t < p
  · have e0 : q * p + r + (s * p + t) = (r + t) + (q + s) * p := by ring
    have e5 : (q * p + r + (s * p + t)) % p = r + t := by
      rw [e0, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hrt]
    have e6 : (q * p + r + (s * p + t)) / p = q + s := by
      rw [e0, Nat.add_mul_div_right _ _ hp, Nat.div_eq_of_lt hrt, zero_add]
    rw [e5, e6]
    ring
  · obtain ⟨w, hw⟩ : ∃ w, r + t = p + w := ⟨r + t - p, by omega⟩
    have hwp : w < t := by omega
    have e0 : q * p + r + (s * p + t) = w + (q + s + 1) * p := by linarith
    have e5 : (q * p + r + (s * p + t)) % p = w := by
      rw [e0, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
    have h0 : w.choose t = 0 := Nat.choose_eq_zero_of_lt hwp
    have e7 : (r + t) % p = w := by
      rw [hw, Nat.add_comm, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    have h1 : (((r + t).choose t : ℕ) : ZMod p) = 0 := by
      rw [schur_lucas p (r + t) t, Nat.mod_eq_of_lt ht, e7, h0]
      simp
    rw [e5, h0, h1]
    simp

private theorem schur_extend {R : Type*} [CommRing R] (n N : ℕ) (hN : n + 1 ≤ N) (x : R) :
    Lg n x = ∑ k ∈ range N, ((n.choose k * (n + k).choose k : ℕ) : R) * (-x) ^ k := by
  unfold Lg
  apply Finset.sum_subset (range_mono hN)
  intro k hk hk'
  simp only [mem_range] at hk hk'
  rw [Nat.choose_eq_zero_of_lt (by omega : n < k)]
  simp

private theorem schur_reindex {R : Type*} [CommRing R] (f : ℕ → R) (p q : ℕ) :
    ∑ k ∈ range (q * p), f k = ∑ s ∈ range q, ∑ t ∈ range p, f (s * p + t) := by
  induction q with
  | zero => simp
  | succ q ih => rw [Nat.succ_mul, sum_range_add, ih, sum_range_succ]

private theorem schur_dvd_of_zmod {R : Type*} [CommRing R] (p a b : ℕ) (h : (a : ZMod p) = b) :
    (p : R) ∣ (a : R) - b := by
  have h' := ((ZMod.natCast_eq_natCast_iff a b p).mp h).symm
  obtain ⟨m, hm⟩ := Nat.modEq_iff_dvd.mp h'
  refine ⟨(m : R), ?_⟩
  have := congrArg (Int.cast : ℤ → R) hm
  push_cast at this
  exact this

/-- Schur's congruence `L_{qp+r}(x) ≡ L_q(x^p) L_r(x) (mod p)` for `r < p`, `p` an odd prime. -/
private theorem schur {R : Type*} [CommRing R] (p : ℕ) (hp : p.Prime) (hodd : p ≠ 2) (x : R)
    (q r : ℕ) (hr : r < p) :
    (p : R) ∣ Lg (q * p + r) x - Lg q (x ^ p) * Lg r x := by
  have := Fact.mk hp
  have hpodd : Odd p := hp.odd_of_ne_two hodd
  rw [schur_extend (q * p + r) ((q + 1) * p) (by nlinarith) x, schur_reindex,
    schur_extend r p (by omega) x]
  unfold Lg
  rw [sum_mul_sum, ← sum_sub_distrib]
  apply dvd_sum
  intro s hs
  rw [← sum_sub_distrib]
  apply dvd_sum
  intro t ht
  have hsign : (-x ^ p) ^ s * (-x) ^ t = (-x) ^ (s * p + t) := by
    rw [pow_add, mul_comm s p, pow_mul, hpodd.neg_pow]
  have key := schur_dvd_of_zmod (R := R) p _ _ (schur_coeff p q r s t hr (mem_range.mp ht))
  have e : ((((q * p + r).choose (s * p + t) * (q * p + r + (s * p + t)).choose (s * p + t) : ℕ)
      : R) * (-x) ^ (s * p + t) -
      ((q.choose s * (q + s).choose s : ℕ) : R) * (-x ^ p) ^ s *
        (((r.choose t * (r + t).choose t : ℕ) : R) * (-x) ^ t)) =
      ((((q * p + r).choose (s * p + t) * (q * p + r + (s * p + t)).choose (s * p + t) : ℕ)
        : R) - ((q.choose s * (q + s).choose s * (r.choose t * (r + t).choose t) : ℕ) : R)) *
        (-x) ^ (s * p + t) := by
    rw [← hsign]
    push_cast
    ring
  rw [e]
  exact dvd_mul_of_dvd_left key _


end Schur

section Velu

open Polynomial Finset

section U2poly
variable {R : Type*} [CommRing R]

/-- Vélu denominator. -/
private def velu_D (s : R) : R := 1 + 7 * s - 21 * s ^ 2 - 91 * s ^ 3
/-- Vélu numerator. -/
private def velu_N (s : R) : R :=
  1 + 14 * s + 343 * s ^ 2 - 588 * s ^ 3 - 24353 * s ^ 4 - 120050 * s ^ 5 - 285719 * s ^ 6 -
    422576 * s ^ 7
/-- Vélu derivative factor. -/
private def velu_W (s : R) : R :=
  1 + 21 * s - 252 * s ^ 2 + 1764 * s ^ 3 + 43806 * s ^ 4 + 519302 * s ^ 5 + 3834740 * s ^ 6 +
    15183924 * s ^ 7 + 27681129 * s ^ 8 + 8252237 * s ^ 9
/-- Reflected cubic `1 - 35 s^2 - 98 s^3`. -/
private def velu_Qs (s : R) : R := 1 - 35 * s ^ 2 - 98 * s ^ 3
/-- `D'`. -/
private def velu_Dd (s : R) : R := 7 - 42 * s - 273 * s ^ 2
/-- `N'`. -/
private def velu_Nd (s : R) : R :=
  14 + 686 * s - 1764 * s ^ 2 - 97412 * s ^ 3 - 600250 * s ^ 4 - 1714314 * s ^ 5 -
    2958032 * s ^ 6

private theorem velu_velu_id (s : R) :
    velu_N s ^ 3 - 1715 * s ^ 2 * velu_D s ^ 4 * velu_N s + 33614 * s ^ 3 * velu_D s ^ 6 =
      velu_W s ^ 2 * velu_Qs s := by
  unfold velu_N velu_D velu_W velu_Qs; ring

private theorem velu_W_id (s : R) :
    velu_W s = velu_N s * velu_D s - s * velu_Nd s * velu_D s + 2 * s * velu_N s * velu_Dd s := by
  unfold velu_N velu_D velu_W velu_Nd velu_Dd; ring

end U2poly

private theorem velu_frob {p : ℕ} [Fact p.Prime] (H : (ZMod p)[X]) (h0 : H.coeff 0 = 1) :
    X ^ p ∣ H ^ p - 1 := by
  obtain ⟨G, hG⟩ : X ∣ H - 1 := by rw [X_dvd_iff]; simp [h0]
  have h : expand (ZMod p) p H - 1 = X ^ p * expand (ZMod p) p G := by
    rw [show H = X * G + 1 by rw [← hG]; ring, map_add, map_mul, expand_X, map_one]; ring
  rw [← ZMod.expand_card H, h]
  exact dvd_mul_right _ _

private theorem velu_deriv_v {p k : ℕ} [Fact p.Prime] (hpk : p = 2 * k + 3) :
    derivative (X * velu_D (X ^ 2 : (ZMod p)[X]) * velu_N (X ^ 2) ^ (k + 1)) =
      velu_N (X ^ 2) ^ k * velu_W (X ^ 2) := by
  have hD : derivative (velu_D (X ^ 2 : (ZMod p)[X])) = 2 * X * velu_Dd (X ^ 2) := by
    simp only [velu_D, velu_Dd, ← pow_mul]; simp [map_ofNat]; ring
  have hN : derivative (velu_N (X ^ 2 : (ZMod p)[X])) = 2 * X * velu_Nd (X ^ 2) := by
    simp only [velu_N, velu_Nd, ← pow_mul]; simp [map_ofNat]; ring
  have hc : (2 * ((k : (ZMod p)[X]) + 1) + 1) = 0 := by
    have h : ((2 * k + 3 : ℕ) : (ZMod p)[X]) = 0 := by
      rw [← hpk, ← C_eq_natCast, ZMod.natCast_self, map_zero]
    push_cast at h; linear_combination h
  rw [velu_W_id, derivative_mul, derivative_mul, derivative_pow_succ, hD, hN, derivative_X]
  simp only [map_add, map_natCast, map_one]
  linear_combination (X ^ 2 * velu_D (X ^ 2) * velu_Nd (X ^ 2) * velu_N (X ^ 2) ^ k) * hc


private theorem velu_N0 {p : ℕ} : (velu_N (X ^ 2 : (ZMod p)[X])).coeff 0 = 1 := by
  rw [coeff_zero_eq_eval_zero]; simp [velu_N]

private theorem velu_W0 {p : ℕ} : (velu_W (X ^ 2 : (ZMod p)[X])).coeff 0 = 1 := by
  rw [coeff_zero_eq_eval_zero]; simp [velu_W]

private theorem velu_key {p k : ℕ} [Fact p.Prime] (hpk : p = 2 * k + 3) :
    X ^ p ∣ (1 - 1715 * (X * velu_D (X ^ 2 : (ZMod p)[X]) * velu_N (X ^ 2) ^ (k + 1)) ^ 4 +
      33614 * (X * velu_D (X ^ 2 : (ZMod p)[X]) * velu_N (X ^ 2) ^ (k + 1)) ^ 6) ^ (k + 1) *
        derivative (X * velu_D (X ^ 2 : (ZMod p)[X]) * velu_N (X ^ 2) ^ (k + 1)) -
      velu_Qs (X ^ 2 : (ZMod p)[X]) ^ (k + 1) := by
  rw [velu_deriv_v hpk]
  have hN := velu_frob (velu_N (X ^ 2 : (ZMod p)[X])) velu_N0
  have hW := velu_frob (velu_W (X ^ 2 : (ZMod p)[X])) velu_W0
  rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem, map_sub, sub_eq_zero,
    map_pow, map_one] at hN hW
  have hV := congrArg (Ideal.Quotient.mk (Ideal.span {(X : (ZMod p)[X]) ^ p}))
    (velu_velu_id (X ^ 2 : (ZMod p)[X]))
  simp only [map_sub, map_add, map_mul, map_pow, map_ofNat] at hV
  rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem, map_sub, sub_eq_zero]
  simp only [map_sub, map_add, map_mul, map_pow, map_ofNat, map_one]
  set x := Ideal.Quotient.mk (Ideal.span {(X : (ZMod p)[X]) ^ p}) X
  set d := Ideal.Quotient.mk (Ideal.span {(X : (ZMod p)[X]) ^ p}) (velu_D (X ^ 2))
  set n := Ideal.Quotient.mk (Ideal.span {(X : (ZMod p)[X]) ^ p}) (velu_N (X ^ 2))
  set w := Ideal.Quotient.mk (Ideal.span {(X : (ZMod p)[X]) ^ p}) (velu_W (X ^ 2))
  set q := Ideal.Quotient.mk (Ideal.span {(X : (ZMod p)[X]) ^ p}) (velu_Qs (X ^ 2))
  have hN2 : n ^ (2 * k + 3) = 1 := by rw [← hpk]; exact hN
  have hW2 : w ^ (2 * k + 3) = 1 := by rw [← hpk]; exact hW
  have h1 : 1 - 1715 * (x * d * n ^ (k + 1)) ^ 4 + 33614 * (x * d * n ^ (k + 1)) ^ 6 =
      n ^ (2 * k) * w ^ 2 * q := by
    linear_combination (-1 - 1715 * x ^ 4 * d ^ 4 * n ^ (2 * k + 1) +
      33614 * x ^ 6 * d ^ 6 * n ^ (2 * k) * (n ^ (2 * k + 3) + 1)) * hN2 + n ^ (2 * k) * hV
  rw [h1]
  calc (n ^ (2 * k) * w ^ 2 * q) ^ (k + 1) * (n ^ k * w)
      = (n ^ (2 * k + 3)) ^ k * w ^ (2 * k + 3) * q ^ (k + 1) := by ring
    _ = q ^ (k + 1) := by rw [hN2, hW2]; ring

private theorem velu_extract {p : ℕ} [Fact p.Prime] (f v : (ZMod p)[X]) (hv0 : v.coeff 0 = 0)
    (hv1 : v.coeff 1 = 1) : (f.comp v * derivative v).coeff (p - 1) = f.coeff (p - 1) := by
  have hp1 : 1 ≤ p := (Fact.out : p.Prime).one_lt.le
  obtain ⟨u, rfl⟩ : X ∣ v := X_dvd_iff.mpr hv0
  have hu0 : u.coeff 0 = 1 := by simpa [coeff_X_mul] using hv1
  have key : ∀ i, ((X * u) ^ i * derivative (X * u)).coeff (p - 1) =
      if i = p - 1 then 1 else 0 := by
    intro i
    rcases lt_trichotomy i (p - 1) with h | h | h
    · rw [ite_eq_right h.ne]
      have hi : ((i : ZMod p) + 1) ≠ 0 := by
        have : ((i + 1 : ℕ) : ZMod p) ≠ 0 := by
          rw [Ne, ZMod.natCast_eq_zero_iff]
          intro hd; exact absurd (Nat.le_of_dvd (by omega) hd) (by omega)
        exact_mod_cast this
      have hd : (derivative ((X * u) ^ (i + 1))).coeff (p - 1) = 0 := by
        rw [coeff_derivative]
        have : ((p - 1 : ℕ) : ZMod p) + 1 = 0 := by
          rw [Nat.cast_sub hp1, Nat.cast_one, sub_add_cancel, ZMod.natCast_self]
        rw [this, mul_zero]
      rw [derivative_pow_succ, mul_assoc, coeff_C_mul] at hd
      exact (mul_eq_zero.mp hd).resolve_left hi
    · subst h
      rw [ite_eq_left rfl, mul_pow, mul_assoc, coeff_X_pow_mul', ite_eq_left le_rfl, Nat.sub_self,
        coeff_zero_eq_eval_zero]
      simp [derivative_mul, ← coeff_zero_eq_eval_zero, hu0]
    · rw [ite_eq_right h.ne', mul_pow, mul_assoc, coeff_X_pow_mul', ite_eq_right (by omega)]
  rw [comp, eval₂_eq_sum_range, Finset.sum_mul, finsetSum_coeff]
  simp only [mul_assoc, coeff_C_mul, key, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_range]
  split_ifs with h
  · rfl
  · rw [coeff_eq_zero_of_natDegree_lt (by omega)]


private theorem velu_coeff_comp_sq {p : ℕ} (G : (ZMod p)[X]) (c : ZMod p) (j : ℕ) :
    (G.comp (C c * X ^ 2)).coeff (2 * j) = G.coeff j * c ^ j := by
  have h : G.comp (C c * X ^ 2) = expand (ZMod p) 2 (G.comp (C c * X)) := by
    rw [expand_eq_comp_X_pow, comp_assoc]; simp
  rw [h, coeff_expand (by norm_num), ite_eq_left (dvd_mul_right 2 j),
    Nat.mul_div_cancel_left j (by norm_num), comp_C_mul_X_coeff]

private theorem velu_hasse_zero {p k : ℕ} [Fact p.Prime] (hpk : p = 2 * k + 3)
    (h7 : (-7 : ZMod p) ^ (k + 1) = -1) :
    ((1 - C 35 * X ^ 2 - C 98 * X ^ 3 : (ZMod p)[X]) ^ (k + 1)).coeff (k + 1) = 0 := by
  set S : (ZMod p)[X] := 1 - C 35 * X ^ 2 - C 98 * X ^ 3 with hS
  set v : (ZMod p)[X] := X * velu_D (X ^ 2) * velu_N (X ^ 2) ^ (k + 1) with hv
  have hv0 : v.coeff 0 = 0 := by simp [v, mul_assoc]
  have hv1 : v.coeff 1 = 1 := by
    simp only [v, mul_assoc, coeff_X_mul]; rw [coeff_zero_eq_eval_zero]; simp [velu_D, velu_N]
  have hdvd := velu_key hpk
  have hf : ((S ^ (k + 1)).comp (C (-7) * X ^ 2)).comp v =
      (1 - 1715 * v ^ 4 + 33614 * v ^ 6) ^ (k + 1) := by
    rw [comp_assoc, pow_comp]
    simp only [S, sub_comp, one_comp, mul_comp, C_comp, X_pow_comp]
    simp only [map_neg, map_ofNat]
    ring
  have hg : (S ^ (k + 1)).comp (C 1 * X ^ 2) = velu_Qs (X ^ 2 : (ZMod p)[X]) ^ (k + 1) := by
    rw [pow_comp]
    simp only [S, velu_Qs, sub_comp, one_comp, mul_comp, C_comp, X_pow_comp]
    simp only [map_one, map_ofNat]
    ring
  rw [← hf, ← hg, X_pow_dvd_iff] at hdvd
  have h0 := hdvd (p - 1) (by omega)
  rw [coeff_sub, velu_extract _ v hv0 hv1, show p - 1 = 2 * (k + 1) by omega, velu_coeff_comp_sq,
    velu_coeff_comp_sq, h7, one_pow] at h0
  have h2 : (2 : ZMod p) ≠ 0 := by
    have : ((2 : ℕ) : ZMod p) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff]
      intro hd; exact absurd (Nat.le_of_dvd (by norm_num) hd) (by omega)
    exact_mod_cast this
  have h3 : (2 : ZMod p) * (S ^ (k + 1)).coeff (k + 1) = 0 := by linear_combination -h0
  exact (mul_eq_zero.mp h3).resolve_left h2

private theorem velu_reflect_pow {R : Type*} [CommRing R] (f : R[X]) (hf : f.natDegree ≤ 3)
    (n : ℕ) :
    reflect (3 * n) (f ^ n) = reflect 3 f ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hd : (f ^ n).natDegree ≤ 3 * n := by
      have := natDegree_pow_le_of_le n hf; linarith
    rw [pow_succ, pow_succ, show 3 * (n + 1) = 3 * n + 3 by ring, reflect_mul _ _ hd hf, ih]

private theorem velu_reflect_F {p : ℕ} :
    reflect 3 (X ^ 3 - C 35 * X - C 98 : (ZMod p)[X]) = 1 - C 35 * X ^ 2 - C 98 * X ^ 3 := by
  ext i
  rw [coeff_reflect]
  rcases (show i ≤ 3 ∨ 3 < i by omega) with h | h
  · rw [revAt_le h]
    interval_cases i <;> simp [coeff_X, coeff_one, coeff_X_pow, coeff_C]
  · rw [← revAtFun_eq, revAtFun, ite_eq_right (by omega : ¬ i ≤ 3)]
    have h1 : i ≠ 0 := by omega
    have h2 : i ≠ 1 := by omega
    have h3 : i ≠ 2 := by omega
    have h4 : i ≠ 3 := by omega
    simp [coeff_X, coeff_one, coeff_X_pow, coeff_C, h1, h3, h4, Ne.symm h2]

private theorem velu_F_coeff {p k : ℕ} [Fact p.Prime] (hpk : p = 2 * k + 3)
    (h7 : (-7 : ZMod p) ^ (k + 1) = -1) :
    ((X ^ 3 - C 35 * X - C 98 : (ZMod p)[X]) ^ (k + 1)).coeff (2 * k + 2) = 0 := by
  have h := velu_hasse_zero hpk h7
  rw [← velu_reflect_F, ← velu_reflect_pow _ (by compute_degree) (k + 1), coeff_reflect,
    revAt_le (by omega), show 3 * (k + 1) - (k + 1) = 2 * k + 2 by omega] at h
  exact h


private theorem velu_choose_neg {p m : ℕ} [Fact p.Prime] (hpm : p = 2 * m + 1) :
    ∀ i ≤ m, (((m + i).choose i : ℕ) : ZMod p) = (-1) ^ i * (m.choose i : ZMod p) := by
  intro i
  induction i with
  | zero => intro _; simp
  | succ i ih =>
    intro hi
    have ih' := ih (by omega)
    have hi1 : ((i : ZMod p) + 1) ≠ 0 := by
      have : ((i + 1 : ℕ) : ZMod p) ≠ 0 := by
        rw [Ne, ZMod.natCast_eq_zero_iff]
        intro hd; exact absurd (Nat.le_of_dvd (by omega) hd) (by omega)
      exact_mod_cast this
    have e1 := Nat.add_one_mul_choose_eq (m + i) i
    have e2 := Nat.choose_succ_right_eq m i
    have hz : ((2 * m + 1 : ℕ) : ZMod p) = 0 := by rw [← hpm, ZMod.natCast_self]
    have c1 := congrArg (Nat.cast : ℕ → ZMod p) e1
    have c2 := congrArg (Nat.cast : ℕ → ZMod p) e2
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega : i ≤ m)] at c2
    push_cast at hz c1 c2
    rw [show m + (i + 1) = m + i + 1 by ring]
    apply mul_right_cancel₀ hi1
    linear_combination (-1) * c1 + ((m : ZMod p) + i + 1) * ih' - (-1) ^ (i + 1) * c2 +
      (-1) ^ i * (m.choose i : ZMod p) * hz

private theorem velu_affine_vanish {p k : ℕ} [Fact p.Prime] (hpk : p = 2 * k + 3)
    (h7' : (7 : ZMod p) ≠ 0)
    (hF : ((X ^ 3 - C 35 * X - C 98 : (ZMod p)[X]) ^ (k + 1)).coeff (2 * k + 2) = 0)
    {S : Type*} [CommRing S] [Algebra (ZMod p) S] (w : S) (hw : w ^ 2 = w - 2) :
    Lg (k + 1) (2 - 3 * w) = 0 := by
  set m := k + 1 with hm
  set a : S := -w - 3
  set b : S := 2 * w - 1
  set x : S := 2 - 3 * w
  set ι := algebraMap (ZMod p) S
  have ha : a ^ 3 - 35 * a - 98 = 0 := by simp only [a]; linear_combination (-w - 10) * hw
  have hb1 : 3 * a ^ 2 * b - 35 * b = b ^ 3 * x := by
    simp only [a, b, x]; linear_combination (24 * w ^ 2 - 22 * w + 5) * hw
  have hb2 : 3 * a * b ^ 2 = -(b ^ 3 * (1 + x)) := by
    simp only [a, b, x]; linear_combination (-24 * w ^ 2 + 24 * w - 6) * hw
  have hbb : b ^ 2 = -7 := by simp only [b]; linear_combination 4 * hw
  -- the affine identity
  have hA : C a ^ 3 - 35 * C a - 98 = (0 : S[X]) := by
    have := congrArg C ha; simpa only [map_sub, map_mul, map_pow, map_ofNat, map_zero] using this
  have hB1 : 3 * C a ^ 2 * C b - 35 * C b = C b ^ 3 * (C x : S[X]) := by
    have := congrArg C hb1; simpa only [map_sub, map_mul, map_pow, map_ofNat] using this
  have hB2 : 3 * C a * C b ^ 2 = -(C b ^ 3 * (1 + (C x : S[X]))) := by
    have := congrArg C hb2; simpa only [map_neg, map_add, map_one, map_mul, map_pow, map_ofNat]
      using this
  set L : S[X] := C a + C b * X
  have hL : ((X ^ 3 - C 35 * X - C 98 : (ZMod p)[X]) ^ m).eval₂ (C.comp ι) L =
      C (b ^ (3 * m)) * (X ^ m * ((X + C (-1)) ^ m * (X + C (-x)) ^ m)) := by
    rw [eval₂_pow]
    have h3 : (X ^ 3 - C 35 * X - C 98 : (ZMod p)[X]).eval₂ (C.comp ι) L =
        C b ^ 3 * (X * (X + C (-1)) * (X + C (-x))) := by
      simp only [eval₂_sub, eval₂_X_pow, eval₂_mul, eval₂_C, eval₂_X, RingHom.coe_comp,
        Function.comp_apply, L]
      simp only [map_ofNat, map_neg, map_one]
      linear_combination hA + X * hB1 + X ^ 2 * hB2
    rw [h3, mul_pow, mul_pow, mul_pow, ← pow_mul, ← map_pow]; ring
  -- coefficient via the sum
  have hdeg : ((X ^ 3 - C 35 * X - C 98 : (ZMod p)[X]) ^ m).natDegree < 3 * m + 1 := by
    have h1 : (X ^ 3 - C 35 * X - C 98 : (ZMod p)[X]).natDegree ≤ 3 := by compute_degree
    have := natDegree_pow_le_of_le m h1; omega
  have hLpow : ∀ i : ℕ, (L ^ i).coeff (2 * m) = a ^ (i - 2 * m) * (i.choose (2 * m) : S) *
      b ^ (2 * m) := by
    intro i
    have : L = (X + C a).comp (C b * X) := by simp [L]; ring
    rw [this, ← pow_comp, comp_C_mul_X_coeff, coeff_X_add_C_pow]
  have hleft : (((X ^ 3 - C 35 * X - C 98 : (ZMod p)[X]) ^ m).eval₂ (C.comp ι) L).coeff
      (2 * m) = 0 := by
    rw [eval₂_eq_sum_range' _ hdeg, finsetSum_coeff]
    apply Finset.sum_eq_zero
    intro i hi
    rw [Finset.mem_range] at hi
    rw [RingHom.coe_comp, Function.comp_apply, coeff_C_mul, hLpow]
    rcases lt_trichotomy i (2 * m) with h | h | h
    · rw [Nat.choose_eq_zero_of_lt h]; simp
    · subst h; rw [show 2 * m = 2 * k + 2 by omega, hF]; simp
    · have hd : p ∣ i.choose (2 * m) := by
        have := (Fact.out : p.Prime).dvd_choose_add (a := 2 * m) (b := i - 2 * m)
          (by omega) (by omega) (by omega)
        rwa [Nat.add_sub_cancel' h.le] at this
      have : ((i.choose (2 * m) : ℕ) : S) = 0 := by
        rw [← map_natCast ι, (ZMod.natCast_eq_zero_iff _ _).mpr hd, map_zero]
      rw [this]; simp
  have hright : (C (b ^ (3 * m)) * (X ^ m * ((X + C (-1)) ^ m * (X + C (-x)) ^ m))).coeff
      (2 * m) = b ^ (3 * m) * ((-1) ^ m * Lg m x) := by
    rw [coeff_C_mul, coeff_X_pow_mul', ite_eq_left (by omega), show 2 * m - m = m by omega,
      coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    congr 1
    simp only [Lg, Finset.mul_sum, coeff_X_add_C_pow]
    apply Finset.sum_congr rfl
    intro i hi
    have hi' : i ≤ m := by rw [Finset.mem_range] at hi; omega
    have hc := velu_choose_neg (show p = 2 * m + 1 by omega) i hi'
    have hcS : (((m + i).choose i : ℕ) : S) = (-1) ^ i * (m.choose i : S) := by
      rw [← map_natCast ι, hc]; simp
    rw [Nat.sub_sub_self hi', Nat.choose_symm hi', Nat.cast_mul, hcS]
    have hpow : (-1 : S) ^ m = (-1) ^ (m - i) * (-1) ^ i := by
      rw [← pow_add, Nat.sub_add_cancel hi']
    have hsq : (-1 : S) ^ i * (-1) ^ i = 1 := by
      rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
    rw [hpow]
    linear_combination (-(-1) ^ (m - i) * (m.choose i : S) ^ 2 * (-x) ^ i) * hsq
  have h0 : b ^ (3 * m) * ((-1) ^ m * Lg m x) = 0 := by rw [← hright, ← hL, hleft]
  have hbu : IsUnit b := by
    have h7'' : (-7 : ZMod p) ≠ 0 := neg_ne_zero.mpr h7'
    refine IsUnit.of_mul_eq_one (b * ι (-7 : ZMod p)⁻¹) ?_
    rw [← mul_assoc, ← sq, hbb, show (-7 : S) = ι (-7) by rw [map_neg, map_ofNat], ← map_mul,
      mul_inv_cancel₀ h7'', map_one]
  have hu : IsUnit (b ^ (3 * m) * (-1) ^ m) := (hbu.pow _).mul (isUnit_neg_one.pow _)
  rw [← mul_assoc] at h0
  exact (hu.mul_right_eq_zero).mp h0


private theorem velu_neg7 {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (h7 : p % 7 = 3 ∨ p % 7 = 5 ∨ p % 7 = 6) :
    (-7 : ZMod p) ^ (p / 2) = -1 := by
  have hsq : ¬IsSquare ((3 : ℤ) : ZMod 7) ∧ ¬IsSquare ((5 : ℤ) : ZMod 7) ∧
      ¬IsSquare ((6 : ℤ) : ZMod 7) := by decide
  have : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  have e1 : ((legendreSym p (-1) : ℤ) : ZMod p) = (-1) ^ (p / 2) := by
    rw [legendreSym.eq_pow]; simp
  have e2 := legendreSym.quadratic_reciprocity' (p := 7) (q := p) (by norm_num) hp2
  simp only [Nat.cast_ofNat] at e2
  have e3 : legendreSym 7 (p : ℤ) = -1 := by
    rw [legendreSym.mod]
    rcases h7 with h | h | h
    · rw [show (p : ℤ) % ((7 : ℕ) : ℤ) = 3 by omega]
      exact (legendreSym.eq_neg_one_iff 7).mpr hsq.1
    · rw [show (p : ℤ) % ((7 : ℕ) : ℤ) = 5 by omega]
      exact (legendreSym.eq_neg_one_iff 7).mpr hsq.2.1
    · rw [show (p : ℤ) % ((7 : ℕ) : ℤ) = 6 by omega]
      exact (legendreSym.eq_neg_one_iff 7).mpr hsq.2.2
  have e4 : (-7 : ZMod p) ^ (p / 2) = ((legendreSym p (-7) : ℤ) : ZMod p) := by
    rw [legendreSym.eq_pow]; push_cast; ring
  rw [e4, show (-7 : ℤ) = -1 * 7 by norm_num, legendreSym.mul, Int.cast_mul, e1, e2, e3,
    show 7 / 2 = 3 by norm_num]
  push_cast
  rcases Nat.even_or_odd (p / 2) with he | ho
  · rw [he.neg_one_pow, (he.mul_left 3).neg_one_pow]; ring
  · rw [ho.neg_one_pow, (Nat.odd_mul.mpr ⟨by decide, ho⟩).neg_one_pow]; ring

/-- Algebraic Vélu supersingularity: `p ∣ L_{(p-1)/2}(x0)` in `ℤ[ω]` for `p ≡ 3, 5, 6 (mod 7)`. -/
private theorem velu (p : ℕ) (hp : p.Prime) (h7 : p % 7 = 3 ∨ p % 7 = 5 ∨ p % 7 = 6) :
    (p : Zw) ∣ Lg ((p - 1) / 2) x0 := by
  have := Fact.mk hp
  have hp2 : p ≠ 2 := by rintro rfl; omega
  obtain ⟨k, hpk⟩ : ∃ k, p = 2 * k + 3 := by
    rcases hp.eq_two_or_odd' with h | ⟨j, hj⟩
    · exact absurd h hp2
    · exact ⟨j - 1, by have := hp.two_le; omega⟩
  have hneg7 : (-7 : ZMod p) ^ (k + 1) = -1 := by
    rw [← show p / 2 = k + 1 by omega]; exact velu_neg7 hp2 h7
  have h7' : (7 : ZMod p) ≠ 0 := by
    have : ((7 : ℕ) : ZMod p) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff]
      intro hd
      have := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp hd
      omega
    exact_mod_cast this
  have hF := velu_F_coeff hpk hneg7
  set φ := QuadraticAlgebra.mapRingHom (Int.castRingHom (ZMod p)) (-2) 1
  have hw : (QuadraticAlgebra.omega : QuadraticAlgebra (ZMod p) ((Int.castRingHom (ZMod p)) (-2))
      ((Int.castRingHom (ZMod p)) 1)) ^ 2 = QuadraticAlgebra.omega - 2 := by
    rw [QuadraticAlgebra.omega_pow_two_eq_add]
    ext <;> simp [QuadraticAlgebra.re_one, QuadraticAlgebra.im_one, QuadraticAlgebra.re_ofNat,
      QuadraticAlgebra.im_ofNat]
  have hx : φ x0 = 2 - 3 * QuadraticAlgebra.omega := by
    ext
    · change ((2 : ℤ) : ZMod p) = _
      simp [QuadraticAlgebra.re_ofNat, QuadraticAlgebra.im_ofNat]
    · change ((-3 : ℤ) : ZMod p) = _
      simp [QuadraticAlgebra.re_ofNat, QuadraticAlgebra.im_ofNat]
  have hv := velu_affine_vanish hpk h7' hF _ hw
  have hmap : φ (Lg ((p - 1) / 2) x0) = 0 := by
    rw [show (p - 1) / 2 = k + 1 by omega, ← hx] at *
    rw [← hv]
    simp [Lg, map_sum, map_mul, map_pow, map_neg, map_natCast]
  set z := Lg ((p - 1) / 2) x0
  have hre : (p : ℤ) ∣ z.re := by
    have h := congrArg QuadraticAlgebra.re hmap
    have h' : ((z.re : ℤ) : ZMod p) = 0 := h
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h'
  have him : (p : ℤ) ∣ z.im := by
    have h := congrArg QuadraticAlgebra.im hmap
    have h' : ((z.im : ℤ) : ZMod p) = 0 := h
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h'
  obtain ⟨r, hr⟩ := hre
  obtain ⟨s, hs⟩ := him
  refine ⟨⟨r, s⟩, ?_⟩
  ext <;> simp [hr, hs]


end Velu

section BlockDivisibility

open Finset

private theorem block_ratio (n k : ℕ) :
    ((n + k + 1).choose (2 * k + 2) : ℤ) * ((2 * k + 1) * (2 * k + 2)) =
      ((n + k).choose (2 * k) : ℤ) * ((n + k + 1) * ((n : ℤ) - k)) := by
  rcases le_or_gt k n with hkn | hkn
  · have h1 := Nat.add_one_mul_choose_eq (n + k) (2 * k + 1)
    have h2 := Nat.choose_succ_right_eq (n + k) (2 * k)
    have h3 : n + k - 2 * k = n - k := by omega
    rw [h3] at h2
    have h1' : ((n + k + 1 : ℕ) : ℤ) * ((n + k).choose (2 * k + 1) : ℕ) =
        ((n + k + 1).choose (2 * k + 2) : ℕ) * ((2 * k + 2 : ℕ) : ℤ) := by
      exact_mod_cast h1
    have h2' : (((n + k).choose (2 * k + 1) : ℕ) : ℤ) * ((2 * k + 1 : ℕ) : ℤ) =
        ((n + k).choose (2 * k) : ℕ) * ((n - k : ℕ) : ℤ) := by
      exact_mod_cast h2
    rw [Nat.cast_sub hkn] at h2'
    push_cast at h1' h2' ⊢
    linear_combination (-(2 * (k : ℤ) + 1)) * h1' + ((n : ℤ) + k + 1) * h2'
  · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.choose_eq_zero_of_lt (by omega)]
    simp

private theorem block_prod (n k : ℕ) :
    ((n + k).choose (2 * k) : ℤ) * (-16) ^ k * ∏ j ∈ range k, ((2 * j + 1 : ℤ)) ^ 2 =
      ((2 * k).choose k : ℤ) * ∏ j ∈ range k, ((2 * j + 1 : ℤ) ^ 2 - (2 * n + 1) ^ 2) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hr := block_ratio n k
    have hc := Nat.succ_mul_centralBinom_succ k
    rw [Nat.centralBinom_eq_two_mul_choose, Nat.centralBinom_eq_two_mul_choose] at hc
    have hc' : ((k : ℤ) + 1) * ((2 * (k + 1)).choose (k + 1) : ℕ) =
        2 * (2 * k + 1) * ((2 * k).choose k : ℕ) := by exact_mod_cast hc
    rw [prod_range_succ, prod_range_succ]
    have e1 : n + (k + 1) = n + k + 1 := by ring
    have e2 : 2 * (k + 1) = 2 * k + 2 := by ring
    rw [e1, e2]
    rw [e2] at hc'
    apply mul_right_cancel₀ (b := ((2 * k + 1 : ℤ) * (2 * k + 2) * (k + 1))) (by positivity)
    linear_combination ((-16 : ℤ) ^ (k + 1) * (∏ j ∈ range k, ((2 * j + 1 : ℤ)) ^ 2) *
        (2 * k + 1) ^ 2 * (k + 1)) * hr +
      (((n : ℤ) + k + 1) * ((n : ℤ) - k) * (-16) * (2 * k + 1) ^ 2 * (k + 1)) * ih -
      ((∏ j ∈ range k, ((2 * j + 1 : ℤ) ^ 2 - (2 * n + 1) ^ 2)) *
        ((2 * k + 1 : ℤ) ^ 2 - (2 * n + 1) ^ 2) * (2 * k + 1) * (2 * k + 2)) * hc'

private theorem block_case_a (p n k : ℕ) (hp : p.Prime)
    (hN : (2 * (n : ZMod (p ^ 2)) + 1) ^ 2 = 0) (hk : ∀ j < k, ¬ p ∣ 2 * j + 1) :
    (((n + k).choose (2 * k) : ℕ) : ZMod (p ^ 2)) * (-16) ^ k = ((2 * k).choose k : ℕ) := by
  have h := congrArg (Int.cast : ℤ → ZMod (p ^ 2)) (block_prod n k)
  push_cast at h
  have hE : ∏ j ∈ range k, ((2 * (j : ZMod (p ^ 2)) + 1) ^ 2 - (2 * (n : ZMod (p ^ 2)) + 1) ^ 2)
      = ∏ j ∈ range k, (2 * (j : ZMod (p ^ 2)) + 1) ^ 2 := by
    refine prod_congr rfl fun j _ => ?_
    rw [hN, sub_zero]
  rw [hE] at h
  have hu : IsUnit (∏ j ∈ range k, (2 * (j : ZMod (p ^ 2)) + 1) ^ 2) := by
    rw [IsUnit.prod_iff]
    intro j hj
    apply IsUnit.pow
    have := (ZMod.isUnit_natCast_iff_not_dvd_pow (d := 2) (a := 2 * j + 1) hp
      (by norm_num)).2 (hk j (mem_range.1 hj))
    push_cast at this
    exact this
  exact hu.mul_right_cancel h

private theorem block_case_c (p n k i0 : ℕ) (hp : p.Prime) (hi0 : i0 < k) (hpi : 2 * i0 + 1 = p)
    (hn : 2 * n + 1 = 3 * p) (hk : ∀ j < k, j ≠ i0 → ¬ p ∣ 2 * j + 1) :
    (((n + k).choose (2 * k) : ℕ) : ZMod (p ^ 2)) * (-16) ^ k =
      -8 * ((2 * k).choose k : ℕ) := by
  have h := block_prod n k
  rw [← mul_prod_erase (range k) _ (mem_range.2 hi0),
    ← mul_prod_erase (range k) _ (mem_range.2 hi0)] at h
  have h1 : (2 * (i0 : ℤ) + 1) = p := by exact_mod_cast hpi
  have h2 : (2 * (n : ℤ) + 1) = 3 * p := by exact_mod_cast hn
  have hb : (2 * (i0 : ℤ) + 1) ^ 2 - (2 * (n : ℤ) + 1) ^ 2 = -8 * (p : ℤ) ^ 2 := by
    rw [h1, h2]; ring
  have ha : (2 * (i0 : ℤ) + 1) ^ 2 = (p : ℤ) ^ 2 := by rw [h1]
  rw [hb, ha] at h
  have hp0 : ((p : ℤ)) ^ 2 ≠ 0 := by
    have := hp.pos
    positivity
  have h' : ((n + k).choose (2 * k) : ℤ) * (-16) ^ k *
      ∏ j ∈ (range k).erase i0, ((2 * j + 1 : ℤ)) ^ 2 =
      ((2 * k).choose k : ℤ) * (-8) *
        ∏ j ∈ (range k).erase i0, ((2 * j + 1 : ℤ) ^ 2 - (2 * n + 1) ^ 2) := by
    apply mul_left_cancel₀ hp0
    linear_combination h
  have h'' := congrArg (Int.cast : ℤ → ZMod (p ^ 2)) h'
  push_cast at h''
  have hN : (2 * (n : ZMod (p ^ 2)) + 1) ^ 2 = 0 := by
    have : (2 * (n : ZMod (p ^ 2)) + 1) = ((3 * p : ℕ) : ZMod (p ^ 2)) := by
      rw [← hn]; push_cast; ring
    rw [this, ← Nat.cast_pow, show (3 * p) ^ 2 = 9 * p ^ 2 by ring, Nat.cast_mul,
      ZMod.natCast_self, mul_zero]
  have hE : ∏ j ∈ (range k).erase i0,
      ((2 * (j : ZMod (p ^ 2)) + 1) ^ 2 - (2 * (n : ZMod (p ^ 2)) + 1) ^ 2)
      = ∏ j ∈ (range k).erase i0, (2 * (j : ZMod (p ^ 2)) + 1) ^ 2 := by
    refine prod_congr rfl fun j _ => ?_
    rw [hN, sub_zero]
  rw [hE] at h''
  have hu : IsUnit (∏ j ∈ (range k).erase i0, (2 * (j : ZMod (p ^ 2)) + 1) ^ 2) := by
    rw [IsUnit.prod_iff]
    intro j hj
    rw [mem_erase, mem_range] at hj
    apply IsUnit.pow
    have := (ZMod.isUnit_natCast_iff_not_dvd_pow (d := 2) (a := 2 * j + 1) hp
      (by norm_num)).2 (hk j hj.2 hj.1)
    push_cast at this
    exact this
  have := hu.mul_right_cancel h''
  rw [this]; ring

private theorem block_cb_prod (a r : ℕ) :
    Nat.centralBinom (a + r) * ∏ i ∈ range r, (a + i + 1) ^ 2 =
      Nat.centralBinom a * ∏ i ∈ range (2 * r), (2 * a + i + 1) := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hc := Nat.succ_mul_centralBinom_succ (a + r)
    rw [show 2 * (r + 1) = 2 * r + 1 + 1 by ring, prod_range_succ, prod_range_succ,
      prod_range_succ, ← add_assoc]
    zify at hc ih ⊢
    linear_combination ((∏ i ∈ range r, ((a : ℤ) + i + 1) ^ 2) * ((a : ℤ) + r + 1)) * hc +
      ((2 * (a : ℤ) + 2 * r + 1) * (2 * a + 2 * r + 2)) * ih

/-- `∏_{i<r} (X + i + 1)^2`. -/
private noncomputable def block_G {R : Type*} [CommRing R] (r : ℕ) : Polynomial R :=
  ∏ i ∈ range r, (Polynomial.X + Polynomial.C ((i : R) + 1)) ^ 2

/-- `∏_{i<2r} (2X + i + 1)`. -/
private noncomputable def block_F {R : Type*} [CommRing R] (r : ℕ) : Polynomial R :=
  ∏ i ∈ range (2 * r), (2 * Polynomial.X + Polynomial.C ((i : R) + 1))

/-- For prime `p` and `r < p`, the first-order correction `e_r` in
`C(2(pq+r), pq+r) ≡ C(2pq, pq) (C(2r, r) + pq e_r) (mod p²)` (proved in `block_X`). -/
private noncomputable def block_e (p r : ℕ) : ZMod (p ^ 2) :=
  ((block_F r).derivative.eval 0 -
      ((2 * r).choose r : ZMod (p ^ 2)) * (block_G r).derivative.eval 0) *
    ((block_G r).eval 0)⁻¹

private theorem block_G_eval {R : Type*} [CommRing R] (r : ℕ) (t : R) :
    (block_G r).eval t = ∏ i ∈ range r, (t + i + 1) ^ 2 := by
  simp [block_G, Polynomial.eval_prod, add_assoc]

private theorem block_F_eval {R : Type*} [CommRing R] (r : ℕ) (t : R) :
    (block_F r).eval t = ∏ i ∈ range (2 * r), (2 * t + i + 1) := by
  simp [block_F, Polynomial.eval_prod, add_assoc]

private theorem block_X (p q r : ℕ) (hp : p.Prime) (hr : r < p) :
    (((2 * (p * q + r)).choose (p * q + r) : ℕ) : ZMod (p ^ 2)) =
      ((2 * (p * q)).choose (p * q) : ℕ) *
        (((2 * r).choose r : ℕ) + (p * q : ZMod (p ^ 2)) * block_e p r) := by
  set ε : ZMod (p ^ 2) := (p : ZMod (p ^ 2)) * (q : ZMod (p ^ 2)) with hεdef
  have hp2 : (p : ZMod (p ^ 2)) ^ 2 = 0 := by
    rw [← Nat.cast_pow, ZMod.natCast_self]
  have hε : ε ^ 2 = 0 := by rw [hεdef, mul_pow, hp2, zero_mul]
  have hmain := congrArg (Nat.cast : ℕ → ZMod (p ^ 2)) (block_cb_prod (p * q) r)
  have hzero := congrArg (Nat.cast : ℕ → ZMod (p ^ 2)) (block_cb_prod 0 r)
  simp only [Nat.centralBinom_eq_two_mul_choose] at hmain hzero
  push_cast at hmain hzero
  simp only [zero_add, Nat.choose_zero_right, Nat.cast_one, one_mul] at hzero
  have hGε := Polynomial.eval_add_of_sq_eq_zero (block_G (R := ZMod (p ^ 2)) r) 0 ε hε
  have hFε := Polynomial.eval_add_of_sq_eq_zero (block_F (R := ZMod (p ^ 2)) r) 0 ε hε
  rw [zero_add, block_G_eval] at hGε
  rw [zero_add, block_F_eval] at hFε
  set g0 := (block_G (R := ZMod (p ^ 2)) r).eval 0 with hg0
  set g1 := (block_G (R := ZMod (p ^ 2)) r).derivative.eval 0 with hg1
  set f0 := (block_F (R := ZMod (p ^ 2)) r).eval 0 with hf0
  set f1 := (block_F (R := ZMod (p ^ 2)) r).derivative.eval 0 with hf1
  have hg0' : g0 = ∏ i ∈ range r, ((i : ZMod (p ^ 2)) + 1) ^ 2 := by
    rw [hg0, block_G_eval]; simp
  have hf0' : f0 = ∏ i ∈ range (2 * r), ((i : ZMod (p ^ 2)) + 1) := by
    rw [hf0, block_F_eval]; simp
  have hcg : ((2 * r).choose r : ZMod (p ^ 2)) * g0 = f0 := by
    rw [hg0', hf0']; exact hzero
  have hX : ((2 * (p * q + r)).choose (p * q + r) : ZMod (p ^ 2)) * (g0 + g1 * ε) =
      ((2 * (p * q)).choose (p * q) : ZMod (p ^ 2)) * (f0 + f1 * ε) := by
    rw [← hGε, ← hFε, hεdef]; exact hmain
  have hu : IsUnit g0 := by
    rw [hg0', IsUnit.prod_iff]
    intro i hi
    apply IsUnit.pow
    have := (ZMod.isUnit_natCast_iff_not_dvd_pow (d := 2) (a := i + 1) hp
      (by norm_num)).2 (Nat.not_dvd_of_pos_of_lt (by omega) (by
        have := mem_range.1 hi; omega))
    push_cast at this
    exact this
  have hgw : g0 * g0⁻¹ = 1 := ZMod.mul_inv_of_unit g0 hu
  set w := g0⁻¹ with hw
  have he : block_e p r = (f1 - ((2 * r).choose r : ZMod (p ^ 2)) * g1) * w := rfl
  rw [he]
  have hinv : (g0 + g1 * ε) * (w - g1 * w ^ 2 * ε) = 1 := by
    linear_combination (1 - g1 * w * ε) * hgw - g1 ^ 2 * w ^ 2 * hε
  set c := ((2 * r).choose r : ZMod (p ^ 2))
  set X := ((2 * (p * q + r)).choose (p * q + r) : ZMod (p ^ 2))
  set Cq := ((2 * (p * q)).choose (p * q) : ZMod (p ^ 2))
  change X = Cq * (c + ε * ((f1 - c * g1) * w))
  have : X = Cq * (f0 + f1 * ε) * (w - g1 * w ^ 2 * ε) := by
    rw [← hX]; linear_combination (-X) * hinv
  rw [this]
  linear_combination Cq * (c - c * g1 * w * ε) * hgw + Cq * (-w + g1 * w ^ 2 * ε) * hcg -
    Cq * f1 * g1 * w ^ 2 * hε

private theorem block_dvd_iff (p : ℕ) (x : ℤ) : (p : ℤ) ^ 2 ∣ x ↔ (x : ZMod (p ^ 2)) = 0 := by
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; rfl

private theorem block_block_formula (p q : ℕ) (hp : p.Prime) (m : ℕ) (hm : m < p) :
    ∑ r ∈ range (m + 1), (((2 * (p * q + r)).choose (p * q + r) : ℕ) : ZMod (p ^ 2)) ^ 3 =
      (((2 * (p * q)).choose (p * q) : ℕ) : ZMod (p ^ 2)) ^ 3 *
        (∑ r ∈ range (m + 1), (((2 * r).choose r : ℕ) : ZMod (p ^ 2)) ^ 3 +
          3 * ((p : ZMod (p ^ 2)) * q) *
            ∑ r ∈ range (m + 1), (((2 * r).choose r : ℕ) : ZMod (p ^ 2)) ^ 2 * block_e p r) := by
  have hp2 : (p : ZMod (p ^ 2)) ^ 2 = 0 := by
    rw [← Nat.cast_pow, ZMod.natCast_self]
  have hε : ((p : ZMod (p ^ 2)) * q) ^ 2 = 0 := by rw [mul_pow, hp2, zero_mul]
  rw [mul_sum, ← sum_add_distrib, mul_sum]
  refine sum_congr rfl fun r hr => ?_
  rw [block_X p q r hp (by have := mem_range.1 hr; omega)]
  linear_combination (((2 * (p * q)).choose (p * q) : ℕ) : ZMod (p ^ 2)) ^ 3 *
    (3 * (((2 * r).choose r : ℕ) : ZMod (p ^ 2)) * block_e p r ^ 2 +
      ((p : ZMod (p ^ 2)) * q) * block_e p r ^ 3) * hε

private theorem block_dvd (p : ℕ) (hp : p.Prime) (h5 : 5 ≤ p)
    (hm : (p : ℤ) ^ 2 ∣ Cl ((p - 1) / 2)) (hpm : (p : ℤ) ^ 2 ∣ Cl (p + (p - 1) / 2))
    (q : ℕ) (hq : q ≤ (p - 1) / 2) :
    (p : ℤ) ^ 2 ∣ ∑ r ∈ range ((p - 1) / 2 + 1),
      (((2 * (p * q + r)).choose (p * q + r) : ℕ) : ℤ) ^ 3 := by
  have _hq := hq
  set m := (p - 1) / 2 with hmdef
  have hpodd : p = 2 * m + 1 := by
    obtain ⟨t, ht⟩ := hp.odd_of_ne_two (by omega)
    omega
  have hp2 : (p : ZMod (p ^ 2)) ^ 2 = 0 := by
    rw [← Nat.cast_pow, ZMod.natCast_self]
  set S0 := ∑ r ∈ range (m + 1), (((2 * r).choose r : ℕ) : ZMod (p ^ 2)) ^ 3 with hS0
  set T := ∑ r ∈ range (m + 1), (((2 * r).choose r : ℕ) : ZMod (p ^ 2)) ^ 2 * block_e p r
    with hT
  -- Step A: `Cl m ≡ S0`.
  have hA : ((Cl m : ℤ) : ZMod (p ^ 2)) = S0 := by
    unfold Cl
    push_cast
    refine sum_congr rfl fun k hk => ?_
    have hk' := mem_range.1 hk
    have hN : (2 * (m : ZMod (p ^ 2)) + 1) ^ 2 = 0 := by
      have : (2 * (m : ZMod (p ^ 2)) + 1) = (p : ZMod (p ^ 2)) := by
        rw [hpodd]; push_cast; ring
      rw [this, hp2]
    have ha := block_case_a p m k hp hN (fun j hj => Nat.not_dvd_of_pos_of_lt (by omega)
      (by omega))
    linear_combination (((2 * k).choose k : ℕ) : ZMod (p ^ 2)) ^ 2 * ha
  have hS0z : S0 = 0 := by rw [← hA]; exact (block_dvd_iff p _).1 hm
  -- Step C: `Cl (p + m) ≡ S0 - 8 C(2p,p)^3 (S0 + 3 p T)`.
  have hC : ((Cl (p + m) : ℤ) : ZMod (p ^ 2)) =
      S0 - 8 * ∑ r ∈ range (m + 1),
        (((2 * (p * 1 + r)).choose (p * 1 + r) : ℕ) : ZMod (p ^ 2)) ^ 3 := by
    unfold Cl
    push_cast
    have hN : (2 * ((p + m : ℕ) : ZMod (p ^ 2)) + 1) ^ 2 = 0 := by
      have : (2 * ((p + m : ℕ) : ZMod (p ^ 2)) + 1) = 3 * (p : ZMod (p ^ 2)) := by
        rw [hpodd]; push_cast; ring
      rw [this, mul_pow, hp2, mul_zero]
    rw [← sum_range_add_sum_Ico _ (show m + 1 ≤ p + m + 1 by omega),
      ← sum_Ico_consecutive _ (show m + 1 ≤ p by omega) (show p ≤ p + m + 1 by omega),
      sum_Ico_eq_sum_range _ p, show p + m + 1 - p = m + 1 by omega]
    have h1 : ∑ k ∈ range (m + 1), ((((p + m) + k).choose (2 * k) : ℕ) : ZMod (p ^ 2)) *
        (((2 * k).choose k : ℕ) : ZMod (p ^ 2)) ^ 2 * (-16) ^ k = S0 := by
      refine sum_congr rfl fun k hk => ?_
      have hk' := mem_range.1 hk
      have ha := block_case_a p (p + m) k hp (by exact_mod_cast hN)
        (fun j hj => Nat.not_dvd_of_pos_of_lt (by omega) (by omega))
      linear_combination (((2 * k).choose k : ℕ) : ZMod (p ^ 2)) ^ 2 * ha
    have h2 : ∑ k ∈ Ico (m + 1) p, ((((p + m) + k).choose (2 * k) : ℕ) : ZMod (p ^ 2)) *
        (((2 * k).choose k : ℕ) : ZMod (p ^ 2)) ^ 2 * (-16) ^ k = 0 := by
      refine sum_eq_zero fun k hk => ?_
      have hk' := mem_Ico.1 hk
      have hd : p ∣ (2 * k).choose k := hp.dvd_choose (by omega) (by omega) (by omega)
      obtain ⟨t, ht⟩ := hd
      rw [ht]; push_cast
      linear_combination (((p + m + k).choose (2 * k) : ℕ) : ZMod (p ^ 2)) * (t : ZMod (p ^ 2)) ^ 2
        * (-16) ^ k * hp2
    have h3 : ∑ r ∈ range (m + 1), ((((p + m) + (p + r)).choose (2 * (p + r)) : ℕ) :
        ZMod (p ^ 2)) * (((2 * (p + r)).choose (p + r) : ℕ) : ZMod (p ^ 2)) ^ 2 *
          (-16) ^ (p + r) =
        -8 * ∑ r ∈ range (m + 1),
          (((2 * (p * 1 + r)).choose (p * 1 + r) : ℕ) : ZMod (p ^ 2)) ^ 3 := by
      rw [mul_sum]
      refine sum_congr rfl fun r hr => ?_
      have hr' := mem_range.1 hr
      have hc := block_case_c p (p + m) (p + r) m hp (by omega) (by omega) (by omega)
        (fun j hj hjm hdvd => by
          obtain ⟨t, ht⟩ := hdvd
          rcases t with _ | _ | _ | t
          · omega
          · omega
          · omega
          · have h3p : p * 3 ≤ p * (t + 1 + 1 + 1) := Nat.mul_le_mul_left p (by omega)
            generalize p * (t + 1 + 1 + 1) = y at ht h3p
            omega)
      rw [mul_one]
      linear_combination (((2 * (p + r)).choose (p + r) : ℕ) : ZMod (p ^ 2)) ^ 2 * hc
    rw [h1, h2, h3]
    ring
  have hpT : (p : ZMod (p ^ 2)) * T = 0 := by
    have hCz : ((Cl (p + m) : ℤ) : ZMod (p ^ 2)) = 0 := (block_dvd_iff p _).1 hpm
    rw [hC, block_block_formula p 1 hp m (by omega), ← hS0, ← hT, hS0z] at hCz
    simp only [mul_one] at hCz
    have h24 : IsUnit (24 * (((2 * p).choose p : ℕ) : ZMod (p ^ 2)) ^ 3) := by
      apply IsUnit.mul
      · have h := (ZMod.isUnit_natCast_iff_not_dvd_pow (d := 2) (a := 24) hp
          (by norm_num)).2 (by
            intro hd
            have h83 : p ∣ 2 ^ 3 * 3 := by norm_num; exact hd
            rcases (Nat.Prime.dvd_mul hp).1 h83 with h | h
            · have := Nat.le_of_dvd (by norm_num) (hp.dvd_of_dvd_pow h); omega
            · have := Nat.le_of_dvd (by norm_num) h; omega)
        exact_mod_cast h
      · apply IsUnit.pow
        apply (ZMod.isUnit_natCast_iff_not_dvd_pow (d := 2) hp (by norm_num)).2
        intro hd
        have := Fact.mk hp
        have hl := Choose.choose_modEq_choose_mod_mul_choose_div_nat (p := p) (n := 2 * p)
          (k := p)
        have e1 : 2 * p % p = 0 := by simp
        have e2 : 2 * p / p = 2 := Nat.mul_div_cancel _ hp.pos
        rw [e1, Nat.mod_self, e2, Nat.div_self hp.pos] at hl
        norm_num at hl
        unfold Nat.ModEq at hl
        rw [Nat.mod_eq_zero_of_dvd hd, Nat.mod_eq_of_lt (by omega : 2 < p)] at hl
        omega
    have : 24 * (((2 * p).choose p : ℕ) : ZMod (p ^ 2)) ^ 3 * ((p : ZMod (p ^ 2)) * T) = 0 := by
      push_cast at hCz
      linear_combination -hCz
    exact (h24.mul_right_eq_zero).1 this
  -- Step E: the block.
  rw [block_dvd_iff]
  push_cast
  rw [block_block_formula p q hp m (by omega), ← hS0, ← hT, hS0z]
  linear_combination (((2 * (p * q)).choose (p * q) : ℕ) : ZMod (p ^ 2)) ^ 3 * 3 *
    (q : ZMod (p ^ 2)) * hpT


end BlockDivisibility

section CubeSumComparison

open Finset

private theorem compare_choose_step (n k : ℕ) :
    (n + k + 1).choose (2 * k + 2) * ((2 * k + 1) * (2 * k + 2)) =
      (n + k).choose (2 * k) * ((n + k + 1) * (n - k)) := by
  have h1 := Nat.add_one_mul_choose_eq (n + k) (2 * k + 1)
  have h2 := Nat.choose_succ_right_eq (n + k) (2 * k)
  have h3 : n + k - 2 * k = n - k := by omega
  rw [h3] at h2
  calc (n + k + 1).choose (2 * k + 2) * ((2 * k + 1) * (2 * k + 2))
      = ((n + k + 1).choose (2 * k + 1 + 1) * (2 * k + 1 + 1)) * (2 * k + 1) := by ring
    _ = (n + k + 1) * ((n + k).choose (2 * k + 1) * (2 * k + 1)) := by rw [← h1]; ring
    _ = (n + k).choose (2 * k) * ((n + k + 1) * (n - k)) := by rw [h2]; ring

private theorem compare_int_step (n k : ℕ) (hk : k < n) :
    (((n + (k + 1)).choose (2 * (k + 1)) : ℕ) : ℤ) * (-16) ^ (k + 1) *
        ((2 * k + 1) * (2 * k + 2)) =
      4 * ((((n + k).choose (2 * k) : ℕ) : ℤ) * (-16) ^ k) *
        ((2 * k + 1) ^ 2 - (2 * n + 1) ^ 2) := by
  have h := compare_choose_step n k
  have e1 : n + (k + 1) = n + k + 1 := by ring
  have e2 : 2 * (k + 1) = 2 * k + 2 := by ring
  rw [e1, e2]
  have h' : (((n + k + 1).choose (2 * k + 2) : ℕ) : ℤ) * ((2 * k + 1) * (2 * k + 2)) =
      (((n + k).choose (2 * k) : ℕ) : ℤ) * ((n + k + 1) * ((n : ℤ) - k)) := by
    have := congrArg (fun x : ℕ => (x : ℤ)) h
    push_cast [Nat.cast_sub hk.le] at this
    linear_combination this
  rw [pow_succ]
  linear_combination (-16 : ℤ) ^ k * (-16) * h'

private theorem compare_key (n : ℕ) (g f : ℕ → ℤ)
    (hgf : ∀ j : ℕ, ((2 * j + 1 : ℤ) ^ 2 - (2 * n + 1 : ℤ) ^ 2) * g j = (2 * j + 1 : ℤ) ^ 2 * f j) :
    ∀ k ≤ n, (((n + k).choose (2 * k) : ℕ) : ℤ) * (-16) ^ k * ∏ j ∈ range k, g j =
      (((2 * k).choose k : ℕ) : ℤ) * ∏ j ∈ range k, f j := by
  intro k
  induction k with
  | zero => intro _; simp
  | succ k ih =>
    intro hk
    have ih' := ih (by omega)
    have hs := compare_int_step n k (by omega)
    have hc : ((k : ℤ) + 1) * (((2 * (k + 1)).choose (k + 1) : ℕ) : ℤ) =
        2 * (2 * k + 1) * (((2 * k).choose k : ℕ) : ℤ) := by
      have := Nat.succ_mul_centralBinom_succ k
      rw [Nat.centralBinom_eq_two_mul_choose, Nat.centralBinom_eq_two_mul_choose] at this
      exact_mod_cast this
    have hX : ((2 * k + 1 : ℤ) * (2 * k + 2)) ≠ 0 := by positivity
    apply mul_right_cancel₀ hX
    rw [prod_range_succ, prod_range_succ]
    have hg := hgf k
    linear_combination (g k * ∏ j ∈ range k, g j) * hs +
      (4 * ((((n + k).choose (2 * k) : ℕ) : ℤ) * (-16) ^ k) * ∏ j ∈ range k, g j) * hg +
      (4 * (2 * k + 1 : ℤ) ^ 2 * f k) * ih' -
      (2 * (2 * k + 1 : ℤ) * f k * ∏ j ∈ range k, f j) * hc


/-- `t²` when `2j+1 = p t`, else `(2j+1)²`. -/
private def compare_g (p j : ℕ) : ℤ :=
  if p ∣ 2 * j + 1 then (((2 * j + 1) / p : ℕ) : ℤ) ^ 2 else ((2 * j + 1 : ℕ) : ℤ) ^ 2

/-- `t² - p²` when `2j+1 = p t`, else `(2j+1)² - p⁴`. -/
private def compare_f (p j : ℕ) : ℤ :=
  if p ∣ 2 * j + 1 then (((2 * j + 1) / p : ℕ) : ℤ) ^ 2 - (p : ℤ) ^ 2
  else ((2 * j + 1 : ℕ) : ℤ) ^ 2 - (p : ℤ) ^ 4

private theorem compare_gf (p j : ℕ) (hp : 0 < p) :
    ((2 * j + 1 : ℤ) ^ 2 - ((p : ℤ) ^ 2) ^ 2) * compare_g p j = (2 * j + 1 :
      ℤ) ^ 2 * compare_f p j := by
  unfold compare_g compare_f
  split_ifs with h
  · obtain ⟨t, ht⟩ := h
    rw [ht, Nat.mul_div_cancel_left t hp]
    have : (2 * j + 1 : ℤ) = p * t := by exact_mod_cast ht
    rw [this]; ring
  · push_cast; ring

private theorem compare_f_eq (p j : ℕ) :
    compare_f p j = compare_g p j - if p ∣ 2 * j + 1 then (p : ℤ) ^ 2 else (p : ℤ) ^ 4 := by
  unfold compare_g compare_f
  split_ifs <;> ring

/-- The correction sum `D_k = ∑_{j<k, p ∣ 2j+1} (t_j²)⁻¹` in `ZMod (p⁴)`. -/
private def compare_D (p k : ℕ) : ZMod (p ^ 4) :=
  ∑ j ∈ range k, if p ∣ 2 * j + 1 then ((compare_g p j : ℤ) : ZMod (p ^ 4))⁻¹ else 0

private theorem compare_p4 (p : ℕ) : (p : ZMod (p ^ 4)) ^ 4 = 0 := by
  rw [← Nat.cast_pow]; exact ZMod.natCast_self _

private theorem compare_unit_nat (p x : ℕ) (hp : p.Prime) (hx : ¬ p ∣ x) :
    IsUnit ((x : ZMod (p ^ 4)) ^ 2) := by
  rw [← Nat.cast_pow, ZMod.isUnit_iff_coprime]
  exact Nat.Coprime.pow 2 4 (Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd hp).mpr hx))

private theorem compare_unit (p j : ℕ) (hp : p.Prime) (hj : 2 * j + 1 < p ^ 2) :
    IsUnit ((compare_g p j : ℤ) : ZMod (p ^ 4)) := by
  unfold compare_g
  split_ifs with h
  · have hlt : (2 * j + 1) / p < p := by
      rw [Nat.div_lt_iff_lt_mul hp.pos]; nlinarith
    have hpos : 0 < (2 * j + 1) / p := Nat.div_pos (Nat.le_of_dvd (by omega) h) hp.pos
    have hnd : ¬ p ∣ (2 * j + 1) / p := fun hd => absurd (Nat.le_of_dvd hpos hd) (by omega)
    rw [Int.cast_pow, Int.cast_natCast]
    exact compare_unit_nat p _ hp hnd
  · rw [Int.cast_pow, Int.cast_natCast]
    exact compare_unit_nat p _ hp h

private theorem compare_prod_one_sub {R : Type*} [CommRing R] (P : R) (hP : P ^ 4 = 0) (x : ℕ → R)
    (k : ℕ) :
    ∏ j ∈ range k, (1 - P ^ 2 * x j) = 1 - P ^ 2 * ∑ j ∈ range k, x j := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [prod_range_succ, sum_range_succ, ih]
    linear_combination (∑ j ∈ range k, x j) * x k * hP


private theorem compare_term (p M : ℕ) (hp : p.Prime) (hM : 2 * M + 1 = p ^ 2) (k : ℕ)
    (hk : k ≤ M) :
    (((M + k).choose (2 * k) : ℕ) : ZMod (p ^ 4)) * (-16) ^ k =
      (((2 * k).choose k : ℕ) : ZMod (p ^ 4)) * (1 - (p : ZMod (p ^ 4)) ^ 2 * compare_D p k) := by
  have hMz : (2 * (M : ℤ) + 1) = (p : ℤ) ^ 2 := by exact_mod_cast hM
  have hgf : ∀ j : ℕ, ((2 * j + 1 : ℤ) ^ 2 - (2 * M + 1 : ℤ) ^ 2) * compare_g p j =
      (2 * j + 1 : ℤ) ^ 2 * compare_f p j := by
    intro j; rw [hMz]; exact compare_gf p j hp.pos
  have hkey := compare_key M (compare_g p) (compare_f p) hgf k hk
  have hc := congrArg (Int.cast : ℤ → ZMod (p ^ 4)) hkey
  push_cast at hc
  have h4 := compare_p4 p
  have hf : ∀ j ∈ range k, ((compare_f p j : ℤ) : ZMod (p ^ 4)) =
      ((compare_g p j : ℤ) : ZMod (p ^ 4)) * (1 - (p : ZMod (p ^ 4)) ^ 2 *
        (if p ∣ 2 * j + 1 then ((compare_g p j : ℤ) : ZMod (p ^ 4))⁻¹ else 0)) := by
    intro j hj
    have hj' : 2 * j + 1 < p ^ 2 := by rw [mem_range] at hj; omega
    have hinv := ZMod.mul_inv_of_unit _ (compare_unit p j hp hj')
    rw [compare_f_eq]
    split_ifs with h
    · push_cast; linear_combination (p : ZMod (p ^ 4)) ^ 2 * hinv
    · push_cast; linear_combination (-1 : ZMod (p ^ 4)) * h4
  rw [prod_congr rfl hf, prod_mul_distrib, compare_prod_one_sub _ h4] at hc
  have hu : IsUnit (∏ j ∈ range k, ((compare_g p j : ℤ) : ZMod (p ^ 4))) := by
    refine Finset.prod_induction _ IsUnit (fun a b ha hb => ha.mul hb) isUnit_one ?_
    intro j hj
    rw [mem_range] at hj
    exact compare_unit p j hp (by omega)
  unfold compare_D
  refine (hu.mul_left_inj).mp ?_
  rw [hc]; ring


private theorem compare_D_block (p q r : ℕ)
    (hr : 2 * r < p) : compare_D p (p * q + r) = compare_D p (p * q) := by
  unfold compare_D
  rw [sum_range_add, add_eq_left]
  refine sum_eq_zero fun i hi => ?_
  rw [mem_range] at hi
  rw [ite_eq_right_iff]
  intro hd
  exfalso
  have he : 2 * (p * q + i) + 1 = p * (2 * q) + (2 * i + 1) := by ring
  rw [he] at hd
  have h2 : p ∣ 2 * i + 1 := (Nat.dvd_add_right (dvd_mul_right p _)).mp hd
  have := Nat.le_of_dvd (by omega) h2
  omega

private theorem compare_cdvd (p k : ℕ) (hp : p.Prime) (hk : p ≤ 2 * (k % p)) :
    (p : ℤ) ∣ (((2 * k).choose k : ℕ) : ℤ) := by
  have := Fact.mk hp
  have hlt : k % p < p := Nat.mod_lt _ hp.pos
  have e : 2 * k = (2 * (k / p) + 1) * p + (2 * (k % p) - p) := by
    have h1 := Nat.div_add_mod k p
    zify [hk] at h1 ⊢
    linear_combination (-2 : ℤ) * h1
  have h2k : (2 * k) % p = 2 * (k % p) - p := by
    rw [e]; exact Nat.mul_add_mod_of_lt (by omega)
  have h := Choose.choose_modEq_choose_mod_mul_choose_div (n := 2 * k) (k := k) (p := p)
  rw [h2k, Nat.choose_eq_zero_of_lt (show 2 * (k % p) - p < k % p by omega), Nat.cast_zero,
    zero_mul] at h
  simpa using (Int.ModEq.dvd h.symm)


private theorem compare_sum_mul {R : Type*} [AddCommMonoid R] (b a : ℕ) (F : ℕ → R) :
    ∑ k ∈ range (b * a), F k = ∑ q ∈ range a, ∑ r ∈ range b, F (b * q + r) := by
  induction a with
  | zero => simp
  | succ a ih => rw [Nat.mul_succ, sum_range_add, ih, sum_range_succ]

/-- Mod `p⁴` comparison of the Clausen sum at `M = (p²-1)/2` with `a(M)`, given block
divisibility. -/
private theorem cl_modeq_cbs (p : ℕ) (hp : p.Prime) (h5 : 5 ≤ p)
    (hblock : ∀ q ≤ (p - 1) / 2, (p : ℤ) ^ 2 ∣ ∑ r ∈ range ((p - 1) / 2 + 1),
      (((2 * (p * q + r)).choose (p * q + r) : ℕ) : ℤ) ^ 3) :
    (p : ℤ) ^ 4 ∣ Cl ((p ^ 2 - 1) / 2) - (centralBinomialCubeSum ((p ^ 2 - 1) / 2) : ℤ) := by
  obtain ⟨m, hpm⟩ : ∃ m, p = 2 * m + 1 := by
    rcases hp.eq_two_or_odd' with h | ⟨m, hm⟩
    · omega
    · exact ⟨m, hm⟩
  have hm : (p - 1) / 2 = m := by omega
  obtain ⟨M, hMdef⟩ : ∃ M, M = p * m + m := ⟨_, rfl⟩
  have hM : (p ^ 2 - 1) / 2 = M := by
    have : p ^ 2 = 2 * M + 1 := by rw [hMdef, hpm]; ring
    omega
  have hM2 : 2 * M + 1 = p ^ 2 := by rw [hMdef, hpm]; ring
  rw [hm] at hblock
  rw [hM]
  set R := ZMod (p ^ 4)
  have h4 := compare_p4 p
  suffices key : ((Cl M - (centralBinomialCubeSum M : ℤ) : ℤ) : R) = 0 by
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ (p ^ 4)).mp key
    exact_mod_cast this
  unfold Cl centralBinomialCubeSum
  push_cast
  rw [← sum_sub_distrib]
  have hterm : ∀ k ∈ range (M + 1),
      (((M + k).choose (2 * k) : ℕ) : R) * (((2 * k).choose k : ℕ) : R) ^ 2 * (-16) ^ k -
        (((2 * k).choose k : ℕ) : R) ^ 3 =
      -((p : R) ^ 2 * (((2 * k).choose k : ℕ) : R) ^ 3 * compare_D p k) := by
    intro k hk
    rw [mem_range] at hk
    have := compare_term p M hp hM2 k (by omega)
    linear_combination (((2 * k).choose k : ℕ) : R) ^ 2 * this
  rw [sum_congr rfl hterm, sum_neg_distrib, neg_eq_zero]
  let G : ℕ → R := fun k => if k % p ≤ m then
    (p : R) ^ 2 * (((2 * k).choose k : ℕ) : R) ^ 3 * compare_D p (p * (k / p)) else 0
  have hA : ∑ k ∈ range (M + 1), (p : R) ^ 2 * (((2 * k).choose k : ℕ) : R) ^ 3 * compare_D p k =
      ∑ k ∈ range (M + 1), G k := by
    refine sum_congr rfl fun k _ => ?_
    by_cases h : k % p ≤ m
    · have hD : compare_D p k = compare_D p (p * (k / p)) := by
        have := compare_D_block p (k / p) (k % p) (by omega)
        rwa [Nat.div_add_mod] at this
      simp only [G, h, ↓reduceIte, hD]
    · obtain ⟨w, hw⟩ := compare_cdvd p k hp (by omega)
      have hc : (((2 * k).choose k : ℕ) : R) = (p : R) * (w : R) := by
        have := congrArg (Int.cast : ℤ → R) hw
        push_cast at this
        exact this
      simp only [G, h, ↓reduceIte, hc]
      linear_combination ((p : R) * (w : R) ^ 3 * compare_D p k) * h4
  have hB : ∑ k ∈ range (M + 1), G k = ∑ k ∈ range (p * (m + 1)), G k := by
    rw [show p * (m + 1) = M + 1 + m by rw [hMdef, hpm]; ring, sum_range_add G (M + 1) m,
      left_eq_add]
    refine sum_eq_zero fun i hi => ?_
    rw [mem_range] at hi
    have hmod : (M + 1 + i) % p = m + 1 + i := by
      rw [show M + 1 + i = m * p + (m + 1 + i) by rw [hMdef]; ring]
      exact Nat.mul_add_mod_of_lt (by omega)
    have hn : ¬ ((M + 1 + i) % p ≤ m) := by rw [hmod]; omega
    simp only [G, hn, ↓reduceIte]
  rw [hA, hB, compare_sum_mul p (m + 1) G]
  refine sum_eq_zero fun q hq => ?_
  rw [mem_range] at hq
  have hsplit := sum_range_add (fun r => G (p * q + r)) (m + 1) m
  rw [show m + 1 + m = p by omega] at hsplit
  rw [hsplit]
  have htail : ∑ i ∈ range m, G (p * q + (m + 1 + i)) = 0 := by
    refine sum_eq_zero fun i hi => ?_
    rw [mem_range] at hi
    have hmod : (p * q + (m + 1 + i)) % p = m + 1 + i := by
      rw [Nat.mul_add_mod]; exact Nat.mod_eq_of_lt (by omega)
    have hn : ¬ ((p * q + (m + 1 + i)) % p ≤ m) := by rw [hmod]; omega
    simp only [G, hn, ↓reduceIte]
  have hhead : ∑ r ∈ range (m + 1), G (p * q + r) =
      ((p : R) ^ 2 * compare_D p (p * q)) *
        ∑ r ∈ range (m + 1), (((2 * (p * q + r)).choose (p * q + r) : ℕ) : R) ^ 3 := by
    rw [mul_sum]
    refine sum_congr rfl fun r hr => ?_
    rw [mem_range] at hr
    have hmod : (p * q + r) % p = r := by
      rw [Nat.mul_add_mod]; exact Nat.mod_eq_of_lt (by omega)
    have hdiv : (p * q + r) / p = q := by
      rw [Nat.mul_add_div hp.pos, Nat.div_eq_of_lt (by omega), add_zero]
    have hle : (p * q + r) % p ≤ m := by rw [hmod]; omega
    simp only [G, hle, ↓reduceIte, hdiv]
    ring
  obtain ⟨w, hw⟩ := hblock q (by omega)
  have hw' : ∑ r ∈ range (m + 1), (((2 * (p * q + r)).choose (p * q + r) : ℕ) : R) ^ 3 =
      (p : R) ^ 2 * (w : R) := by
    have := congrArg (Int.cast : ℤ → R) hw
    push_cast at this
    exact this
  rw [htail, hhead, hw', add_zero]
  linear_combination (compare_D p (p * q) * (w : R)) * h4


end CubeSumComparison

section CoefficientSteps

open Finset Polynomial

section E1
variable {R : Type*} [CommRing R]

private theorem coeff_natCast_ne_zero [CharZero R] (n : ℕ)
    (hn : n ≠ 0) : (n : FractionRing R) ≠ 0 := by
  rw [← map_natCast (algebraMap R (FractionRing R))]
  exact (map_ne_zero_iff _ (IsFractionRing.injective R (FractionRing R))).2
    (Nat.cast_ne_zero.2 hn)

private theorem coeff_dvd_of_coprime (p : ℕ) (hp : p.Prime) (k u : ℕ) (hu : ¬ p ∣ u) (r : R)
    (h : (p : R) ^ k ∣ (u : R) * r) : (p : R) ^ k ∣ r := by
  have hcop : Nat.Coprime (p ^ k) u :=
    Nat.Coprime.pow_left k ((Nat.Prime.coprime_iff_not_dvd hp).2 hu)
  obtain ⟨α, β, hab⟩ := Nat.isCoprime_iff_coprime.2 hcop
  have h1 : (α : R) * (p : R) ^ k + (β : R) * (u : R) = 1 := by
    have := congrArg (Int.cast : ℤ → R) hab
    push_cast at this
    exact this
  have : r = (α : R) * (p : R) ^ k * r + (β : R) * ((u : R) * r) := by
    linear_combination (-r) * h1
  rw [this]
  exact dvd_add (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) (dvd_mul_of_dvd_right h _)

/-- `y ∈ K` is `p`-integral and divisible by `p^k`. -/
private def coeff_PI (p k : ℕ) (y : FractionRing R) : Prop :=
  ∃ r : R, ∃ u : ℕ, ¬ p ∣ u ∧ (p : R) ^ k ∣ r ∧ y * (u : FractionRing R) = algebraMap R _ r

private theorem coeff_PI_zero {p : ℕ} (k : ℕ) (hp : p.Prime) : coeff_PI p k (0 : FractionRing R) :=
  ⟨0, 1, hp.not_dvd_one, dvd_zero _, by simp⟩

private theorem coeff_PI_add {p k : ℕ} (hp : p.Prime) {y y' : FractionRing R} (h : coeff_PI p k y)
    (h' : coeff_PI p k y') : coeff_PI p k (y + y') := by
  obtain ⟨r, u, hu, hr, hy⟩ := h
  obtain ⟨r', u', hu', hr', hy'⟩ := h'
  refine ⟨r * u' + r' * u, u * u', ?_,
    dvd_add (dvd_mul_of_dvd_left hr _) (dvd_mul_of_dvd_left hr' _), ?_⟩
  · intro hd
    rcases (Nat.Prime.dvd_mul hp).1 hd with h | h <;> contradiction
  · simp only [Nat.cast_mul, map_add, map_mul, map_natCast]
    rw [← hy, ← hy']
    ring

private theorem coeff_PI_neg {p k : ℕ} {y : FractionRing R}
    (h : coeff_PI p k y) : coeff_PI p k (-y) := by
  obtain ⟨r, u, hu, hr, hy⟩ := h
  exact ⟨-r, u, hu, (dvd_neg).2 hr, by rw [neg_mul, hy, map_neg]⟩

private theorem coeff_PI_sum {p k : ℕ} (hp : p.Prime) {ι : Type*} (s : Finset ι)
    (f : ι → FractionRing R) (h : ∀ i ∈ s, coeff_PI p k (f i)) : coeff_PI p k (∑ i ∈ s, f i) :=
  Finset.sum_induction f (coeff_PI p k) (fun _ _ => coeff_PI_add hp) (coeff_PI_zero k hp) h

private theorem coeff_PI_mono {p k l : ℕ} (hl : l ≤ k) {y : FractionRing R} (h : coeff_PI p k y) :
    coeff_PI p l y := by
  obtain ⟨r, u, hu, hr, hy⟩ := h
  exact ⟨r, u, hu, (pow_dvd_pow _ hl).trans hr, hy⟩

private theorem coeff_PI_alg {p k : ℕ} (hp : p.Prime) {r : R}
    (h : coeff_PI p k (algebraMap R (FractionRing R) r)) : (p : R) ^ k ∣ r := by
  obtain ⟨r', u, hu, hr', hy⟩ := h
  have : (u : R) * r = r' := by
    apply IsFractionRing.injective R (FractionRing R)
    rw [map_mul, map_natCast, mul_comm, hy]
  exact coeff_dvd_of_coprime p hp k u hu r (this ▸ hr')

private theorem coeff_PI_term [IsDomain R] [CharZero R] {p : ℕ} (hp : p.Prime) (e d v d' : ℕ)
    (hd : d = p ^ v * d')
    (hd' : ¬ p ∣ d') (hv : v ≤ e) (c : R) (hc : (p : R) ^ e ∣ c) :
    coeff_PI p (e - v) (algebraMap R (FractionRing R) c / (d : FractionRing R)) := by
  obtain ⟨c', rfl⟩ := hc
  obtain ⟨t, rfl⟩ : ∃ t, e = v + t := ⟨e - v, by omega⟩
  rw [Nat.add_sub_cancel_left]
  refine ⟨(p : R) ^ t * c', d', hd', dvd_mul_right _ _, ?_⟩
  have hp0 : (p : FractionRing R) ≠ 0 := coeff_natCast_ne_zero p hp.ne_zero
  have hd'0 : (d' : FractionRing R) ≠ 0 :=
    coeff_natCast_ne_zero d' (by rintro rfl; exact hd' (dvd_zero p))
  rw [hd, div_mul_eq_mul_div, div_eq_iff (by push_cast; exact mul_ne_zero (pow_ne_zero _ hp0) hd'0)]
  simp only [map_mul, map_pow, map_natCast]
  push_cast
  ring

private theorem coeff_PI_mul_p {p k : ℕ} {y : FractionRing R} (h : coeff_PI p k y) :
    coeff_PI p (k + 1) ((p : FractionRing R) * y) := by
  obtain ⟨r, u, hu, hr, hy⟩ := h
  exact ⟨p * r, u, hu, by rw [pow_succ']; exact mul_dvd_mul_left _ hr,
    by rw [mul_assoc, hy, map_mul, map_natCast]⟩


private theorem coeff_coeff_pow_dvd (p : ℕ) (h : PowerSeries R) (N : ℕ)
    (hh0 : PowerSeries.coeff 0 h = 0)
    (hlow : ∀ j < N, (p : R) ∣ PowerSeries.coeff j h) (d : ℕ) (hd : 2 ≤ d) :
    (p : R) ^ d ∣ PowerSeries.coeff N (h ^ d) := by
  have hex : ∀ j, ∃ c : R, j < N → PowerSeries.coeff j h = p * c := by
    intro j
    by_cases hj : j < N
    · obtain ⟨c, hc⟩ := hlow j hj
      exact ⟨c, fun _ => hc⟩
    · exact ⟨0, fun h' => absurd h' hj⟩
  choose c hc using hex
  set g : PowerSeries R := PowerSeries.mk fun j => if 0 < j ∧ j < N then c j else 0 with hg
  set b : PowerSeries R := PowerSeries.C (p : R) * g with hb
  have hXg : (PowerSeries.X : PowerSeries R) ∣ b := by
    refine dvd_mul_of_dvd_right (PowerSeries.X_dvd_iff.2 ?_) _
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, hg, PowerSeries.coeff_mk]
    simp
  have hXh : (PowerSeries.X : PowerSeries R) ∣ h := by
    rw [PowerSeries.X_dvd_iff, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, hh0]
  have hXt : (PowerSeries.X : PowerSeries R) ^ N ∣ h - b := by
    rw [PowerSeries.X_pow_dvd_iff]
    intro j hj
    rw [map_sub, hb, PowerSeries.coeff_C_mul, hg, PowerSeries.coeff_mk]
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · simp [hh0]
    · rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨hj0, hj⟩), hc j hj, sub_self]
  have hS : (PowerSeries.X : PowerSeries R) ∣
      ∑ i ∈ range d, h ^ i * b ^ (d - 1 - i) := by
    refine Finset.dvd_sum fun i hi => ?_
    have hi' : i < d := mem_range.1 hi
    have h1 : (PowerSeries.X : PowerSeries R) ^ (i + (d - 1 - i)) ∣ h ^ i * b ^ (d - 1 - i) := by
      rw [pow_add]
      exact mul_dvd_mul (pow_dvd_pow_of_dvd hXh i) (pow_dvd_pow_of_dvd hXg _)
    refine dvd_trans ?_ h1
    exact dvd_pow_self _ (by omega)
  have hdiff : (PowerSeries.X : PowerSeries R) ^ (N + 1) ∣ h ^ d - b ^ d := by
    rw [← geom_sum₂_mul, pow_succ']
    exact mul_dvd_mul hS hXt
  have hcoef : PowerSeries.coeff N (h ^ d - b ^ d) = 0 :=
    PowerSeries.X_pow_dvd_iff.1 hdiff N (Nat.lt_succ_self N)
  rw [map_sub, sub_eq_zero] at hcoef
  rw [hcoef, hb, mul_pow, ← map_pow, PowerSeries.coeff_C_mul]
  exact dvd_mul_right _ _


private theorem coeff_pow3 (n : ℕ) (hn : 1 ≤ n) : n + 2 ≤ 3 ^ n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih => rw [pow_succ]; omega

private theorem coeff_val_bound {p d v d' : ℕ} (hp3 : 3 ≤ p) (hd3 : 3 ≤ d) (hd : d = p ^ v * d') :
    v + 2 ≤ d := by
  have hd'0 : d' ≠ 0 := by
    rintro rfl
    simp at hd
    omega
  have h1 : p ^ v ≤ d := hd ▸ Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hd'0)
  rcases Nat.eq_zero_or_pos v with rfl | hv
  · omega
  · have h3 : v + 2 ≤ 3 ^ v := coeff_pow3 v hv
    have h4 : 3 ^ v ≤ p ^ v := Nat.pow_le_pow_left hp3 v
    omega

private theorem coeff_lc_one [IsDomain R] (x : R) : lc x 1 = 1 := by
  simp [lc, Lg]

private theorem coeff_tail_PI [IsDomain R] [CharZero R] (p : ℕ) (hp : p.Prime) (hp3 : 3 ≤ p) (x : R)
    (h : PowerSeries R) (N : ℕ)
    (hh0 : PowerSeries.coeff 0 h = 0)
    (hlow : ∀ j < N, (p : R) ∣ PowerSeries.coeff j h) :
    coeff_PI p 2 (∑ d ∈ (range (N + 1)).erase 1,
      lc x d * algebraMap R (FractionRing R) (PowerSeries.coeff N (h ^ d))) := by
  refine coeff_PI_sum hp _ _ fun d hd => ?_
  have hd1 : d ≠ 1 := (mem_erase.1 hd).1
  by_cases hodd : d % 2 = 1
  · have hd3 : 3 ≤ d := by omega
    have hc := coeff_coeff_pow_dvd p h N hh0 hlow d (by omega)
    obtain ⟨v, d', hd', hdv⟩ :=
      Nat.exists_eq_pow_mul_and_not_dvd (n := d) (by omega) p hp.one_lt.ne'
    have hbound := coeff_val_bound hp3 hd3 hdv
    have hterm := coeff_PI_term hp d d v d' hdv hd' (by omega)
      (Lg ((d - 1) / 2) x * PowerSeries.coeff N (h ^ d)) (dvd_mul_of_dvd_right hc _)
    have heq : lc x d * algebraMap R (FractionRing R) (PowerSeries.coeff N (h ^ d)) =
        algebraMap R (FractionRing R) (Lg ((d - 1) / 2) x * PowerSeries.coeff N (h ^ d)) /
          (d : FractionRing R) := by
      rw [lc, ite_eq_left_of_eq_true _ _ (eq_true hodd), map_mul, div_mul_eq_mul_div]
    rw [heq]
    exact coeff_PI_mono (by omega) hterm
  · have : lc x d = 0 := by rw [lc, ite_eq_right_of_eq_false _ _ (eq_false hodd)]
    rw [this, zero_mul]
    exact coeff_PI_zero 2 hp

end E1

/-- Steps 2–5 of the proof of the universal Legendre supercongruence: the coefficient argument,
given the multiplication-by-`p` series `h = A/B` with its properties. -/
private theorem coeff_step {R : Type*} [CommRing R] [IsDomain R] [CharZero R]
    (p : ℕ) (hp : p.Prime) (hodd : p ≠ 2) (x : R) (a b : R[X]) (h : PowerSeries R)
    (hab : (a : PowerSeries R) = (b : PowerSeries R) * h)
    (hb0 : b.coeff 0 = 1) (hbdeg : b.natDegree ≤ p ^ 2)
    (hrefl : ∀ k ≤ p ^ 2, a.coeff (p ^ 2 - k) = (-1) ^ ((p - 1) / 2) * b.coeff k)
    (hh0 : PowerSeries.coeff 0 h = 0)
    (hheven : ∀ k, PowerSeries.coeff (2 * k) h = 0)
    (hder : ∀ j : ℕ, (p : R) ∣ ((j : R) + 1) * PowerSeries.coeff (j + 1) h)
    (hlog : ∀ N, ∑ d ∈ range (N + 1),
      lc x d * algebraMap R (FractionRing R) (PowerSeries.coeff N (h ^ d)) = p * lc x N)
    (hschur : ∀ q, (p : R) ∣ Lg (q * p + (p - 1) / 2) x) :
    (p : R) ^ 3 ∣ Lg ((p ^ 2 - 1) / 2) x - (-1) ^ ((p - 1) / 2) * p := by
  classical
  set m := (p - 1) / 2 with hm
  set s : R := (-1) ^ m with hs
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have hpodd : p % 2 = 1 := (hp.eq_two_or_odd).resolve_left hodd
  have hp0 : (p : FractionRing R) ≠ 0 := coeff_natCast_ne_zero p hp.ne_zero
  -- Step 1': `p ∤ N → p ∣ h_N`
  have step1 : ∀ N, ¬ p ∣ N → (p : R) ∣ PowerSeries.coeff N h := by
    intro N hN
    rcases N with _ | j
    · exact absurd (dvd_zero p) hN
    · have h1 := hder j
      have hc : ((j : R) + 1) = ((j + 1 : ℕ) : R) := by push_cast; ring
      rw [hc] at h1
      have h2 := coeff_dvd_of_coprime p hp 1 (j + 1) hN (PowerSeries.coeff (j + 1) h)
        (by rw [pow_one]; exact h1)
      rwa [pow_one] at h2
  -- Step 2: `p ∣ h_N` for `N < p²`
  have step2 : ∀ N, N < p ^ 2 → (p : R) ∣ PowerSeries.coeff N h := by
    intro N
    induction N using Nat.strong_induction_on with
    | _ N ih =>
      intro hN
      by_cases hpN : p ∣ N
      · rcases Nat.even_or_odd N with he | ho
        · obtain ⟨k, rfl⟩ := he
          rw [← two_mul, hheven]
          exact dvd_zero _
        · have hlow : ∀ j < N, (p : R) ∣ PowerSeries.coeff j h :=
            fun j hj => ih j hj (by omega)
          have hNodd : N % 2 = 1 := Nat.odd_iff.1 ho
          obtain ⟨w, hNw⟩ := hpN
          have hw0 : w ≠ 0 := by
            intro hw
            rw [hw, mul_zero] at hNw
            omega
          have hwp : w < p := by
            have : p * w < p * p := by rw [← hNw, ← pow_two]; exact hN
            exact Nat.lt_of_mul_lt_mul_left this
          have hwndvd : ¬ p ∣ w := fun hd => by
            have := Nat.le_of_dvd (Nat.pos_of_ne_zero hw0) hd
            omega
          have hwodd : w % 2 = 1 := by
            rcases Nat.odd_mul.1 (hNw ▸ ho) with ⟨_, hw⟩
            exact Nat.odd_iff.1 hw
          have hidx : (N - 1) / 2 = (w / 2) * p + m := by
            have hN' : N = 2 * ((w / 2) * p) + p := by
              rw [hNw]
              have hw2 : w = 2 * (w / 2) + 1 := by omega
              nth_rewrite 1 [hw2]
              ring
            omega
          have hL := hschur (w / 2)
          rw [← hidx] at hL
          have hlogN := hlog N
          have hN1 : 1 ∈ range (N + 1) := mem_range.2 (by omega)
          rw [← Finset.add_sum_erase _ _ hN1, coeff_lc_one, one_mul, pow_one] at hlogN
          have hpl : coeff_PI p 1 ((p : FractionRing R) * lc x N) := by
            have heq : (p : FractionRing R) * lc x N =
                algebraMap R _ ((p : R) * Lg ((N - 1) / 2) x) / (N : FractionRing R) := by
              rw [lc, ite_eq_left_of_eq_true _ _ (eq_true hNodd), map_mul, map_natCast,
                mul_div_assoc]
            rw [heq]
            exact coeff_PI_term hp 2 N 1 w (by rw [pow_one]; exact hNw) hwndvd (by norm_num)
              ((p : R) * Lg ((N - 1) / 2) x) (by rw [pow_two]; exact mul_dvd_mul_left _ hL)
          have htail := coeff_tail_PI p hp hp3 x h N hh0 hlow
          have hfin : algebraMap R (FractionRing R) (PowerSeries.coeff N h) =
              (p : FractionRing R) * lc x N + -(∑ d ∈ (range (N + 1)).erase 1,
                lc x d * algebraMap R (FractionRing R) (PowerSeries.coeff N (h ^ d))) := by
            rw [← hlogN]
            ring
          have hPI := coeff_PI_add hp hpl (coeff_PI_neg (coeff_PI_mono (by norm_num) htail))
          rw [← hfin] at hPI
          simpa using coeff_PI_alg hp hPI
      · exact step1 N hpN
  -- Step 3: `p ∣ B_k` for `1 ≤ k ≤ p²`
  have hacoef : ∀ j, a.coeff j =
      ∑ q ∈ antidiagonal j, b.coeff q.1 * PowerSeries.coeff q.2 h := by
    intro j
    rw [← Polynomial.coeff_coe, hab, PowerSeries.coeff_mul]
    simp only [Polynomial.coeff_coe]
  have step3a : ∀ j < p ^ 2, (p : R) ∣ a.coeff j := by
    intro j hj
    rw [hacoef]
    refine Finset.dvd_sum fun q hq => ?_
    have := mem_antidiagonal.1 hq
    exact dvd_mul_of_dvd_left (step2 q.2 (by omega)) _ |>.trans (by rw [mul_comm])
  have hss : s * s = 1 := by rw [hs, ← mul_pow, neg_one_mul, neg_neg, one_pow]
  have step3 : ∀ k, 1 ≤ k → (p : R) ∣ b.coeff k := by
    intro k hk1
    by_cases hk2 : k ≤ p ^ 2
    swap
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
      exact dvd_zero _
    have h1 := hrefl k hk2
    have : b.coeff k = s * a.coeff (p ^ 2 - k) := by rw [h1, ← mul_assoc, hss, one_mul]
    rw [this]
    exact dvd_mul_of_dvd_right (step3a _ (by omega)) _
  -- Step 4: `h_{p²} ≡ s (mod p²)`
  have step4 : (p : R) ^ 2 ∣ PowerSeries.coeff (p ^ 2) h - s := by
    have h0 := hrefl 0 (Nat.zero_le _)
    rw [Nat.sub_zero, hb0, mul_one] at h0
    rw [← h0, hacoef, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ']
    simp only [Nat.sub_zero, hb0, one_mul]
    have hre : ∀ (A S : R), A - (S + A) = -S := fun A S => by ring
    rw [hre]
    refine (dvd_neg).2 (Finset.dvd_sum fun k hk => ?_)
    have hk := mem_range.1 hk
    rw [pow_two (p : R)]
    exact mul_dvd_mul (step3 (k + 1) (by omega)) (step2 _ (by omega))
  -- Step 5: `L_M ≡ p h_{p²} (mod p³)`
  have hp2pos : 0 < p ^ 2 := by positivity
  have htail := coeff_tail_PI p hp hp3 x h (p ^ 2) hh0 step2
  have hlogN := hlog (p ^ 2)
  have hN1 : 1 ∈ range (p ^ 2 + 1) := mem_range.2 (by omega)
  rw [← Finset.add_sum_erase _ _ hN1, coeff_lc_one, one_mul, pow_one] at hlogN
  have hodd2 : (p ^ 2) % 2 = 1 := Nat.odd_iff.1 (Odd.pow (Nat.odd_iff.2 hpodd))
  have hlcp : (p : FractionRing R) * ((p : FractionRing R) * lc x (p ^ 2)) =
      algebraMap R _ (Lg ((p ^ 2 - 1) / 2) x) := by
    rw [lc, ite_eq_left_of_eq_true _ _ (eq_true hodd2)]
    push_cast
    field_simp
  have h5 : algebraMap R (FractionRing R)
      (Lg ((p ^ 2 - 1) / 2) x - p * PowerSeries.coeff (p ^ 2) h) =
      (p : FractionRing R) * (∑ d ∈ (range (p ^ 2 + 1)).erase 1,
        lc x d * algebraMap R (FractionRing R) (PowerSeries.coeff (p ^ 2) (h ^ d))) := by
    rw [map_sub, map_mul, map_natCast, ← hlcp, ← hlogN]
    ring
  have hPI := coeff_PI_mul_p htail
  rw [← h5] at hPI
  have h5' : (p : R) ^ 3 ∣ Lg ((p ^ 2 - 1) / 2) x - p * PowerSeries.coeff (p ^ 2) h :=
    coeff_PI_alg hp hPI
  have hsplit : Lg ((p ^ 2 - 1) / 2) x - s * p =
      (Lg ((p ^ 2 - 1) / 2) x - p * PowerSeries.coeff (p ^ 2) h) +
        p * (PowerSeries.coeff (p ^ 2) h - s) := by ring
  rw [hsplit]
  refine dvd_add h5' ?_
  rw [pow_succ']
  exact mul_dvd_mul_left _ step4


end CoefficientSteps

section Ladder

open Finset Polynomial

private theorem ladder_lad_two_mul {R : Type*} [CommRing R] (z : R) (m : ℕ) (hm : 1 ≤ m) :
    lad z (2 * m) = if m % 2 = 1 then dblOdd z (lad z m) else dblEven z (lad z m) := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  rw [show 2 * (k + 1) = 2 * k + 2 by ring, lad]
  have h1 : (2 * k + 2) % 2 = 0 := by omega
  have h2 : (2 * k + 2) / 2 = k + 1 := by omega
  simp only [h1, h2, ite_true]

private theorem ladder_lad_two_mul_add_one {R : Type*} [CommRing R] (z : R) (m : ℕ) (hm : 1 ≤ m) :
    lad z (2 * m + 1) = if m % 2 = 1 then addStep z (lad z m) (lad z (m + 1))
      else addStep z (lad z (m + 1)) (lad z m) := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by ring, lad]
  have h1 : (2 * k + 1 + 2) % 2 ≠ 0 := by omega
  have h2 : (2 * k + 1 + 1) / 2 = k + 1 := by omega
  simp only [h1, h2, ite_false]

private theorem ladder_dblOdd_curve {R : Type*} [CommRing R] (z : R) (A B Cc : R[X])
    (H1 : Qp z * Cc ^ 2 = B ^ 4 - 2 * C z * A ^ 2 * B ^ 2 + A ^ 4) :
    let t := dblOdd z (A, B, Cc)
    t.2.2 ^ 2 = t.2.1 ^ 4 - 2 * C z * Qp z * t.1 ^ 2 * t.2.1 ^ 2 + Qp z ^ 2 * t.1 ^ 4 := by
  simp only [dblOdd]
  linear_combination ((2) * A ^ 2 * B ^ 10 * C z + (-14) * A ^ 4 * B ^ 4 * Cc ^ 2 * Qp z
    + (-5) * A ^ 4 * B ^ 8 + (4) * A ^ 6 * B ^ 6 * C z + (-5) * A ^ 8 * B ^ 4
    + A ^ 8 * Cc ^ 2 * Qp z + (2) * A ^ 10 * B ^ 2 * C z + A ^ 12 + B ^ 8 * Cc ^ 2 * Qp z
    + B ^ 12) * H1

private theorem ladder_dblOdd_der {R : Type*} [CommRing R] [IsDomain R] [CharZero R] (z : R)
    (A B Cc : R[X]) (m : ℕ) (hC : Cc ≠ 0)
    (H1 : Qp z * Cc ^ 2 = B ^ 4 - 2 * C z * A ^ 2 * B ^ 2 + A ^ 4)
    (H2 : derivative A * B - A * derivative B = (m : R[X]) * Cc) :
    let t := dblOdd z (A, B, Cc)
    derivative (Qp z) * t.1 * t.2.1 + 2 * Qp z * (derivative t.1 * t.2.1 - t.1 * derivative t.2.1) =
      2 * ((2 * m : ℕ) : R[X]) * t.2.2 := by
  have H1d := congrArg derivative H1
  simp only [derivative_mul, derivative_pow, derivative_sub, derivative_add, derivative_C,
    derivative_ofNat, zero_mul, mul_zero, zero_add, add_zero, Nat.cast_ofNat, map_ofNat,
    Nat.reduceSub, pow_one] at H1d
  intro t
  apply mul_left_cancel₀ (hC)
  simp only [t, dblOdd, derivative_mul, derivative_pow, derivative_sub, derivative_ofNat,
    zero_mul, zero_add, Nat.cast_ofNat, map_ofNat, Nat.reduceSub]
  push_cast
  linear_combination ((2) * A * B ^ 5 + (-2) * A ^ 5 * B) * H1d + ((-8) * A ^ 2 * B ^ 6 * C z
    + (8) * A ^ 4 * B ^ 4 + (12) * A ^ 4 * Cc ^ 2 * Qp z + (8) * A ^ 6 * B ^ 2 * C z
    + (-8) * A ^ 8 + (4) * B ^ 4 * Cc ^ 2 * Qp z) * H2 + ((-8) * A * B ^ 4 * (derivative B)
    + (8) * A ^ 4 * Cc * (m : R[X]) + (8) * A ^ 5 * (derivative B)) * H1

private theorem ladder_dblEven_curve {R : Type*} [CommRing R] (z : R) (A B Cc : R[X])
    (H1 : Cc ^ 2 = B ^ 4 - 2 * C z * Qp z * A ^ 2 * B ^ 2 + Qp z ^ 2 * A ^ 4) :
    let t := dblEven z (A, B, Cc)
    t.2.2 ^ 2 = t.2.1 ^ 4 - 2 * C z * Qp z * t.1 ^ 2 * t.2.1 ^ 2 + Qp z ^ 2 * t.1 ^ 4 := by
  simp only [dblEven]
  linear_combination ((2) * A ^ 2 * B ^ 10 * Qp z * C z + (-14) * A ^ 4 * B ^ 4 * Cc ^ 2 * Qp z ^ 2
    + (-5) * A ^ 4 * B ^ 8 * Qp z ^ 2 + (4) * A ^ 6 * B ^ 6 * Qp z ^ 3 * C z
    + (-5) * A ^ 8 * B ^ 4 * Qp z ^ 4 + A ^ 8 * Cc ^ 2 * Qp z ^ 4
    + (2) * A ^ 10 * B ^ 2 * Qp z ^ 5 * C z + A ^ 12 * Qp z ^ 6 + B ^ 8 * Cc ^ 2 + B ^ 12) * H1

private theorem ladder_dblEven_der {R : Type*} [CommRing R] [IsDomain R] [CharZero R] (z : R)
    (A B Cc : R[X]) (m : ℕ) (hC : Cc ≠ 0)
    (H1 : Cc ^ 2 = B ^ 4 - 2 * C z * Qp z * A ^ 2 * B ^ 2 + Qp z ^ 2 * A ^ 4)
    (H2 : derivative (Qp z) * A * B + 2 * Qp z * (derivative A * B - A * derivative B) =
      2 * (m : R[X]) * Cc) :
    let t := dblEven z (A, B, Cc)
    derivative (Qp z) * t.1 * t.2.1 + 2 * Qp z * (derivative t.1 * t.2.1 - t.1 * derivative t.2.1) =
      2 * ((2 * m : ℕ) : R[X]) * t.2.2 := by
  have H1d := congrArg derivative H1
  simp only [derivative_mul, derivative_pow, derivative_sub, derivative_add, derivative_C,
    derivative_ofNat, zero_mul, mul_zero, zero_add, add_zero, Nat.cast_ofNat, map_ofNat,
    Nat.reduceSub, pow_one] at H1d
  intro t
  apply mul_left_cancel₀ (mul_ne_zero two_ne_zero hC)
  simp only [t, dblEven, derivative_mul, derivative_pow, derivative_sub, derivative_ofNat,
    zero_mul, zero_add, Nat.cast_ofNat, map_ofNat, Nat.reduceSub, pow_one]
  push_cast
  linear_combination ((4) * A * B ^ 5 * Qp z + (-4) * A ^ 5 * B * Qp z ^ 3) * H1d
    + ((-8) * A ^ 2 * B ^ 6 * Qp z * C z + (8) * A ^ 4 * B ^ 4 * Qp z ^ 2
    + (12) * A ^ 4 * Cc ^ 2 * Qp z ^ 2 + (8) * A ^ 6 * B ^ 2 * Qp z ^ 3 * C z
    + (-8) * A ^ 8 * Qp z ^ 4 + (4) * B ^ 4 * Cc ^ 2) * H2
    + ((-16) * A * B ^ 4 * (derivative B) * Qp z + (16) * A ^ 4 * Cc * Qp z ^ 2 * (m : R[X])
    + (16) * A ^ 5 * (derivative B) * Qp z ^ 3) * H1

private theorem ladder_add_curve {R : Type*} [CommRing R] (z : R) (Ao Bo Co Ae Be Ce : R[X])
    (H1o : Qp z * Co ^ 2 = Bo ^ 4 - 2 * C z * Ao ^ 2 * Bo ^ 2 + Ao ^ 4)
    (H1e : Ce ^ 2 = Be ^ 4 - 2 * C z * Qp z * Ae ^ 2 * Be ^ 2 + Qp z ^ 2 * Ae ^ 4) :
    let t := addStep z (Ao, Bo, Co) (Ae, Be, Ce)
    Qp z * t.2.2 ^ 2 = t.2.1 ^ 4 - 2 * C z * t.1 ^ 2 * t.2.1 ^ 2 + t.1 ^ 4 := by
  simp only [addStep]
  linear_combination ((-4) * Ae ^ 2 * Ao ^ 2 * Be ^ 2 * Bo ^ 2 * Ce ^ 2 * Qp z
    + (2) * Ae ^ 2 * Be ^ 6 * Bo ^ 4 * Qp z * C z
    + (-4) * Ae ^ 3 * Ao * Be ^ 3 * Bo * Ce * Co * Qp z ^ 2
    + (-2) * Ae ^ 4 * Ao ^ 2 * Be ^ 4 * Bo ^ 2 * Qp z ^ 2 * C z
    - Ae ^ 4 * Ao ^ 4 * Be ^ 4 * Qp z ^ 2
    + Ae ^ 4 * Ao ^ 4 * Ce ^ 2 * Qp z ^ 2 - Ae ^ 4 * Be ^ 4 * Bo ^ 4 * Qp z ^ 2
    - Ae ^ 4 * Be ^ 4 * Co ^ 2 * Qp z ^ 3
    + (2) * Ae ^ 6 * Ao ^ 4 * Be ^ 2 * Qp z ^ 3 * C z + Be ^ 4 * Bo ^ 4 * Ce ^ 2) * H1o
    + ((-4) * Ae * Ao ^ 3 * Be * Bo ^ 3 * Ce * Co * Qp z
    + (-4) * Ae ^ 2 * Ao ^ 2 * Be ^ 2 * Bo ^ 6 * Qp z
    + (6) * Ae ^ 2 * Ao ^ 4 * Be ^ 2 * Bo ^ 4 * Qp z * C z
    + (-4) * Ae ^ 2 * Ao ^ 6 * Be ^ 2 * Bo ^ 2 * Qp z
    + Ae ^ 4 * Ao ^ 8 * Qp z ^ 2 - Ao ^ 4 * Bo ^ 4 * Ce ^ 2 + Be ^ 4 * Bo ^ 8) * H1e

private theorem ladder_add_der {R : Type*} [CommRing R] [IsDomain R] [CharZero R] (z : R)
    (Ao Bo Co Ae Be Ce : R[X]) (mo me : ℕ) (hCo : Co ≠ 0) (hCe : Ce ≠ 0)
    (H1o : Qp z * Co ^ 2 = Bo ^ 4 - 2 * C z * Ao ^ 2 * Bo ^ 2 + Ao ^ 4)
    (H1e : Ce ^ 2 = Be ^ 4 - 2 * C z * Qp z * Ae ^ 2 * Be ^ 2 + Qp z ^ 2 * Ae ^ 4)
    (H2o : derivative Ao * Bo - Ao * derivative Bo = (mo : R[X]) * Co)
    (H2e : derivative (Qp z) * Ae * Be + 2 * Qp z * (derivative Ae * Be - Ae * derivative Be) =
      2 * (me : R[X]) * Ce) :
    let t := addStep z (Ao, Bo, Co) (Ae, Be, Ce)
    derivative t.1 * t.2.1 - t.1 * derivative t.2.1 = ((mo + me : ℕ) : R[X]) * t.2.2 := by
  have H1do := congrArg derivative H1o
  have H1de := congrArg derivative H1e
  simp only [derivative_mul, derivative_pow, derivative_sub, derivative_add, derivative_C,
    derivative_ofNat, zero_mul, mul_zero, zero_add, add_zero, Nat.cast_ofNat, map_ofNat,
    Nat.reduceSub, pow_one] at H1do H1de
  intro t
  have h4 : (4 : R[X]) ≠ 0 := by
    rw [show (4 : R[X]) = 2 * 2 by norm_num]
    exact mul_ne_zero two_ne_zero two_ne_zero
  apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero h4 hCo) hCe)
  simp only [t, addStep, derivative_mul, derivative_pow, derivative_sub, derivative_add,
    Nat.cast_ofNat, map_ofNat, Nat.reduceSub, pow_one]
  push_cast
  linear_combination ((2) * Ae * Be ^ 3 * Bo ^ 2 * Ce
    + (-2) * Ae ^ 3 * Ao ^ 2 * Be * Ce * Qp z) * H1do + ((-2) * Ae ^ 2 * Ao ^ 3 * Bo * Co * Qp z
    + (2) * Ao * Be ^ 2 * Bo ^ 3 * Co) * H1de + ((-8) * Ae * Ao * Be ^ 3 * Bo ^ 3 * Ce * C z
    + (8) * Ae * Ao ^ 3 * Be ^ 3 * Bo * Ce + (4) * Ae ^ 2 * Ao ^ 2 * Ce ^ 2 * Co * Qp z
    + (8) * Ae ^ 3 * Ao * Be * Bo ^ 3 * Ce * Qp z
    + (-8) * Ae ^ 3 * Ao ^ 3 * Be * Bo * Ce * Qp z * C z
    + (4) * Be ^ 2 * Bo ^ 2 * Ce ^ 2 * Co) * H2o + ((-4) * Ae * Ao * Be ^ 3 * Bo ^ 3 * Co * C z
    + (4) * Ae * Ao ^ 3 * Be ^ 3 * Bo * Co + (2) * Ae ^ 2 * Ao ^ 2 * Ce * Co ^ 2 * Qp z
    + (4) * Ae ^ 3 * Ao * Be * Bo ^ 3 * Co * Qp z
    + (-4) * Ae ^ 3 * Ao ^ 3 * Be * Bo * Co * Qp z * C z
    + (2) * Be ^ 2 * Bo ^ 2 * Ce * Co ^ 2) * H2e + ((-8) * Ae * Be ^ 3 * Bo * (derivative Bo) * Ce
    + (8) * Ae ^ 3 * Ao * (derivative Ao) * Be * Ce * Qp z) * H1o
    + ((8) * Ae * Ao ^ 3 * (derivative Ae) * Bo * Co * Qp z
    + (4) * Ae ^ 2 * Ao ^ 3 * Bo * Co * derivative (Qp z)
    + (-8) * Ao * Be * Bo ^ 3 * (derivative Be) * Co) * H1e

private theorem ladder_ind (P : ℕ → Prop) (h1 : P 1) (hd : ∀ m, 1 ≤ m → P m → P (2 * m))
    (ho : ∀ m, 1 ≤ m → P m → P (m + 1) → P (2 * m + 1)) : ∀ n, 1 ≤ n → P n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
    · exact hd m (by omega) (ih m (by omega) (by omega))
    · rcases Nat.eq_zero_or_pos m with rfl | hm
      · simpa using h1
      · exact ho m hm (ih m (by omega) hm) (ih (m + 1) (by omega) (by omega))

/-- Constant terms of the ladder polynomials. -/
private theorem lad_const {R : Type*} [CommRing R] (z : R) (n : ℕ) (hn : 1 ≤ n) :
    (lad z n).1.coeff 0 = 0 ∧ (lad z n).2.1.coeff 0 = 1 ∧ (lad z n).2.2.coeff 0 = 1 := by
  refine ladder_ind (fun n => (lad z n).1.coeff 0 = 0 ∧ (lad z n).2.1.coeff 0 = 1 ∧
    (lad z n).2.2.coeff 0 = 1) ?_ ?_ ?_ n hn
  · simp [lad]
  · intro m hm ih
    obtain ⟨h1, h2, h3⟩ := ih
    rw [coeff_zero_eq_eval_zero] at h1 h2 h3
    rw [ladder_lad_two_mul z m hm]
    split_ifs <;>
    simp [coeff_zero_eq_eval_zero, dblOdd, dblEven, Qp, h1, h2, h3]
  · intro m hm ih ih'
    obtain ⟨h1, h2, h3⟩ := ih
    obtain ⟨h1', h2', h3'⟩ := ih'
    rw [coeff_zero_eq_eval_zero] at h1 h2 h3 h1' h2' h3'
    rw [ladder_lad_two_mul_add_one z m hm]
    split_ifs <;>
    simp [coeff_zero_eq_eval_zero, addStep, Qp, h1, h2, h3, h1', h2', h3']

private theorem ladder_Qp_expand {R : Type*} [CommRing R] (z : R) :
    Qp z = expand R 2 (1 - 2 * C z * X + X ^ 2) := by
  simp only [Qp, map_sub, map_add, map_mul, map_pow, map_one, map_ofNat, expand_X, expand_C]
  ring

private theorem ladder_parity_wit {R : Type*} [CommRing R] (z : R) (n : ℕ) :
    ∃ a b c : R[X], (lad z n).1 = X * expand R 2 a ∧ (lad z n).2.1 = expand R 2 b ∧
      (lad z n).2.2 = expand R 2 c := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨0, 1, 1, by simp [lad]⟩
  set q : R[X] := 1 - 2 * C z * X + X ^ 2 with hq
  have hQ : Qp z = expand R 2 q := ladder_Qp_expand z
  refine ladder_ind (fun n => ∃ a b c : R[X], (lad z n).1 = X * expand R 2 a ∧
    (lad z n).2.1 = expand R 2 b ∧ (lad z n).2.2 = expand R 2 c) ?_ ?_ ?_ n hn
  · exact ⟨1, 1, 1, by simp [lad]⟩
  · intro m hm ih
    obtain ⟨a, b, c, ha, hb, hc⟩ := ih
    rw [ladder_lad_two_mul z m hm]
    split_ifs
    · refine ⟨2 * a * b * c, b ^ 4 - X ^ 2 * a ^ 4,
        (b ^ 4 + X ^ 2 * a ^ 4) * (q * c ^ 2 - 2 * C z * X * a ^ 2 * b ^ 2) +
          4 * X ^ 2 * a ^ 4 * b ^ 4, ?_, ?_, ?_⟩ <;>
      simp only [dblOdd, ha, hb, hc, hQ, map_mul, map_add, map_sub, map_pow, map_ofNat,
        expand_X, expand_C] <;> ring
    · refine ⟨2 * a * b * c, b ^ 4 - q ^ 2 * X ^ 2 * a ^ 4,
        (b ^ 4 + q ^ 2 * X ^ 2 * a ^ 4) * (c ^ 2 - 2 * C z * q * X * a ^ 2 * b ^ 2) +
          4 * q ^ 2 * X ^ 2 * a ^ 4 * b ^ 4, ?_, ?_, ?_⟩ <;>
      simp only [dblEven, ha, hb, hc, hQ, map_mul, map_add, map_sub, map_pow, map_ofNat,
        expand_X, expand_C] <;> ring
  · intro m hm ih ih'
    obtain ⟨a, b, c, ha, hb, hc⟩ := ih
    obtain ⟨a', b', c', ha', hb', hc'⟩ := ih'
    rw [ladder_lad_two_mul_add_one z m hm]
    split_ifs
    · refine ⟨a * b * c' + q * a' * b' * c, b ^ 2 * b' ^ 2 - q * X ^ 2 * a ^ 2 * a' ^ 2,
        (b ^ 2 * b' ^ 2 + q * X ^ 2 * a ^ 2 * a' ^ 2) * (c * c' - 2 * C z * X * a * a' * b * b') +
          2 * X * a * a' * b * b' * (X * a ^ 2 * b' ^ 2 + q * X * a' ^ 2 * b ^ 2), ?_, ?_, ?_⟩ <;>
      simp only [addStep, ha, hb, hc, ha', hb', hc', hQ, map_mul, map_add, map_sub, map_pow,
        map_ofNat, expand_X, expand_C] <;> ring
    · refine ⟨a' * b' * c + q * a * b * c', b' ^ 2 * b ^ 2 - q * X ^ 2 * a' ^ 2 * a ^ 2,
        (b' ^ 2 * b ^ 2 + q * X ^ 2 * a' ^ 2 * a ^ 2) * (c' * c - 2 * C z * X * a' * a * b' * b) +
          2 * X * a' * a * b' * b * (X * a' ^ 2 * b ^ 2 + q * X * a ^ 2 * b' ^ 2), ?_, ?_, ?_⟩ <;>
      simp only [addStep, ha, hb, hc, ha', hb', hc', hQ, map_mul, map_add, map_sub, map_pow,
        map_ofNat, expand_X, expand_C] <;> ring

/-- Parity: `A_n` is odd, `B_n` and `C_n` are even. -/
private theorem lad_parity {R : Type*} [CommRing R] (z : R) (n k : ℕ) :
    (lad z n).1.coeff (2 * k) = 0 ∧ (lad z n).2.1.coeff (2 * k + 1) = 0 ∧
      (lad z n).2.2.coeff (2 * k + 1) = 0 := by
  obtain ⟨a, b, c, ha, hb, hc⟩ := ladder_parity_wit z n
  have hodd : ∀ f : R[X], (expand R 2 f).coeff (2 * k + 1) = 0 := by
    intro f
    rw [coeff_expand (by norm_num)]
    simp only [ite_eq_right_iff]
    intro h
    omega
  refine ⟨?_, by rw [hb, hodd], by rw [hc, hodd]⟩
  rw [ha]
  rcases k with _ | j
  · simp
  · rw [show 2 * (j + 1) = (2 * j + 1) + 1 by ring, coeff_X_mul]
    have := hodd a
    rw [coeff_expand (by norm_num)] at this ⊢
    simp only [ite_eq_right_iff] at this ⊢
    intro h
    omega

private theorem ladder_dm {R : Type*} [CommRing R] {f g : R[X]} {a b : ℕ} (hf : f.natDegree ≤ a)
    (hg : g.natDegree ≤ b) : (f * g).natDegree ≤ a + b := natDegree_mul_le_of_le hf hg

private theorem ladder_da {R : Type*} [CommRing R] {f g : R[X]} {a b : ℕ} (hf : f.natDegree ≤ a)
    (hg : g.natDegree ≤ b) : (f + g).natDegree ≤ max a b :=
  (natDegree_add_le _ _).trans (max_le_max hf hg)

private theorem ladder_ds {R : Type*} [CommRing R] {f g : R[X]} {a b : ℕ} (hf : f.natDegree ≤ a)
    (hg : g.natDegree ≤ b) : (f - g).natDegree ≤ max a b :=
  (natDegree_sub_le _ _).trans (max_le_max hf hg)

private theorem ladder_dp {R : Type*} [CommRing R] {f : R[X]} {a : ℕ} (k : ℕ)
    (hf : f.natDegree ≤ a) :
    (f ^ k).natDegree ≤ k * a := natDegree_pow_le_of_le k hf

private theorem ladder_Qp_deg {R : Type*} [CommRing R] (z : R) : (Qp z).natDegree ≤ 4 := by
  unfold Qp
  compute_degree

private theorem ladder_dblOdd_deg {R : Type*} [CommRing R] (z : R) (A B Cc : R[X]) (M : ℕ)
    (hM : 1 ≤ M)
    (hA : A.natDegree ≤ M) (hB : B.natDegree ≤ M - 1) (hC : Cc.natDegree ≤ 2 * M - 2) :
    (dblOdd z (A, B, Cc)).1.natDegree ≤ 4 * M - 3 ∧ (dblOdd z (A, B, Cc)).2.1.natDegree ≤ 4 * M ∧
      (dblOdd z (A, B, Cc)).2.2.natDegree ≤ 2 * (4 * M) := by
  have hQ := ladder_Qp_deg z
  have h2 : (2 : R[X]).natDegree ≤ 0 := (natDegree_ofNat 2).le
  have h4 : (4 : R[X]).natDegree ≤ 0 := (natDegree_ofNat 4).le
  have hz : (C z).natDegree ≤ 0 := (natDegree_C z).le
  simp only [dblOdd]
  refine ⟨(ladder_dm (ladder_dm (ladder_dm h2 hA) hB) hC).trans (by omega),
    (ladder_ds (ladder_dp 4 hB) (ladder_dp 4 hA)).trans (by omega),
    (ladder_da (ladder_dm (ladder_da (ladder_dp 4 hB) (ladder_dp 4 hA))
      (ladder_ds (ladder_dm hQ (ladder_dp 2 hC))
      (ladder_dm (ladder_dm (ladder_dm h2 hz) (ladder_dp 2 hA)) (ladder_dp 2 hB))))
      (ladder_dm (ladder_dm h4 (ladder_dp 4 hA)) (ladder_dp 4 hB))).trans (by omega)⟩

private theorem ladder_dblEven_deg {R : Type*} [CommRing R] (z : R) (A B Cc : R[X]) (M : ℕ)
    (hM : 4 ≤ M)
    (hA : A.natDegree ≤ M - 3) (hB : B.natDegree ≤ M) (hC : Cc.natDegree ≤ 2 * M) :
    (dblEven z (A, B, Cc)).1.natDegree ≤ 4 * M - 3 ∧ (dblEven z (A, B, Cc)).2.1.natDegree ≤ 4 * M ∧
      (dblEven z (A, B, Cc)).2.2.natDegree ≤ 2 * (4 * M) := by
  have hQ := ladder_Qp_deg z
  have h2 : (2 : R[X]).natDegree ≤ 0 := (natDegree_ofNat 2).le
  have h4 : (4 : R[X]).natDegree ≤ 0 := (natDegree_ofNat 4).le
  have hz : (C z).natDegree ≤ 0 := (natDegree_C z).le
  simp only [dblEven]
  refine ⟨(ladder_dm (ladder_dm (ladder_dm h2 hA) hB) hC).trans (by omega),
    (ladder_ds (ladder_dp 4 hB) (ladder_dm (ladder_dp 2 hQ) (ladder_dp 4 hA))).trans (by omega),
    (ladder_da (ladder_dm (ladder_da (ladder_dp 4 hB) (ladder_dm (ladder_dp 2 hQ) (ladder_dp 4 hA)))
      (ladder_ds (ladder_dp 2 hC) (ladder_dm (ladder_dm (ladder_dm (ladder_dm h2 hz) hQ)
        (ladder_dp 2 hA))
        (ladder_dp 2 hB))))
      (ladder_dm (ladder_dm (ladder_dm h4 (ladder_dp 2 hQ)) (ladder_dp 4 hA))
        (ladder_dp 4 hB))).trans
      (by omega)⟩

private theorem ladder_add_deg {R : Type*} [CommRing R] (z : R) (Ao Bo Co Ae Be Ce : R[X])
    (O E N : ℕ)
    (hO : 1 ≤ O) (hE : 4 ≤ E) (hN : N + 1 = 2 * O + 2 * E)
    (hAo : Ao.natDegree ≤ O) (hBo : Bo.natDegree ≤ O - 1) (hCo : Co.natDegree ≤ 2 * O - 2)
    (hAe : Ae.natDegree ≤ E - 3) (hBe : Be.natDegree ≤ E) (hCe : Ce.natDegree ≤ 2 * E) :
    (addStep z (Ao, Bo, Co) (Ae, Be, Ce)).1.natDegree ≤ N ∧
      (addStep z (Ao, Bo, Co) (Ae, Be, Ce)).2.1.natDegree ≤ N - 1 ∧
      (addStep z (Ao, Bo, Co) (Ae, Be, Ce)).2.2.natDegree ≤ 2 * N - 2 := by
  have hQ := ladder_Qp_deg z
  have h2 : (2 : R[X]).natDegree ≤ 0 := (natDegree_ofNat 2).le
  have hz : (C z).natDegree ≤ 0 := (natDegree_C z).le
  simp only [addStep]
  refine ⟨(ladder_da (ladder_dm (ladder_dm hAo hBo) hCe)
      (ladder_dm (ladder_dm (ladder_dm hQ hAe) hBe) hCo)).trans (by omega),
    (ladder_ds (ladder_dm (ladder_dp 2 hBo) (ladder_dp 2 hBe))
      (ladder_dm (ladder_dm hQ (ladder_dp 2 hAo)) (ladder_dp 2 hAe))).trans (by omega),
    (ladder_da (ladder_dm (ladder_da (ladder_dm (ladder_dp 2 hBo) (ladder_dp 2 hBe))
        (ladder_dm (ladder_dm hQ (ladder_dp 2 hAo)) (ladder_dp 2 hAe)))
      (ladder_ds (ladder_dm hCo hCe)
        (ladder_dm (ladder_dm (ladder_dm (ladder_dm (ladder_dm h2 hz) hAo) hAe) hBo) hBe)))
      (ladder_dm (ladder_dm (ladder_dm (ladder_dm (ladder_dm h2 hAo) hAe) hBo) hBe)
        (ladder_da (ladder_dm (ladder_dp 2 hAo) (ladder_dp 2 hBe))
          (ladder_dm (ladder_dm hQ (ladder_dp 2 hAe)) (ladder_dp 2 hBo))))).trans (by omega)⟩

/-- Degree bounds. -/
private theorem lad_deg {R : Type*} [CommRing R] (z : R) (n : ℕ) (hn : 1 ≤ n) :
    (n % 2 = 1 → (lad z n).1.natDegree ≤ n ^ 2 ∧ (lad z n).2.1.natDegree ≤ n ^ 2 - 1 ∧
      (lad z n).2.2.natDegree ≤ 2 * n ^ 2 - 2) ∧
    (n % 2 = 0 → (lad z n).1.natDegree ≤ n ^ 2 - 3 ∧ (lad z n).2.1.natDegree ≤ n ^ 2 ∧
      (lad z n).2.2.natDegree ≤ 2 * n ^ 2) := by
  refine ladder_ind (fun n => (n % 2 = 1 → (lad z n).1.natDegree ≤ n ^ 2 ∧
      (lad z n).2.1.natDegree ≤ n ^ 2 - 1 ∧ (lad z n).2.2.natDegree ≤ 2 * n ^ 2 - 2) ∧
    (n % 2 = 0 → (lad z n).1.natDegree ≤ n ^ 2 - 3 ∧ (lad z n).2.1.natDegree ≤ n ^ 2 ∧
      (lad z n).2.2.natDegree ≤ 2 * n ^ 2)) ?_ ?_ ?_ n hn
  · refine ⟨fun _ => ?_, fun h => by omega⟩
    simp [lad, natDegree_X_le]
  · intro m hm ih
    refine ⟨fun h => by omega, fun _ => ?_⟩
    rw [ladder_lad_two_mul z m hm, show (2 * m) ^ 2 = 4 * m ^ 2 by ring]
    have hm2 : 1 ≤ m ^ 2 := Nat.one_le_pow _ _ hm
    split_ifs with hmo
    · obtain ⟨hA, hB, hC⟩ := ih.1 hmo
      exact ladder_dblOdd_deg z _ _ _ _ hm2 hA hB hC
    · obtain ⟨hA, hB, hC⟩ := ih.2 (by omega)
      have hm4 : 4 ≤ m ^ 2 := by nlinarith [show 2 ≤ m by omega]
      exact ladder_dblEven_deg z _ _ _ _ hm4 hA hB hC
  · intro m hm ih ih'
    refine ⟨fun _ => ?_, fun h => by omega⟩
    rw [ladder_lad_two_mul_add_one z m hm]
    have hm2 : 1 ≤ m ^ 2 := Nat.one_le_pow _ _ hm
    split_ifs with hmo
    · obtain ⟨hA, hB, hC⟩ := ih.1 hmo
      obtain ⟨hA', hB', hC'⟩ := ih'.2 (by omega)
      have hm4 : 4 ≤ (m + 1) ^ 2 := by nlinarith
      exact ladder_add_deg z _ _ _ _ _ _ _ _ _ hm2 hm4 (by ring) hA hB hC hA' hB' hC'
    · obtain ⟨hA, hB, hC⟩ := ih'.1 (by omega)
      obtain ⟨hA', hB', hC'⟩ := ih.2 (by omega)
      have hm4 : 4 ≤ m ^ 2 := by nlinarith [show 2 ≤ m by omega]
      have h1 : 1 ≤ (m + 1) ^ 2 := by nlinarith
      exact ladder_add_deg z _ _ _ _ _ _ _ _ _ h1 hm4 (by ring) hA hB hC hA' hB' hC'

private theorem ladder_C_ne {R : Type*} [CommRing R] [IsDomain R] (z : R) (n : ℕ) (hn : 1 ≤ n) :
    (lad z n).2.2 ≠ 0 := by
  intro h
  have := (lad_const z n hn).2.2
  rw [h, coeff_zero] at this
  exact zero_ne_one this

/-- Curve and Wronskian identities of the ladder (pure polynomial identities). -/
private theorem lad_ident {R : Type*} [CommRing R] [IsDomain R] [CharZero R] (z : R) (n : ℕ)
    (hn : 1 ≤ n) :
    (n % 2 = 1 →
      Qp z * (lad z n).2.2 ^ 2 = (lad z n).2.1 ^ 4 - 2 * C z * (lad z n).1 ^ 2 * (lad z n).2.1 ^ 2
        + (lad z n).1 ^ 4 ∧
      derivative (lad z n).1 * (lad z n).2.1 - (lad z n).1 * derivative (lad z n).2.1 =
        (n : R[X]) * (lad z n).2.2) ∧
    (n % 2 = 0 →
      (lad z n).2.2 ^ 2 = (lad z n).2.1 ^ 4 - 2 * C z * Qp z * (lad z n).1 ^ 2 * (lad z n).2.1 ^ 2
        + Qp z ^ 2 * (lad z n).1 ^ 4 ∧
      derivative (Qp z) * (lad z n).1 * (lad z n).2.1 +
        2 * Qp z * (derivative (lad z n).1 * (lad z n).2.1 - (lad z n).1 * derivative (lad z n).2.1)
        = 2 * (n : R[X]) * (lad z n).2.2) := by
  refine ladder_ind (fun n => (n % 2 = 1 →
      Qp z * (lad z n).2.2 ^ 2 = (lad z n).2.1 ^ 4 - 2 * C z * (lad z n).1 ^ 2 * (lad z n).2.1 ^ 2
        + (lad z n).1 ^ 4 ∧
      derivative (lad z n).1 * (lad z n).2.1 - (lad z n).1 * derivative (lad z n).2.1 =
        (n : R[X]) * (lad z n).2.2) ∧
    (n % 2 = 0 →
      (lad z n).2.2 ^ 2 = (lad z n).2.1 ^ 4 - 2 * C z * Qp z * (lad z n).1 ^ 2 * (lad z n).2.1 ^ 2
        + Qp z ^ 2 * (lad z n).1 ^ 4 ∧
      derivative (Qp z) * (lad z n).1 * (lad z n).2.1 +
        2 * Qp z * (derivative (lad z n).1 * (lad z n).2.1 - (lad z n).1 * derivative (lad z n).2.1)
        = 2 * (n : R[X]) * (lad z n).2.2)) ?_ ?_ ?_ n hn
  · refine ⟨fun _ => ?_, fun h => by omega⟩
    simp only [lad]
    constructor
    · simp only [Qp]
      ring
    · simp
  · intro m hm ih
    refine ⟨fun h => by omega, fun _ => ?_⟩
    have hC := ladder_C_ne z m hm
    rw [ladder_lad_two_mul z m hm]
    split_ifs with hmo
    · obtain ⟨H1, H2⟩ := ih.1 hmo
      exact ⟨ladder_dblOdd_curve z _ _ _ H1, ladder_dblOdd_der z _ _ _ m hC H1 H2⟩
    · obtain ⟨H1, H2⟩ := ih.2 (by omega)
      exact ⟨ladder_dblEven_curve z _ _ _ H1, ladder_dblEven_der z _ _ _ m hC H1 H2⟩
  · intro m hm ih ih'
    refine ⟨fun _ => ?_, fun h => by omega⟩
    have hC := ladder_C_ne z m hm
    have hC' := ladder_C_ne z (m + 1) (by omega)
    rw [ladder_lad_two_mul_add_one z m hm]
    split_ifs with hmo
    · obtain ⟨H1o, H2o⟩ := ih.1 hmo
      obtain ⟨H1e, H2e⟩ := ih'.2 (by omega)
      have := ladder_add_der z _ _ _ _ _ _ m (m + 1) hC hC' H1o H1e H2o H2e
      rw [show m + (m + 1) = 2 * m + 1 by ring] at this
      exact ⟨ladder_add_curve z _ _ _ _ _ _ H1o H1e, this⟩
    · obtain ⟨H1o, H2o⟩ := ih'.1 (by omega)
      obtain ⟨H1e, H2e⟩ := ih.2 (by omega)
      have := ladder_add_der z _ _ _ _ _ _ (m + 1) m hC' hC H1o H1e H2o H2e
      rw [show m + 1 + m = 2 * m + 1 by ring] at this
      exact ⟨ladder_add_curve z _ _ _ _ _ _ H1o H1e, this⟩


end Ladder

section FormalLogarithm

open Finset

/-- `C(n,k) C(n+k,k)`. -/
private def flog_a (n k : ℕ) : ℕ := n.choose k * (n + k).choose k

private theorem flog_R1 (m k : ℕ) : (m + 1 + k) * flog_a m k = (m + 1 - k) * flog_a (m + 1) k := by
  unfold flog_a
  have h1 := Nat.choose_mul_succ_eq m k
  have h2 := Nat.choose_mul_succ_eq (m + k) k
  have h3 : m + k + 1 - k = m + 1 := by omega
  rw [h3] at h2
  have h4 : m + 1 + k = m + k + 1 := by omega
  rw [h4]
  apply Nat.eq_of_mul_eq_mul_left (by omega : 0 < m + 1)
  calc (m + 1) * ((m + k + 1) * (m.choose k * (m + k).choose k))
      = (m.choose k * (m + 1)) * ((m + k).choose k * (m + k + 1)) := by ring
    _ = ((m + 1).choose k * (m + 1 - k)) * ((m + k + 1).choose k * (m + 1)) := by rw [h1, h2]
    _ = (m + 1) * ((m + 1 - k) * ((m + 1).choose k * (m + k + 1).choose k)) := by ring

private theorem flog_R2 (m j : ℕ) :
    (j + 1) ^ 2 * flog_a m (j + 1) = (m - j) * (m + j + 1) * flog_a m j := by
  unfold flog_a
  have h1 := Nat.choose_succ_right_eq m j
  have h2 := Nat.add_one_mul_choose_eq (m + j) j
  rw [show m + (j + 1) = m + j + 1 by omega]
  calc (j + 1) ^ 2 * (m.choose (j + 1) * (m + j + 1).choose (j + 1))
      = (m.choose (j + 1) * (j + 1)) * ((m + j + 1).choose (j + 1) * (j + 1)) := by ring
    _ = (m.choose j * (m - j)) * ((m + j + 1) * (m + j).choose j) := by rw [h1, h2]
    _ = (m - j) * (m + j + 1) * (m.choose j * (m + j).choose j) := by ring

private theorem flog_a_zero_of_lt {n k : ℕ} (h : n < k) : flog_a n k = 0 := by
  simp [flog_a, Nat.choose_eq_zero_of_lt h]

private theorem flog_a_self (m : ℕ) : flog_a m m = m.centralBinom := by
  simp [flog_a, Nat.centralBinom_eq_two_mul_choose, two_mul]

/-- The coefficient identity behind the three-term recurrence. -/
private theorem flog_rec_coeff (n j : ℕ) :
    ((n + 2 : ℕ) : ℤ) * flog_a (n + 2) (j + 1) =
      (2 * n + 3 : ℤ) * flog_a (n + 1) (j + 1) + 2 * (2 * n + 3 : ℤ) * flog_a (n + 1) j -
        (n + 1 : ℤ) * flog_a n (j + 1) := by
  rcases lt_trichotomy j (n + 1) with hj | hj | hj
  · have E1 := flog_R1 n (j + 1)
    have E2 := flog_R1 (n + 1) (j + 1)
    have E3 := flog_R2 (n + 1) j
    have e1 : ((n + 1 + 1 - (j + 1) : ℕ) : ℤ) = n + 1 - j := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    have e2 : ((n + 1 - (j + 1) : ℕ) : ℤ) = n - j := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    have e3 : ((n + 1 - j : ℕ) : ℤ) = n + 1 - j := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    have E1' := congrArg (fun t : ℕ => (t : ℤ)) E1
    have E2' := congrArg (fun t : ℕ => (t : ℤ)) E2
    have E3' := congrArg (fun t : ℕ => (t : ℤ)) E3
    simp only [Nat.cast_mul, Nat.cast_pow] at E1' E2' E3'
    rw [e2] at E1'
    rw [e1] at E2'
    rw [e3] at E3'
    push_cast at E1' E2' E3' ⊢
    have hD : ((n : ℤ) + 1 - j) * ((n : ℤ) + 2 + j) ≠ 0 := by
      apply mul_ne_zero <;> omega
    apply mul_left_cancel₀ hD
    linear_combination -((n : ℤ) + 2) * ((n : ℤ) + 2 + j) * E2' + 2 * (2 * (n : ℤ) + 3) * E3' +
      ((n : ℤ) + 1) * ((n : ℤ) + 1 - j) * E1'
  · subst hj
    rw [flog_a_zero_of_lt (by omega : n + 1 < n + 1 + 1),
      flog_a_zero_of_lt (by omega : n < n + 1 + 1), flog_a_self, flog_a_self]
    have := Nat.succ_mul_centralBinom_succ (n + 1)
    have h' := congrArg (fun t : ℕ => (t : ℤ)) this
    push_cast at h' ⊢
    linear_combination h'
  · rw [flog_a_zero_of_lt (by omega : n + 2 < j + 1), flog_a_zero_of_lt (by omega : n + 1 < j + 1),
      flog_a_zero_of_lt (by omega : n + 1 < j), flog_a_zero_of_lt (by omega : n < j + 1)]
    simp


private theorem flog_Lg_eq {R : Type*} [CommRing R] (n M : ℕ) (hM : n + 1 ≤ M) (x : R) :
    Lg n x = ∑ k ∈ range M, (flog_a n k : R) * (-x) ^ k := by
  unfold Lg
  apply Finset.sum_subset (Finset.range_subset_range.mpr hM)
  intro k hk hk'
  simp only [mem_range, not_lt] at hk hk'
  have := flog_a_zero_of_lt (by omega : n < k)
  simp only [flog_a] at this
  rw [this]
  simp

private theorem flog_rec_coeff_R {R : Type*} [CommRing R] (n j : ℕ) :
    ((n : R) + 2) * (flog_a (n + 2) (j + 1) : R) =
      (2 * (n : R) + 3) * flog_a (n + 1) (j + 1) + 2 * (2 * (n : R) + 3) * flog_a (n + 1) j -
        ((n : R) + 1) * flog_a n (j + 1) := by
  have h := congrArg (fun t : ℤ => (t : R)) (flog_rec_coeff n j)
  push_cast at h
  linear_combination h

/-- The three-term recurrence for shifted Legendre polynomials. -/
private theorem flog_Lg_rec {R : Type*} [CommRing R] (n : ℕ) (x : R) :
    ((n : R) + 2) * Lg (n + 2) x =
      (2 * (n : R) + 3) * (1 - 2 * x) * Lg (n + 1) x - ((n : R) + 1) * Lg n x := by
  rw [flog_Lg_eq (n + 2) (n + 3) (by omega), flog_Lg_eq (n + 1) (n + 3) (by omega),
    flog_Lg_eq n (n + 3) (by omega)]
  have hsplit : (1 - 2 * x) * ∑ k ∈ range (n + 3), (flog_a (n + 1) k : R) * (-x) ^ k =
      ∑ k ∈ range (n + 3), (flog_a (n + 1) k : R) * (-x) ^ k +
        2 * ∑ k ∈ range (n + 3), (flog_a (n + 1) k : R) * (-x) ^ (k + 1) := by
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun k _ => by ring
  have hshift : ∑ k ∈ range (n + 3), (flog_a (n + 1) k : R) * (-x) ^ (k + 1) =
      ∑ k ∈ range (n + 2), (flog_a (n + 1) k : R) * (-x) ^ (k + 1) := by
    rw [sum_range_succ, flog_a_zero_of_lt (by omega : n + 1 < n + 2)]
    simp
  rw [mul_assoc (2 * (n : R) + 3), hsplit, hshift]
  rw [sum_range_succ' _ (n + 2), sum_range_succ' (fun k => (flog_a (n + 1) k : R) * (-x) ^ k),
    sum_range_succ' (fun k => (flog_a n k : R) * (-x) ^ k)]
  simp only [flog_a, Nat.choose_zero_right, add_zero, mul_one, pow_zero, Nat.cast_one]
  have hmain : ((n : R) + 2) * ∑ j ∈ range (n + 2),
        (((n + 2).choose (j + 1) * (n + 2 + (j + 1)).choose (j + 1) : ℕ) : R) * (-x) ^ (j + 1) =
      (2 * (n : R) + 3) * ∑ j ∈ range (n + 2),
        (((n + 1).choose (j + 1) * (n + 1 + (j + 1)).choose (j + 1) : ℕ) : R) * (-x) ^ (j + 1) +
      (2 * (n : R) + 3) * (2 * ∑ j ∈ range (n + 2),
        (((n + 1).choose j * (n + 1 + j).choose j : ℕ) : R) * (-x) ^ (j + 1)) -
      ((n : R) + 1) * ∑ j ∈ range (n + 2),
        (((n).choose (j + 1) * (n + (j + 1)).choose (j + 1) : ℕ) : R) * (-x) ^ (j + 1) := by
    simp only [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun j _ => ?_
    have := flog_rec_coeff_R (R := R) n j
    simp only [flog_a] at this
    linear_combination (-x) ^ (j + 1) * this
  linear_combination hmain

private theorem flog_Q_coe {R : Type*} [CommRing R] (z : R) :
    ((Qp z : Polynomial R) : PowerSeries R) =
      1 - 2 * PowerSeries.C z * PowerSeries.X ^ 2 + PowerSeries.X ^ 4 := by
  rw [← Polynomial.coeToPowerSeries.ringHom_apply]
  simp [Qp, map_sub, map_add, map_mul, map_pow, map_ofNat, Polynomial.coe_C, Polynomial.coe_X]

private theorem flog_lin_coe {R : Type*} [CommRing R] (z : R) :
    ((2 * Polynomial.C z * Polynomial.X - 2 * Polynomial.X ^ 3 : Polynomial R) : PowerSeries R) =
      2 * PowerSeries.C z * PowerSeries.X - 2 * PowerSeries.X ^ 3 := by
  rw [← Polynomial.coeToPowerSeries.ringHom_apply]
  simp [map_sub, map_mul, map_pow, map_ofNat, Polynomial.coe_C, Polynomial.coe_X]


private theorem flog_g_even {R : Type*} [CommRing R] (x : R) (n : ℕ) :
    PowerSeries.coeff (2 * n) (gS x) = Lg n x := by
  simp [gS, PowerSeries.coeff_mk]

private theorem flog_g_odd {R : Type*} [CommRing R] (x : R) (n : ℕ) :
    PowerSeries.coeff (2 * n + 1) (gS x) = 0 := by
  simp [gS, PowerSeries.coeff_mk, Nat.add_mod]

private theorem flog_Lg_zero {R : Type*} [CommRing R] (x : R) : Lg 0 x = 1 := by
  simp [Lg]

private theorem flog_Lg_one {R : Type*} [CommRing R] (x : R) : Lg 1 x = 1 - 2 * x := by
  simp [Lg, sum_range_succ]
  ring


private theorem flog_g_coeff {R : Type*} [CommRing R] (x : R) (j : ℕ) :
    PowerSeries.coeff j (gS x) = if j % 2 = 0 then Lg (j / 2) x else 0 := by
  simp [gS, PowerSeries.coeff_mk]

private theorem flog_ode {R : Type*} [CommRing R] (x : R) :
    (1 - 2 * PowerSeries.C (1 - 2 * x) * PowerSeries.X ^ 2 + PowerSeries.X ^ 4) *
        PowerSeries.derivative (gS x) =
      (2 * PowerSeries.C (1 - 2 * x) * PowerSeries.X - 2 * PowerSeries.X ^ 3) * gS x := by
  ext k
  have e1 : ∀ f : PowerSeries R,
      (1 - 2 * PowerSeries.C (1 - 2 * x) * PowerSeries.X ^ 2 + PowerSeries.X ^ 4) * f =
        f - PowerSeries.C (2 * (1 - 2 * x)) * (PowerSeries.X ^ 2 * f) +
          PowerSeries.X ^ 4 * f := by
    intro f; simp only [map_mul, map_ofNat]; ring
  have e2 : ∀ f : PowerSeries R,
      (2 * PowerSeries.C (1 - 2 * x) * PowerSeries.X - 2 * PowerSeries.X ^ 3) * f =
        PowerSeries.C (2 * (1 - 2 * x)) * (PowerSeries.X ^ 1 * f) -
          PowerSeries.C 2 * (PowerSeries.X ^ 3 * f) := by
    intro f; simp only [map_mul, map_ofNat]; ring
  rw [e1, e2]
  simp only [map_sub, map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul',
    PowerSeries.coeff_derivative]
  rcases Nat.lt_or_ge k 4 with hk | hk
  · simp only [flog_g_coeff]
    interval_cases k
    · simp
    · simp [flog_Lg_zero, flog_Lg_one]; ring
    · simp
    · have := flog_Lg_rec 0 x
      simp [flog_Lg_zero, flog_Lg_one] at this ⊢
      linear_combination 2 * this
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk
    rw [ite_eq_left (by omega : 2 ≤ j + 4), ite_eq_left (by omega : 4 ≤ j + 4),
      ite_eq_left (by omega : 1 ≤ j + 4), ite_eq_left (by omega : 3 ≤ j + 4),
      show j + 4 - 2 = j + 2 by omega, show j + 4 - 4 = j by omega,
      show j + 4 - 1 = j + 3 by omega, show j + 4 - 3 = j + 1 by omega]
    obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' j
    · rw [show 2 * m + 4 + 1 = 2 * (m + 2) + 1 by ring,
        show 2 * m + 2 + 1 = 2 * (m + 1) + 1 by ring]
      simp only [flog_g_odd]
      ring
    · rw [show 2 * m + 1 + 4 + 1 = 2 * (m + 3) by ring,
        show 2 * m + 1 + 2 + 1 = 2 * (m + 2) by ring, show 2 * m + 1 + 1 = 2 * (m + 1) by ring]
      simp only [flog_g_even]
      have := flog_Lg_rec (m + 1) x
      push_cast at this ⊢
      linear_combination 2 * this


private theorem flog_g_const {R : Type*} [CommRing R]
    (x : R) : PowerSeries.constantCoeff (gS x) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, show (0 : ℕ) = 2 * 0 from rfl,
    flog_g_even, flog_Lg_zero]

private theorem flog_dQ {R : Type*} [CommRing R] (z : R) :
    PowerSeries.derivative (1 - 2 * PowerSeries.C z * PowerSeries.X ^ 2 + PowerSeries.X ^ 4 :
      PowerSeries R) = -4 * PowerSeries.C z * PowerSeries.X + 4 * PowerSeries.X ^ 3 := by
  have e : (1 - 2 * PowerSeries.C z * PowerSeries.X ^ 2 + PowerSeries.X ^ 4 : PowerSeries R) =
      1 - PowerSeries.C (2 * z) * PowerSeries.X ^ 2 + PowerSeries.X ^ 4 := by
    simp only [map_mul, map_ofNat]
  rw [e]
  simp only [map_add, map_sub, Derivation.leibniz, Derivation.leibniz_pow,
    PowerSeries.derivative_C, PowerSeries.derivative_X, smul_eq_mul, Derivation.map_one_eq_zero,
    nsmul_eq_mul]
  simp only [map_mul, map_ofNat]
  push_cast
  ring

private theorem flog_curve_sq_cz {R : Type*} [CommRing R] [IsDomain R] [CharZero R] (x : R) :
    (1 - 2 * PowerSeries.C (1 - 2 * x) * PowerSeries.X ^ 2 + PowerSeries.X ^ 4 : PowerSeries R) *
      gS x ^ 2 = 1 := by
  set Q : PowerSeries R := 1 - 2 * PowerSeries.C (1 - 2 * x) * PowerSeries.X ^ 2 +
    PowerSeries.X ^ 4 with hQ
  have hode := flog_ode x
  have hd : PowerSeries.derivative (Q * gS x ^ 2) = 0 := by
    rw [Derivation.leibniz, Derivation.leibniz_pow, hQ, flog_dQ]
    simp only [smul_eq_mul, nsmul_eq_mul]
    rw [← hQ] at hode ⊢
    push_cast
    linear_combination (2 * gS x) * hode
  ext n
  rcases n with _ | k
  · simp [hQ, PowerSeries.coeff_mul, flog_g_const]
  · have h1 := congrArg (PowerSeries.coeff k) hd
    rw [PowerSeries.coeff_derivative, map_zero] at h1
    have hk : ((k : R) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
    simp only [PowerSeries.coeff_one, Nat.succ_ne_zero, ite_false]
    exact (mul_eq_zero.mp h1).resolve_right hk


private theorem flog_Lg_map {S R : Type*} [CommRing S] [CommRing R] (f : S →+* R) (n : ℕ) (s : S) :
    f (Lg n s) = Lg n (f s) := by
  simp [Lg, map_sum, map_mul, map_pow, map_neg, map_natCast]

private theorem flog_gS_map {S R : Type*} [CommRing S] [CommRing R] (f : S →+* R) (s : S) :
    PowerSeries.map f (gS s) = gS (f s) := by
  ext k
  simp only [PowerSeries.coeff_map, flog_g_coeff]
  split_ifs <;> simp [flog_Lg_map]

private theorem flog_curve_sq {R : Type*} [CommRing R] (x : R) :
    (1 - 2 * PowerSeries.C (1 - 2 * x) * PowerSeries.X ^ 2 + PowerSeries.X ^ 4 : PowerSeries R) *
      gS x ^ 2 = 1 := by
  let φ : Polynomial ℤ →+* R := Polynomial.eval₂RingHom (Int.castRingHom R) x
  have hφ : φ Polynomial.X = x := by simp [φ]
  have h := congrArg (PowerSeries.map φ) (flog_curve_sq_cz (Polynomial.X : Polynomial ℤ))
  simpa [map_mul, map_sub, map_add, map_pow, PowerSeries.map_C, PowerSeries.map_X, flog_gS_map,
    map_ofNat, hφ] using h

/-- Lemma 5.1. -/
private theorem curve_g {R : Type*} [CommRing R] (x : R) :
    ((Qp (1 - 2 * x) : Polynomial R) : PowerSeries R) * gS x ^ 2 = 1 ∧
    ((Qp (1 - 2 * x) : Polynomial R) : PowerSeries R) * PowerSeries.derivative (gS x) =
      ((2 * Polynomial.C (1 - 2 * x) * Polynomial.X - 2 * Polynomial.X ^ 3 : Polynomial R) :
        PowerSeries R) * gS x := by
  rw [flog_Q_coe, flog_lin_coe]
  exact ⟨flog_curve_sq x, flog_ode x⟩

private theorem flog_lc_zero {R : Type*} [CommRing R] [IsDomain R] (x : R) : lc x 0 = 0 := by
  simp [lc]

private theorem flog_lc_one {R : Type*} [CommRing R] [IsDomain R] (x : R) : lc x 1 = 1 := by
  simp [lc, flog_Lg_zero]

/-- Agreement below `N` with zero constant terms forces agreement of `coeff N` of `d`-th powers,
`d ≥ 2`. -/
private theorem flog_coeff_pow_eq {R : Type*} [CommRing R] (a b : PowerSeries R)
    (ha : PowerSeries.constantCoeff a = 0) (hb : PowerSeries.constantCoeff b = 0) (N : ℕ)
    (hab : ∀ j < N, PowerSeries.coeff j a = PowerSeries.coeff j b) (d : ℕ) (hd : 2 ≤ d) :
    PowerSeries.coeff N (a ^ d) = PowerSeries.coeff N (b ^ d) := by
  obtain ⟨a1, rfl⟩ := PowerSeries.X_dvd_iff.mpr ha
  obtain ⟨b1, rfl⟩ := PowerSeries.X_dvd_iff.mpr hb
  rw [← sub_eq_zero, ← map_sub]
  rcases N with _ | M
  · rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_sub, mul_pow, mul_pow, map_mul,
      map_mul, map_pow, PowerSeries.constantCoeff_X, zero_pow (by omega)]
    simp
  · have h1 : (PowerSeries.X : PowerSeries R) ^ M ∣ a1 - b1 := by
      rw [PowerSeries.X_pow_dvd_iff]
      intro m hm
      have := hab (m + 1) (by omega)
      rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_succ_X_mul] at this
      rw [map_sub, this, sub_self]
    have h2 : (PowerSeries.X : PowerSeries R) ^ (M + 2) ∣
        (PowerSeries.X * a1) ^ d - (PowerSeries.X * b1) ^ d := by
      rw [mul_pow, mul_pow, ← mul_sub]
      have h3 : (PowerSeries.X : PowerSeries R) ^ (M + 2) ∣ PowerSeries.X ^ d * PowerSeries.X ^ M :=
        by rw [← pow_add]; exact pow_dvd_pow _ (by omega)
      exact h3.trans (mul_dvd_mul_left _ (h1.trans (sub_dvd_pow_sub_pow a1 b1 d)))
    exact (PowerSeries.X_pow_dvd_iff.mp h2) (M + 1) (by omega)

/-- Lemma 5.2(b). -/
private theorem log_inj {R : Type*} [CommRing R] [IsDomain R] [CharZero R] (x : R)
    (a b : PowerSeries R)
    (ha : PowerSeries.constantCoeff a = 0) (hb : PowerSeries.constantCoeff b = 0)
    (h : ∀ N, ∑ d ∈ range (N + 1), lc x d * algebraMap R (FractionRing R)
        (PowerSeries.coeff N (a ^ d)) =
      ∑ d ∈ range (N + 1), lc x d * algebraMap R (FractionRing R) (PowerSeries.coeff N (b ^ d))) :
    a = b := by
  ext N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    rcases N with _ | M
    · rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, ha,
        PowerSeries.coeff_zero_eq_constantCoeff_apply, hb]
    · have hN := h (M + 1)
      rw [sum_range_succ', sum_range_succ', sum_range_succ' _ (M + 1), sum_range_succ' _ M] at hN
      have hrest : ∑ d ∈ range M, lc x (d + 1 + 1) * algebraMap R (FractionRing R)
          (PowerSeries.coeff (M + 1) (a ^ (d + 1 + 1))) =
          ∑ d ∈ range M, lc x (d + 1 + 1) * algebraMap R (FractionRing R)
          (PowerSeries.coeff (M + 1) (b ^ (d + 1 + 1))) := by
        refine sum_congr rfl fun d _ => ?_
        rw [flog_coeff_pow_eq a b ha hb (M + 1) ih (d + 1 + 1) (by omega)]
      rw [hrest, flog_lc_zero, flog_lc_one, zero_add, pow_one, pow_one] at hN
      simp only [zero_mul, add_zero, one_mul, add_right_inj] at hN
      exact IsFractionRing.injective R (FractionRing R) hN


private theorem flog_charZero (R : Type*) [CommRing R] [IsDomain R] [CharZero R] :
    CharZero (FractionRing R) :=
  charZero_of_injective_algebraMap (IsFractionRing.injective R (FractionRing R))

private theorem flog_deriv_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (φ : PowerSeries R) :
    PowerSeries.derivative (PowerSeries.map f φ) =
      PowerSeries.map f (PowerSeries.derivative φ) := by
  ext k
  simp [PowerSeries.coeff_derivative, PowerSeries.coeff_map]

private theorem flog_dlog {R : Type*} [CommRing R] [IsDomain R] [CharZero R] (x : R) :
    PowerSeries.derivative (PowerSeries.mk (lc x)) =
      PowerSeries.map (algebraMap R (FractionRing R)) (gS x) := by
  have := flog_charZero R
  ext k
  rw [PowerSeries.coeff_derivative, PowerSeries.coeff_mk, PowerSeries.coeff_map, flog_g_coeff]
  have hk : ((k : FractionRing R) + 1) ≠ 0 := Nat.cast_add_one_ne_zero k
  unfold lc
  rcases Nat.mod_two_eq_zero_or_one k with h | h
  · rw [ite_eq_left (by omega), ite_eq_left h, show (k + 1 - 1) / 2 = k / 2 by omega]
    push_cast
    field_simp
  · rw [ite_eq_right (by omega), ite_eq_right (by omega), map_zero, zero_mul]


private theorem flog_coeff_subst {R : Type*} [CommRing R] [IsDomain R] (x : R) (us : PowerSeries R)
    (hu0 : PowerSeries.constantCoeff us = 0) (N : ℕ) :
    PowerSeries.coeff N ((PowerSeries.mk (lc x)).subst
        (PowerSeries.map (algebraMap R (FractionRing R)) us)) =
      ∑ d ∈ range (N + 1), lc x d * algebraMap R (FractionRing R) (PowerSeries.coeff N (us ^ d)) :=
    by
  set U := PowerSeries.map (algebraMap R (FractionRing R)) us with hUdef
  have hU : PowerSeries.constantCoeff U = 0 := by
    rw [hUdef, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, hu0, map_zero]
  rw [PowerSeries.coeff_subst' (PowerSeries.HasSubst.of_constantCoeff_zero' hU)]
  rw [finsum_eq_sum_of_support_subset (s := range (N + 1))]
  · refine sum_congr rfl fun d _ => ?_
    rw [PowerSeries.coeff_mk, smul_eq_mul, hUdef, ← map_pow, PowerSeries.coeff_map]
  · intro d hd
    simp only [Function.mem_support] at hd
    simp only [coe_range, Set.mem_Iio]
    by_contra hdN
    apply hd
    have hX : (PowerSeries.X : PowerSeries (FractionRing R)) ^ d ∣ U ^ d :=
      pow_dvd_pow_of_dvd (PowerSeries.X_dvd_iff.mpr hU) d
    rw [(PowerSeries.X_pow_dvd_iff.mp hX) N (by omega), smul_zero]

private theorem flog_eq_of_deriv {K : Type*} [Field K] [CharZero K] (f g : PowerSeries K)
    (h0 : PowerSeries.constantCoeff f = PowerSeries.constantCoeff g)
    (hd : PowerSeries.derivative f = PowerSeries.derivative g) : f = g := by
  ext k
  rcases k with _ | k
  · simpa using h0
  · have h1 := congrArg (PowerSeries.coeff k) hd
    rw [PowerSeries.coeff_derivative, PowerSeries.coeff_derivative] at h1
    exact mul_right_cancel₀ (Nat.cast_add_one_ne_zero k) h1


/-- Lemma 5.2(a), coefficientwise. -/
private theorem log_mul {R : Type*} [CommRing R] [IsDomain R] [CharZero R] (x : R)
    (us ys : PowerSeries R) (n : ℤ)
    (hu0 : PowerSeries.constantCoeff us = 0) (hy0 : PowerSeries.constantCoeff ys = 1)
    (hcurve : ys ^ 2 = ((Qp (1 - 2 * x) : Polynomial R).eval₂ PowerSeries.C us))
    (hder : PowerSeries.derivative us = (n : PowerSeries R) * gS x * ys) (N : ℕ) :
    ∑ d ∈ range (N + 1), lc x d * algebraMap R (FractionRing R) (PowerSeries.coeff N (us ^ d)) =
      n * lc x N := by
  have := flog_charZero R
  set ι := algebraMap R (FractionRing R) with hι
  set U := PowerSeries.map ι us with hUdef
  set Y := PowerSeries.map ι ys with hYdef
  set G := PowerSeries.map ι (gS x) with hGdef
  set ℓ : PowerSeries (FractionRing R) := PowerSeries.mk (lc x) with hℓ
  set c : FractionRing R := ι (1 - 2 * x) with hc
  have hU : PowerSeries.constantCoeff U = 0 := by
    rw [hUdef, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, hu0, map_zero]
  have hs : PowerSeries.HasSubst U := PowerSeries.HasSubst.of_constantCoeff_zero' hU
  have hcurveK : Y ^ 2 = 1 - 2 * PowerSeries.C c * U ^ 2 + U ^ 4 := by
    have h := congrArg (PowerSeries.map ι) hcurve
    simpa [hYdef, hUdef, Qp, Polynomial.eval₂_add, Polynomial.eval₂_sub, Polynomial.eval₂_mul,
      map_pow, PowerSeries.map_C, hc, map_ofNat] using h
  have hQG : (1 - 2 * PowerSeries.C c * PowerSeries.X ^ 2 + PowerSeries.X ^ 4) * G ^ 2 = 1 := by
    have h := congrArg (PowerSeries.map ι) (flog_curve_sq x)
    simpa [hGdef, map_mul, map_sub, map_add, map_pow, PowerSeries.map_C, PowerSeries.map_X, hc,
      map_ofNat] using h
  have hsub : (1 - 2 * PowerSeries.C c * U ^ 2 + U ^ 4) * (G.subst U) ^ 2 = 1 := by
    have e : ∀ V : PowerSeries (FractionRing R),
        (1 - 2 * PowerSeries.C c * V ^ 2 + V ^ 4) = 1 - (2 * c) • V ^ 2 + V ^ 4 := by
      intro V
      rw [PowerSeries.smul_eq_C_mul, map_mul, map_ofNat]
    rw [e] at hQG
    rw [e]
    have h := congrArg (PowerSeries.substAlgHom hs) hQG
    simp only [map_mul, map_sub, map_add, map_pow, map_one, map_smul,
      PowerSeries.substAlgHom_X, PowerSeries.coe_substAlgHom] at h
    exact h
  have hYG2 : (Y * G.subst U) ^ 2 = 1 := by rw [mul_pow, hcurveK, hsub]
  have hconst : PowerSeries.constantCoeff (Y * G.subst U) = 1 := by
    rw [map_mul]
    have h1 : PowerSeries.constantCoeff Y = 1 := by
      rw [hYdef, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
        PowerSeries.coeff_zero_eq_constantCoeff_apply, hy0, map_one]
    have h2 : PowerSeries.constantCoeff (G.subst U) = 1 := by
      have := PowerSeries.constantCoeff_subst_of_constantCoeff_zero hU G
      rw [show PowerSeries.constantCoeff (G.subst U) =
        MvPowerSeries.constantCoeff (G.subst U) from rfl, this]
      rw [hGdef, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
        PowerSeries.coeff_zero_eq_constantCoeff_apply, flog_g_const, map_one,
        Algebra.algebraMap_self, RingHom.id_apply]
    rw [h1, h2, mul_one]
  have hYG : Y * G.subst U = 1 := by
    have hfac : (Y * G.subst U - 1) * (Y * G.subst U + 1) = 0 := by
      linear_combination hYG2
    rcases mul_eq_zero.mp hfac with h | h
    · exact sub_eq_zero.mp h
    · exfalso
      have h' := congrArg PowerSeries.constantCoeff h
      rw [map_add, map_one, hconst, map_zero] at h'
      exact two_ne_zero (one_add_one_eq_two.symm.trans h')
  have hdU : PowerSeries.derivative U = (n : PowerSeries (FractionRing R)) * G * Y := by
    rw [hUdef, flog_deriv_map, hder, map_mul, map_mul, map_intCast]
  have hD : PowerSeries.derivative (ℓ.subst U) =
      PowerSeries.derivative ((n : FractionRing R) • ℓ) := by
    rw [PowerSeries.derivative_subst hs, hℓ, flog_dlog, ← hGdef, hdU, Derivation.map_smul,
      flog_dlog, ← hGdef, PowerSeries.smul_eq_C_mul, map_intCast]
    linear_combination ((n : PowerSeries (FractionRing R)) * G) * hYG
  have hEq : ℓ.subst U = (n : FractionRing R) • ℓ := by
    apply flog_eq_of_deriv _ _ _ hD
    rw [show PowerSeries.constantCoeff (ℓ.subst U) =
      MvPowerSeries.constantCoeff (ℓ.subst U) from rfl,
      PowerSeries.constantCoeff_subst_of_constantCoeff_zero hU]
    simp [hℓ, flog_lc_zero, PowerSeries.smul_eq_C_mul]
  have hN := congrArg (PowerSeries.coeff N) hEq
  rw [flog_coeff_subst x us hu0 N] at hN
  rw [hN, map_smul, hℓ, PowerSeries.coeff_mk, smul_eq_mul]

private theorem flog_coe_two {R : Type*} [CommRing R] :
    ((2 : Polynomial R) : PowerSeries R) = 2 := by
  rw [← Polynomial.coeToPowerSeries.ringHom_apply, map_ofNat]

private theorem flog_coe_nat {R : Type*} [CommRing R] (n : ℕ) :
    ((n : Polynomial R) : PowerSeries R) = n := by
  rw [← Polynomial.coeToPowerSeries.ringHom_apply, map_natCast]

/-- The logarithm identity `ℓ([n] u) = n ℓ(u)` for odd `n`, `[n] u = A_n / B_n`. -/
private theorem lad_log {R : Type*} [CommRing R] [IsDomain R] [CharZero R] (x : R) (n : ℕ)
    (hn : n % 2 = 1) (h : PowerSeries R)
    (hab : ((lad (1 - 2 * x) n).1 : PowerSeries R) =
      ((lad (1 - 2 * x) n).2.1 : PowerSeries R) * h)
    (N : ℕ) :
    ∑ d ∈ range (N + 1), lc x d * algebraMap R (FractionRing R) (PowerSeries.coeff N (h ^ d)) =
      n * lc x N := by
  set z : R := 1 - 2 * x with hz
  have hn1 : 1 ≤ n := by omega
  obtain ⟨hA0, hB0, hC0⟩ := lad_const z n hn1
  obtain ⟨hcur, hW⟩ := (lad_ident z n hn1).1 hn
  set A := (lad z n).1 with hAdef
  set B := (lad z n).2.1 with hBdef
  set Cc := (lad z n).2.2 with hCdef
  obtain ⟨a, ha⟩ : ∃ a : PowerSeries R, a = (A : PowerSeries R) := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : PowerSeries R, b = (B : PowerSeries R) := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c : PowerSeries R, c = (Cc : PowerSeries R) := ⟨_, rfl⟩
  rw [← ha, ← hb] at hab
  set g := gS x with hg
  set Q : PowerSeries R := 1 - 2 * PowerSeries.C z * PowerSeries.X ^ 2 + PowerSeries.X ^ 4
    with hQ
  have hbc : PowerSeries.constantCoeff b = ((1 : Rˣ) : R) := by
    rw [hb, Polynomial.constantCoeff_coe, hB0, Units.val_one]
  have hgc : PowerSeries.constantCoeff g = ((1 : Rˣ) : R) := by
    rw [hg, flog_g_const, Units.val_one]
  set binv := PowerSeries.invOfUnit b 1 with hbinv
  set ginv := PowerSeries.invOfUnit g 1 with hginv
  have hbb : b * binv = 1 := PowerSeries.mul_invOfUnit b 1 hbc
  have hgg : g * ginv = 1 := PowerSeries.mul_invOfUnit g 1 hgc
  have hh : h = a * binv := by
    rw [hab, mul_comm b h, mul_assoc, hbb, mul_one]
  have hQg : Q * g ^ 2 = 1 := flog_curve_sq x
  have hQc : Q * c ^ 2 = b ^ 4 - 2 * PowerSeries.C z * a ^ 2 * b ^ 2 + a ^ 4 := by
    have := congrArg (fun p : Polynomial R => (p : PowerSeries R)) hcur
    simp only [Polynomial.coe_mul, Polynomial.coe_pow, Polynomial.coe_sub, Polynomial.coe_add,
      flog_Q_coe, flog_coe_two, Polynomial.coe_C] at this
    rw [hQ, hc, this, ha, hb]
  have hWc : PowerSeries.derivative a * b - a * PowerSeries.derivative b =
      (n : PowerSeries R) * c := by
    rw [ha, hb, hc, PowerSeries.derivative_coe, PowerSeries.derivative_coe]
    have := congrArg (fun p : Polynomial R => (p : PowerSeries R)) hW
    simpa [Polynomial.coe_mul, Polynomial.coe_sub, flog_coe_nat] using this
  have hginv2 : ginv ^ 2 = Q := by
    linear_combination (-(ginv ^ 2)) * hQg + Q * (g * ginv + 1) * hgg
  have hDb : PowerSeries.derivative b * binv + b * PowerSeries.derivative binv = 0 := by
    have := congrArg PowerSeries.derivative hbb
    rw [Derivation.leibniz, Derivation.map_one_eq_zero, smul_eq_mul, smul_eq_mul] at this
    linear_combination this
  have hu0 : PowerSeries.constantCoeff h = 0 := by
    rw [hh, map_mul, ha, Polynomial.constantCoeff_coe, hA0, zero_mul]
  have hy0 : PowerSeries.constantCoeff (ginv * c * binv ^ 2) = 1 := by
    rw [map_mul, map_mul, map_pow, hginv, hbinv, PowerSeries.constantCoeff_invOfUnit,
      PowerSeries.constantCoeff_invOfUnit, hc, Polynomial.constantCoeff_coe, hC0]
    simp
  have hcurve : (ginv * c * binv ^ 2) ^ 2 =
      ((Qp (1 - 2 * x) : Polynomial R).eval₂ PowerSeries.C h) := by
    rw [← hz]
    simp only [Qp, Polynomial.eval₂_add, Polynomial.eval₂_sub, Polynomial.eval₂_mul,
      Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_C, Polynomial.eval₂_one,
      Polynomial.eval₂_ofNat]
    rw [hh]
    linear_combination c ^ 2 * binv ^ 4 * hginv2 + binv ^ 4 * hQc +
      ((b * binv) ^ 3 + (b * binv) ^ 2 + b * binv + 1 -
        2 * PowerSeries.C z * a ^ 2 * binv ^ 2 * (b * binv + 1)) * hbb
  have hder : PowerSeries.derivative h =
      ((n : ℤ) : PowerSeries R) * gS x * (ginv * c * binv ^ 2) := by
    rw [hh, Derivation.leibniz, smul_eq_mul, smul_eq_mul, ← hg]
    push_cast
    linear_combination binv ^ 2 * hWc - PowerSeries.derivative a * binv * hbb -
      a * PowerSeries.derivative binv * hbb + a * binv * hDb -
      (n : PowerSeries R) * c * binv ^ 2 * hgg
  have := log_mul x h (ginv * c * binv ^ 2) (n : ℤ) hu0 hy0 hcurve hder N
  rw [this]
  push_cast
  rfl


end FormalLogarithm

section Reflection

open Finset Polynomial

private theorem refl_lad_even {R : Type*} [CommRing R] (z : R) (m : ℕ) (hm : 1 ≤ m) :
    lad z (2 * m) = if m % 2 = 1 then dblOdd z (lad z m) else dblEven z (lad z m) := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  rw [show 2 * (k + 1) = 2 * k + 2 by ring, lad]
  have h1 : (2 * k + 2) % 2 = 0 := by omega
  have h2 : (2 * k + 2) / 2 = k + 1 := by omega
  simp only [h1, h2, ite_true]

private theorem refl_lad_odd {R : Type*} [CommRing R] (z : R) (m : ℕ) (hm : 1 ≤ m) :
    lad z (2 * m + 1) = if m % 2 = 1 then addStep z (lad z m) (lad z (m + 1))
      else addStep z (lad z (m + 1)) (lad z m) := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by ring, lad]
  have h1 : (2 * k + 1 + 2) % 2 = 1 := by omega
  have h2 : (2 * k + 1 + 1) / 2 = k + 1 := by omega
  simp only [h1, h2, ite_false, one_ne_zero]

section ODE
open PowerSeries

/-- Uniqueness of power-series solutions of `w' = c g y_w`, `y_w² = 1 − 2 z w² + w⁴` with
initial conditions `w(0) = 0` and `y_w(0) = 1` over a characteristic-zero integral domain. -/
private theorem refl_ode_unique {R : Type*} [CommRing R] [IsDomain R] [CharZero R] (z c : R)
    (g a b ya yb : PowerSeries R) (ha : constantCoeff a = 0) (hb : constantCoeff b = 0)
    (hya : constantCoeff ya = 1) (hyb : constantCoeff yb = 1)
    (hca : ya ^ 2 = 1 - 2 * PowerSeries.C z * a ^ 2 + a ^ 4)
    (hcb : yb ^ 2 = 1 - 2 * PowerSeries.C z * b ^ 2 + b ^ 4)
    (hda : d⁄dX a = PowerSeries.C c * g * ya) (hdb : d⁄dX b = PowerSeries.C c * g * yb) :
    a = b := by
  have hX : (PowerSeries.X : PowerSeries R) ≠ 0 := PowerSeries.X_ne_zero
  have key : ∀ k : ℕ, PowerSeries.X ^ (k + 1) ∣ a - b ∧ PowerSeries.X ^ k ∣ ya - yb := by
    intro k
    induction k with
    | zero =>
      refine ⟨?_, by simp⟩
      rw [zero_add, pow_one, PowerSeries.X_dvd_iff]
      simp [ha, hb]
    | succ k ih =>
      have hd : PowerSeries.X ^ (k + 1) ∣ ya - yb := by
        obtain ⟨d', hd'⟩ := ih.2
        have hprod : (ya - yb) * (ya + yb) = (a - b) *
            (-2 * PowerSeries.C z * (a + b) + (a + b) * (a ^ 2 + b ^ 2)) := by
          linear_combination hca - hcb
        have h1 : PowerSeries.X ^ (k + 1) ∣ (ya - yb) * (ya + yb) := by
          rw [hprod]; exact dvd_mul_of_dvd_left ih.1 _
        rw [hd', pow_succ, mul_assoc] at h1
        have h2 : PowerSeries.X ∣ d' * (ya + yb) :=
          (mul_dvd_mul_iff_left (pow_ne_zero k hX)).mp h1
        rw [PowerSeries.X_dvd_iff, map_mul, map_add, hya, hyb] at h2
        have h3 : constantCoeff d' = 0 := by
          rcases mul_eq_zero.mp h2 with h | h
          · exact h
          · exfalso; norm_num at h
        rw [hd', pow_succ]
        exact mul_dvd_mul_left _ (PowerSeries.X_dvd_iff.mpr h3)
      refine ⟨?_, hd⟩
      have hder : d⁄dX (a - b) = PowerSeries.C c * g * (ya - yb) := by
        rw [map_sub, hda, hdb]; ring
      have hdd : PowerSeries.X ^ (k + 1) ∣ d⁄dX (a - b) := by
        rw [hder]; exact dvd_mul_of_dvd_right hd _
      rw [PowerSeries.X_pow_dvd_iff] at hdd ⊢
      intro m hm
      rcases m with _ | j
      · simp [ha, hb]
      · have h4 := hdd j (by omega)
        rw [PowerSeries.coeff_derivative] at h4
        rcases mul_eq_zero.mp h4 with h | h
        · exact h
        · exfalso
          have : ((j : R) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero j
          exact this h
  ext m
  have := (PowerSeries.X_pow_dvd_iff.mp (key m).1) m (by omega)
  rw [map_sub, sub_eq_zero] at this
  exact this

end ODE

section Series
open PowerSeries

private theorem refl_dmul {R : Type*} [CommRing R] (f h : PowerSeries R) :
    d⁄dX (f * h) = d⁄dX f * h + f * d⁄dX h := by
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]; ring

private theorem refl_gS_cc {R : Type*} [CommRing R] (x : R) : constantCoeff (gS x) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, gS, PowerSeries.coeff_mk]
  simp [Lg]


private theorem refl_two_ne (R : Type*) [CommRing R] [IsDomain R] [CharZero R] :
    (2 : PowerSeries R) ≠ 0 := by
  intro h
  have := congrArg PowerSeries.constantCoeff h
  rw [map_ofNat, map_zero] at this
  exact two_ne_zero this

private theorem refl_inv {R : Type*} [CommRing R] (B : PowerSeries R) (hB : constantCoeff B = 1) :
    B * invOfUnit B 1 = 1 := mul_invOfUnit B 1 (by simp [hB])

private theorem refl_dinv {R : Type*} [CommRing R] (B Bi : PowerSeries R) (hB : B * Bi = 1) :
    d⁄dX Bi = -(d⁄dX B) * Bi ^ 2 := by
  have h := congrArg (d⁄dX) hB
  rw [refl_dmul, PowerSeries.derivative_one] at h
  linear_combination Bi * h - (d⁄dX Bi) * hB

/-- Odd index: `(u_n, y_n) = (A/B, y C/B²)` lies on the curve and `u_n' = n g y_n`. -/
private theorem refl_odd_alg {R : Type*} [CommRing R] (z : R) (n : R)
    (Q g y A B Cc Bi : PowerSeries R)
    (hgy : g * y = 1) (hy : y ^ 2 = Q) (hB : B * Bi = 1)
    (hcur : Q * Cc ^ 2 = B ^ 4 - 2 * PowerSeries.C z * A ^ 2 * B ^ 2 + A ^ 4)
    (hW : d⁄dX A * B - A * d⁄dX B = PowerSeries.C n * Cc) :
    (y * Cc * Bi ^ 2) ^ 2 = 1 - 2 * PowerSeries.C z * (A * Bi) ^ 2 + (A * Bi) ^ 4 ∧
    d⁄dX (A * Bi) = PowerSeries.C n * g * (y * Cc * Bi ^ 2) := by
  have hdBi := refl_dinv B Bi hB
  constructor
  · linear_combination Cc ^ 2 * Bi ^ 4 * hy + Bi ^ 4 * hcur +
      ((B * Bi) ^ 3 + (B * Bi) ^ 2 + B * Bi + 1 -
        2 * PowerSeries.C z * A ^ 2 * Bi ^ 2 * (B * Bi + 1)) * hB
  · rw [refl_dmul]
    linear_combination A * hdBi + (-(PowerSeries.C n) * Cc * Bi ^ 2) * hgy + Bi ^ 2 * hW +
      (-(d⁄dX A) * Bi) * hB

/-- Even index: `(u_n, y_n) = (y A/B, C/B²)` lies on the curve and `u_n' = n g y_n`. -/
private theorem refl_even_alg {R : Type*} [CommRing R] [IsDomain R] [CharZero R] (z : R) (n : R)
    (Q g y A B Cc Bi : PowerSeries R)
    (hgy : g * y = 1) (hy : y ^ 2 = Q) (hB : B * Bi = 1)
    (hcur : Cc ^ 2 = B ^ 4 - 2 * PowerSeries.C z * Q * A ^ 2 * B ^ 2 + Q ^ 2 * A ^ 4)
    (hW : d⁄dX Q * A * B + 2 * Q * (d⁄dX A * B - A * d⁄dX B) = 2 * PowerSeries.C n * Cc) :
    (Cc * Bi ^ 2) ^ 2 = 1 - 2 * PowerSeries.C z * (y * A * Bi) ^ 2 + (y * A * Bi) ^ 4 ∧
    d⁄dX (y * A * Bi) = PowerSeries.C n * g * (Cc * Bi ^ 2) := by
  have hdBi := refl_dinv B Bi hB
  have hyQ : y = Q * g := by linear_combination (-y) * hgy + g * hy
  have hdy : 2 * y * d⁄dX y = d⁄dX Q := by
    rw [← hy, pow_two, refl_dmul]; ring
  have hdy2 : 2 * d⁄dX y = d⁄dX Q * g := by
    linear_combination g * hdy - 2 * d⁄dX y * hgy
  constructor
  · linear_combination Bi ^ 4 * hcur +
      (2 * PowerSeries.C z * A ^ 2 * Bi ^ 2 - A ^ 4 * Bi ^ 4 * (y ^ 2 + Q)) * hy +
      ((B * Bi) ^ 3 + (B * Bi) ^ 2 + B * Bi + 1 -
        2 * PowerSeries.C z * Q * A ^ 2 * Bi ^ 2 * (B * Bi + 1)) * hB
  · have h2 : (2 : PowerSeries R) * d⁄dX (y * A * Bi) =
        2 * (PowerSeries.C n * g * (Cc * Bi ^ 2)) := by
      rw [refl_dmul, refl_dmul]
      linear_combination (A * Bi) * hdy2 + (2 * y * A) * hdBi +
        (2 * d⁄dX A * Bi - 2 * A * d⁄dX B * Bi ^ 2) * hyQ + (g * Bi ^ 2) * hW -
        (d⁄dX Q * g * A * Bi + 2 * Q * g * d⁄dX A * Bi) * hB
    exact mul_left_cancel₀ (refl_two_ne R) h2

end Series

section AddLaw

/-- Lemma 5.3, curve part: `Y² = D⁴ - 2zN²D² + N⁴` modulo the two curve relations. -/
private theorem refl_add_curve {S : Type*} [CommRing S] (z u1 u2 y1 y2 : S)
    (h1 : y1 ^ 2 = 1 - 2 * z * u1 ^ 2 + u1 ^ 4) (h2 : y2 ^ 2 = 1 - 2 * z * u2 ^ 2 + u2 ^ 4) :
    ((1 + u1 ^ 2 * u2 ^ 2) * (y1 * y2 - 2 * z * u1 * u2) + 2 * u1 * u2 * (u1 ^ 2 + u2 ^ 2)) ^ 2 =
      (1 - u1 ^ 2 * u2 ^ 2) ^ 4 - 2 * z * (u1 * y2 + u2 * y1) ^ 2 * (1 - u1 ^ 2 * u2 ^ 2) ^ 2 +
        (u1 * y2 + u2 * y1) ^ 4 := by
  linear_combination ((y2^2) + (2*u2^2*z) + (-u2^4) + (-u2^4*y1^2) + (-4*u1*u2^3*y1*y2) +
      (-4*u1^2*u2^2*y2^2) + (-2*u1^2*u2^4*z) + (-u1^4*u2^4) + (u1^4*u2^4*y2^2) +
      (2*u1^4*u2^6*z)) * h1 + ((1) + (-4*u1^2*u2^2) + (-4*u1^3*u2*y1*y2) + (-u1^4*y2^2) +
      (6*u1^4*u2^2*z) + (-4*u1^6*u2^2) + (u1^8*u2^4)) * h2

/-- Lemma 5.3, derivative part. -/
private theorem refl_add_der {S : Type*} [CommRing S] (z n1 n2 g u1 u2 y1 y2 du1 du2 dy1 dy2 : S)
    (h1 : y1 ^ 2 = 1 - 2 * z * u1 ^ 2 + u1 ^ 4) (h2 : y2 ^ 2 = 1 - 2 * z * u2 ^ 2 + u2 ^ 4)
    (hu1 : du1 = n1 * g * y1) (hu2 : du2 = n2 * g * y2)
    (hy1 : dy1 = 2 * n1 * g * u1 * (u1 ^ 2 - z)) (hy2 : dy2 = 2 * n2 * g * u2 * (u2 ^ 2 - z)) :
    (du1 * y2 + u1 * dy2 + du2 * y1 + u2 * dy1) * (1 - u1 ^ 2 * u2 ^ 2) -
        (u1 * y2 + u2 * y1) * (-(2 * u1 * du1 * u2 ^ 2 + 2 * u1 ^ 2 * u2 * du2)) =
      (n1 + n2) * g *
        ((1 + u1 ^ 2 * u2 ^ 2) * (y1 * y2 - 2 * z * u1 * u2) +
          2 * u1 * u2 * (u1 ^ 2 + u2 ^ 2)) := by
  subst hu1 hu2 hy1 hy2
  linear_combination (2 * g * u1 * u2 * n2 * u1 ^ 2) * h2 + (2 * g * u1 * u2 * n1 * u2 ^ 2) * h1

end AddLaw

section DY
open PowerSeries

/-- From the curve equation and `u' = c g y`, the derivative `y' = 2 c g u (u² - z)`. -/
private theorem refl_dy {R : Type*} [CommRing R] [IsDomain R] [CharZero R] (z c : R)
    (g u y : PowerSeries R) (hy0 : constantCoeff y = 1)
    (hc : y ^ 2 = 1 - 2 * PowerSeries.C z * u ^ 2 + u ^ 4)
    (hd : d⁄dX u = PowerSeries.C c * g * y) :
    d⁄dX y = 2 * PowerSeries.C c * g * u * (u ^ 2 - PowerSeries.C z) := by
  have h := congrArg (d⁄dX) hc
  have e1 : d⁄dX (y ^ 2) = 2 * y * d⁄dX y := by rw [pow_two, refl_dmul]; ring
  have e2 : d⁄dX (1 - 2 * PowerSeries.C z * u ^ 2 + u ^ 4 : PowerSeries R) =
      (-4 * PowerSeries.C z * u + 4 * u ^ 3) * d⁄dX u := by
    have hu2 : d⁄dX (u ^ 2) = 2 * u * d⁄dX u := by rw [pow_two, refl_dmul]; ring
    have hu4 : d⁄dX (u ^ 4) = 4 * u ^ 3 * d⁄dX u := by
      rw [show u ^ 4 = u ^ 2 * u ^ 2 by ring, refl_dmul, hu2]; ring
    rw [map_add, map_sub, PowerSeries.derivative_one, refl_dmul, hu2, hu4]
    have : d⁄dX (2 * PowerSeries.C z : PowerSeries R) = 0 := by
      rw [show (2 * PowerSeries.C z : PowerSeries R) = PowerSeries.C (2 * z) by
        rw [map_mul, map_ofNat]]
      exact PowerSeries.derivative_C
    rw [this]; ring
  rw [e1, e2, hd] at h
  have hy : y ≠ 0 := by
    intro h0; rw [h0, map_zero] at hy0; exact zero_ne_one hy0
  have h3 : (2 * y) * d⁄dX y =
      (2 * y) * (2 * PowerSeries.C c * g * u * (u ^ 2 - PowerSeries.C z)) := by
    linear_combination h
  exact mul_left_cancel₀ (mul_ne_zero (refl_two_ne R) hy) h3

end DY

section Diff
open PowerSeries

/-- Lemma 5.6 at the level of power series: the difference `[o] ⊖ [e]` equals `s u`. -/
private theorem refl_diff_series {R : Type*} [CommRing R] [IsDomain R] [CharZero R] (z o e s : R)
    (hs : s = o - e) (hs2 : s ^ 2 = 1) (g y uo yo ue ye : PowerSeries R) (hgy : g * y = 1)
    (hy0 : constantCoeff y = 1)
    (hy : y ^ 2 = 1 - 2 * PowerSeries.C z * PowerSeries.X ^ 2 + PowerSeries.X ^ 4)
    (huo : constantCoeff uo = 0) (hyo : constantCoeff yo = 1)
    (hue : constantCoeff ue = 0) (hye : constantCoeff ye = 1)
    (hco : yo ^ 2 = 1 - 2 * PowerSeries.C z * uo ^ 2 + uo ^ 4)
    (hce : ye ^ 2 = 1 - 2 * PowerSeries.C z * ue ^ 2 + ue ^ 4)
    (hdo : d⁄dX uo = PowerSeries.C o * g * yo) (hde : d⁄dX ue = PowerSeries.C e * g * ye) :
    uo * ye - ue * yo = PowerSeries.C s * PowerSeries.X * (1 - uo ^ 2 * ue ^ 2) := by
  have dyo := refl_dy z o g uo yo hyo hco hdo
  have dye := refl_dy z e g ue ye hye hce hde
  set D : PowerSeries R := 1 - uo ^ 2 * ue ^ 2 with hDdef
  have hD0 : constantCoeff D = 1 := by simp [hDdef, huo, hue]
  set Di := invOfUnit D 1
  have hDi : D * Di = 1 := refl_inv D hD0
  have hDi0 : constantCoeff Di = 1 := by
    have := congrArg PowerSeries.constantCoeff hDi
    rw [map_mul, hD0, one_mul, map_one] at this
    exact this
  have h2 : ye ^ 2 = 1 - 2 * PowerSeries.C z * (-ue) ^ 2 + (-ue) ^ 4 := by rw [hce]; ring
  have hadd := refl_add_curve (PowerSeries.C z) uo (-ue) yo ye hco h2
  have hder := refl_add_der (PowerSeries.C z) (PowerSeries.C o) (-PowerSeries.C e) g uo (-ue)
    yo ye (d⁄dX uo) (d⁄dX (-ue)) (d⁄dX yo) (d⁄dX ye) hco h2 hdo
    (by rw [map_neg, hde]; ring) dyo (by rw [dye]; ring)
  set N : PowerSeries R := uo * ye + -ue * yo with hNdef
  set Y : PowerSeries R := (1 + uo ^ 2 * (-ue) ^ 2) * (yo * ye - 2 * PowerSeries.C z * uo * -ue) +
    2 * uo * -ue * (uo ^ 2 + (-ue) ^ 2) with hYdef
  have hN0 : constantCoeff N = 0 := by simp [hNdef, huo, hue]
  have hY0 : constantCoeff Y = 1 := by simp [hYdef, huo, hue, hyo, hye]
  have hUc : (Y * Di ^ 2) ^ 2 = 1 - 2 * PowerSeries.C z * (N * Di) ^ 2 + (N * Di) ^ 4 := by
    linear_combination Di ^ 4 * hadd + ((D * Di) ^ 3 + (D * Di) ^ 2 + D * Di + 1 -
      2 * PowerSeries.C z * N ^ 2 * Di ^ 2 * (D * Di + 1)) * hDi
  have hdDi := refl_dinv D Di hDi
  have hdN : d⁄dX N = d⁄dX uo * ye + uo * d⁄dX ye + d⁄dX (-ue) * yo + -ue * d⁄dX yo := by
    rw [hNdef, map_add, refl_dmul, refl_dmul]; ring
  have hdD : d⁄dX D = -(2 * uo * d⁄dX uo * (-ue) ^ 2 + 2 * uo ^ 2 * -ue * d⁄dX (-ue)) := by
    rw [hDdef, map_sub, PowerSeries.derivative_one, refl_dmul, pow_two, pow_two, refl_dmul,
      refl_dmul, map_neg]
    ring
  have hCs : PowerSeries.C s = PowerSeries.C o + -PowerSeries.C e := by rw [hs, map_sub]; ring
  have hUd : d⁄dX (N * Di) = PowerSeries.C s * g * (Y * Di ^ 2) := by
    rw [refl_dmul, hdDi]
    rw [← hdN, ← hdD] at hder
    linear_combination Di ^ 2 * hder - d⁄dX N * Di * hDi - g * Y * Di ^ 2 * hCs +
      d⁄dX N * Di ^ 2 * hDdef
  have hb2 : y ^ 2 = 1 - 2 * PowerSeries.C z * (PowerSeries.C s * PowerSeries.X) ^ 2 +
      (PowerSeries.C s * PowerSeries.X) ^ 4 := by
    have hc2 : PowerSeries.C s ^ 2 = (1 : PowerSeries R) := by rw [← map_pow, hs2, map_one]
    rw [hy]
    linear_combination (2 * PowerSeries.C z * PowerSeries.X ^ 2 -
      PowerSeries.X ^ 4 * (PowerSeries.C s ^ 2 + 1)) * hc2
  have hbd : d⁄dX (PowerSeries.C s * PowerSeries.X) = PowerSeries.C s * g * y := by
    rw [PowerSeries.derivative_C_mul_X]; linear_combination (-PowerSeries.C s) * hgy
  have hUeq := refl_ode_unique z s g (N * Di) (PowerSeries.C s * PowerSeries.X) (Y * Di ^ 2) y
    (by simp [hN0]) (by simp) (by simp [hY0, hDi0]) hy0 hUc hb2 hUd hbd
  linear_combination D * hUeq - N * hDi

end Diff

section Consec
open PowerSeries

private theorem refl_cc_coe {R : Type*} [CommRing R] (f : R[X]) :
    PowerSeries.constantCoeff (f : PowerSeries R) = f.coeff 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, Polynomial.coeff_coe]

private theorem refl_coe_two {R : Type*} [CommRing R] :
    ((2 : R[X]) : PowerSeries R) = 2 := by
  have := map_ofNat (Polynomial.coeToPowerSeries.ringHom (R := R)) 2
  simpa using this

private theorem refl_coe_nat {R : Type*} [CommRing R] (n : ℕ) :
    ((n : R[X]) : PowerSeries R) = PowerSeries.C (n : R) := by
  have := map_natCast (Polynomial.coeToPowerSeries.ringHom (R := R)) n
  simp only [Polynomial.coeToPowerSeries.ringHom_apply] at this
  rw [this, map_natCast]

private theorem refl_Qs {R : Type*} [CommRing R] (z : R) :
    ((Qp z : R[X]) : PowerSeries R) =
      1 - 2 * PowerSeries.C z * PowerSeries.X ^ 2 + PowerSeries.X ^ 4 := by
  simp [Qp, refl_coe_two]

/-- Lemma 5.6 (consecutive difference identity) for the ladder polynomials. -/
private theorem refl_consec {R : Type*} [CommRing R] [IsDomain R] [CharZero R] (x z : R)
    (hz : z = 1 - 2 * x) (o e : ℕ) (ho : o % 2 = 1) (he : e % 2 = 0) (he1 : 1 ≤ e) (s : R)
    (hs : s = (o : R) - e) (hs2 : s ^ 2 = 1) :
    (lad z o).1 * (lad z o).2.1 * (lad z e).2.2 -
        Qp z * (lad z e).1 * (lad z e).2.1 * (lad z o).2.2 =
      Polynomial.C s * Polynomial.X * ((lad z o).2.1 ^ 2 * (lad z e).2.1 ^ 2 -
        Qp z * (lad z o).1 ^ 2 * (lad z e).1 ^ 2) := by
  have ho1 : 1 ≤ o := by omega
  obtain ⟨ca0, cb0, cc0⟩ := lad_const z o ho1
  obtain ⟨ea0, eb0, ec0⟩ := lad_const z e he1
  obtain ⟨hco, hWo⟩ := (lad_ident z o ho1).1 ho
  obtain ⟨hce, hWe⟩ := (lad_ident z e he1).2 he
  set Ao := (lad z o).1
  set Bo := (lad z o).2.1
  set Co := (lad z o).2.2
  set Ae := (lad z e).1
  set Be := (lad z e).2.1
  set Ce := (lad z e).2.2
  set g := gS x with hgdef
  have hg0 : PowerSeries.constantCoeff g = 1 := refl_gS_cc x
  set y := invOfUnit g 1
  have hgy : g * y = 1 := refl_inv g hg0
  have hy0 : PowerSeries.constantCoeff y = 1 := by
    simp [y, PowerSeries.constantCoeff_invOfUnit]
  set Q : PowerSeries R := ((Qp z : R[X]) : PowerSeries R) with hQdef
  have hcurve : Q * g ^ 2 = 1 := by rw [hQdef, hz]; exact (curve_g x).1
  have hyQ : y ^ 2 = Q := by
    linear_combination (-y ^ 2) * hcurve + Q * (g * y + 1) * hgy
  have hBo := refl_inv (Bo : PowerSeries R) (by rw [refl_cc_coe]; exact cb0)
  have hBe := refl_inv (Be : PowerSeries R) (by rw [refl_cc_coe]; exact eb0)
  set Boi := invOfUnit (Bo : PowerSeries R) 1
  set Bei := invOfUnit (Be : PowerSeries R) 1
  have hBoi0 : PowerSeries.constantCoeff Boi = 1 := by
    simp [Boi, PowerSeries.constantCoeff_invOfUnit]
  have hBei0 : PowerSeries.constantCoeff Bei = 1 := by
    simp [Bei, PowerSeries.constantCoeff_invOfUnit]
  have hco' : Q * (Co : PowerSeries R) ^ 2 = (Bo : PowerSeries R) ^ 4 -
      2 * PowerSeries.C z * (Ao : PowerSeries R) ^ 2 * (Bo : PowerSeries R) ^ 2 +
        (Ao : PowerSeries R) ^ 4 := by
    have := congrArg (fun f : R[X] => (f : PowerSeries R)) hco
    simpa [refl_coe_two] using this
  have hWo' : d⁄dX (Ao : PowerSeries R) * Bo - Ao * d⁄dX (Bo : PowerSeries R) =
      PowerSeries.C (o : R) * Co := by
    have := congrArg (fun f : R[X] => (f : PowerSeries R)) hWo
    simpa [PowerSeries.derivative_coe, refl_coe_nat] using this
  have hce' : (Ce : PowerSeries R) ^ 2 = (Be : PowerSeries R) ^ 4 -
      2 * PowerSeries.C z * Q * (Ae : PowerSeries R) ^ 2 * (Be : PowerSeries R) ^ 2 +
        Q ^ 2 * (Ae : PowerSeries R) ^ 4 := by
    have := congrArg (fun f : R[X] => (f : PowerSeries R)) hce
    simpa [hQdef, refl_coe_two] using this
  have hWe' : d⁄dX Q * Ae * Be + 2 * Q * (d⁄dX (Ae : PowerSeries R) * Be -
      Ae * d⁄dX (Be : PowerSeries R)) = 2 * PowerSeries.C (e : R) * Ce := by
    have := congrArg (fun f : R[X] => (f : PowerSeries R)) hWe
    simpa [hQdef, PowerSeries.derivative_coe, refl_coe_two, refl_coe_nat] using this
  obtain ⟨hcuo, hduo⟩ := refl_odd_alg z (o : R) Q g y Ao Bo Co Boi hgy hyQ hBo hco' hWo'
  obtain ⟨hcue, hdue⟩ := refl_even_alg z (e : R) Q g y Ae Be Ce Bei hgy hyQ hBe hce' hWe'
  have hN := refl_diff_series z (o : R) (e : R) s hs hs2 g y (Ao * Boi) (y * Co * Boi ^ 2)
    (y * Ae * Bei) (Ce * Bei ^ 2) hgy hy0 (by rw [hyQ, hQdef, refl_Qs])
    (by simp [ca0]) (by simp [cc0, hy0, hBoi0])
    (by simp [ea0]) (by simp [ec0, hBei0]) hcuo hcue hduo hdue
  apply Polynomial.coe_injective
  simp only [Polynomial.coe_mul, Polynomial.coe_sub, Polynomial.coe_pow, Polynomial.coe_C,
    Polynomial.coe_X]
  rw [← hQdef]
  set S := PowerSeries.C s * PowerSeries.X
  linear_combination ((Bo : PowerSeries R) ^ 2 * (Be : PowerSeries R) ^ 2) * hN +
    ((Co*Ae*Be*Q) + (Bo*Co*Ae*Be^2*Boi*Bei*y^2) + (-Ao*Bo*Be^2*Ce*Bei^2) + (-Ao^2*Ae^2*Be*Bei*Q*S) +
        (-Ao^2*Bo*Ae^2*Be^2*Boi*Bei^2*y^2*S)) * hBo + ((Bo*Co*Ae*Be*Boi*y^2) + (-Ao*Bo*Ce) +
        (-Ao*Bo*Be*Ce*Bei) + (-Ao^2*Ae^2*Q*S) +
        (-Ao^2*Bo*Ae^2*Be*Boi*Bei*y^2*S)) * hBe + ((Bo*Co*Ae*Be*Boi) +
        (-Ao^2*Bo*Ae^2*Be*Boi*Bei*S)) * hyQ

end Consec

section Reflect

private theorem refl_Qdeg {R : Type*} [CommRing R] (z : R) : (Qp z).natDegree ≤ 4 := by
  unfold Qp; compute_degree!

private theorem refl_rQ {R : Type*} [CommRing R] (z : R) : reflect 4 (Qp z) = Qp z := by
  unfold Qp
  rw [show (2 : R[X]) * C z * X ^ 2 = C (2 * z) * X ^ 2 by rw [C_mul, C_ofNat],
    reflect_add, reflect_sub, reflect_one, reflect_C_mul_X_pow, reflect_monomial]
  rw [revAt_le (by norm_num), revAt_le (by norm_num)]
  norm_num
  ring

private theorem refl_rpow {R : Type*} [CommRing R] (f : R[X]) (N : ℕ) (hf : f.natDegree ≤ N)
    (k : ℕ) :
    reflect (k * N) (f ^ k) = reflect N f ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, pow_succ, show (k + 1) * N = k * N + N by ring,
      reflect_mul _ _ (natDegree_pow_le_of_le k hf) hf, ih]

private theorem refl_degmul {R : Type*} [CommRing R] {f g : R[X]} {F G : ℕ} (hf : f.natDegree ≤ F)
    (hg : g.natDegree ≤ G) : (f * g).natDegree ≤ F + G := natDegree_mul_le_of_le hf hg

private theorem refl_dpow {R : Type*} [CommRing R] {f : R[X]} {F : ℕ} (hf : f.natDegree ≤ F)
    (k : ℕ) :
    (f ^ k).natDegree ≤ k * F := natDegree_pow_le_of_le k hf

private theorem refl_dsub {R : Type*} [CommRing R] {f g : R[X]} {F : ℕ} (hf : f.natDegree ≤ F)
    (hg : g.natDegree ≤ F) : (f - g).natDegree ≤ F :=
  (natDegree_sub_le_of_le hf hg).trans (max_le le_rfl le_rfl)

private theorem refl_dadd {R : Type*} [CommRing R] {f g : R[X]} {F : ℕ} (hf : f.natDegree ≤ F)
    (hg : g.natDegree ≤ F) : (f + g).natDegree ≤ F := natDegree_add_le_of_degree_le hf hg

private theorem refl_dC {R : Type*} [CommRing R] (c : R) {f : R[X]} {F : ℕ} (hf : f.natDegree ≤ F) :
    (C c * f).natDegree ≤ F := (natDegree_C_mul_le c f).trans hf

end Reflect

section ReflectSteps

private theorem refl_r_dblOdd {R : Type*} [CommRing R] (z s : R) (hs : C s ^ 2 = (1 : R[X])) (M : ℕ)
    (hM : 1 ≤ M) (A B Cc : R[X]) (hA : A.natDegree ≤ M) (hB : B.natDegree ≤ M)
    (hC : Cc.natDegree ≤ 2 * M - 2) (rA : reflect M A = C s * B) (rB : reflect M B = C s * A)
    (rC : reflect (2 * M - 2) Cc = Cc) :
    reflect (4 * M - 2) (dblOdd z (A, B, Cc)).1 = (dblOdd z (A, B, Cc)).1 ∧
    reflect (4 * M) (dblOdd z (A, B, Cc)).2.1 = -(dblOdd z (A, B, Cc)).2.1 ∧
    reflect (8 * M) (dblOdd z (A, B, Cc)).2.2 = (dblOdd z (A, B, Cc)).2.2 := by
  simp only [dblOdd]
  refine ⟨?_, ?_, ?_⟩
  · rw [show 4 * M - 2 = (M + M) + (2 * M - 2) by omega,
      show (2 : R[X]) * A * B * Cc = C 2 * ((A * B) * Cc) by rw [C_ofNat]; ring,
      reflect_C_mul, reflect_mul _ _ (refl_degmul hA hB) hC, reflect_mul _ _ hA hB, rA, rB, rC,
      C_ofNat]
    linear_combination (2 * A * B * Cc) * hs
  · rw [reflect_sub, refl_rpow B M hB 4, refl_rpow A M hA 4, rA, rB]
    linear_combination (A ^ 4 - B ^ 4) * (C s ^ 2 + 1) * hs
  · have d1 : (B ^ 4 + A ^ 4).natDegree ≤ 4 * M := refl_dadd (refl_dpow hB 4) (refl_dpow hA 4)
    have d2 : (Qp z * Cc ^ 2 - 2 * C z * A ^ 2 * B ^ 2).natDegree ≤ 4 * M := by
      refine refl_dsub ?_ ?_
      · exact (refl_degmul (refl_Qdeg z) (refl_dpow hC 2)).trans (by omega)
      · rw [show (2 : R[X]) * C z * A ^ 2 * B ^ 2 = C (2 * z) * (A ^ 2 * B ^ 2) by
          rw [C_mul, C_ofNat]; ring]
        exact refl_dC _ ((refl_degmul (refl_dpow hA 2) (refl_dpow hB 2)).trans (by omega))
    have r1 : reflect (4 * M) (B ^ 4 + A ^ 4) = (C s * A) ^ 4 + (C s * B) ^ 4 := by
      rw [reflect_add, refl_rpow B M hB 4, refl_rpow A M hA 4, rA, rB]
    have e1 : reflect (4 * M) (Qp z * Cc ^ 2) = Qp z * Cc ^ 2 := by
      rw [show 4 * M = 4 + 2 * (2 * M - 2) by omega,
        reflect_mul _ _ (refl_Qdeg z) (refl_dpow hC 2), refl_rQ, refl_rpow Cc _ hC 2, rC]
    have e2 : reflect (4 * M) (2 * C z * A ^ 2 * B ^ 2) =
        2 * C z * (C s * B) ^ 2 * (C s * A) ^ 2 := by
      rw [show (2 : R[X]) * C z * A ^ 2 * B ^ 2 = C (2 * z) * (A ^ 2 * B ^ 2) by
          rw [C_mul, C_ofNat]; ring, reflect_C_mul, show 4 * M = 2 * M + 2 * M by ring,
        reflect_mul _ _ (refl_dpow hA 2) (refl_dpow hB 2), refl_rpow A M hA 2, refl_rpow B M hB 2,
        rA, rB, C_mul, C_ofNat]
      ring
    have e3 : reflect (8 * M) (4 * A ^ 4 * B ^ 4) = 4 * (C s * B) ^ 4 * (C s * A) ^ 4 := by
      rw [show (4 : R[X]) * A ^ 4 * B ^ 4 = C 4 * (A ^ 4 * B ^ 4) by rw [C_ofNat]; ring,
        reflect_C_mul, show 8 * M = 4 * M + 4 * M by ring,
        reflect_mul _ _ (refl_dpow hA 4) (refl_dpow hB 4), refl_rpow A M hA 4, refl_rpow B M hB 4,
        rA, rB, C_ofNat]
      ring
    rw [reflect_add, show 8 * M = 4 * M + 4 * M by ring, reflect_mul _ _ d1 d2, r1,
      reflect_sub, e1, e2, ← show 8 * M = 4 * M + 4 * M by ring, e3]
    linear_combination ((C s ^ 2 + 1) * (A ^ 4 + B ^ 4) * Qp z * Cc ^ 2 +
      (C s ^ 2 + 1) * (C s ^ 4 + 1) * (-2 * C z * A ^ 2 * B ^ 2 * (A ^ 4 + B ^ 4) +
        4 * A ^ 4 * B ^ 4)) * hs

private theorem refl_r_dblEven {R : Type*} [CommRing R] (z t : R) (ht : C t ^ 2 = (1 : R[X]))
    (M : ℕ)
    (hM : 4 ≤ M) (A B Cc : R[X]) (hA : A.natDegree ≤ M - 2) (hB : B.natDegree ≤ M)
    (hC : Cc.natDegree ≤ 2 * M) (rA : reflect (M - 2) A = -(C t * A))
    (rB : reflect M B = C t * B) (rC : reflect (2 * M) Cc = Cc) :
    reflect (4 * M - 2) (dblEven z (A, B, Cc)).1 = -(dblEven z (A, B, Cc)).1 ∧
    reflect (4 * M) (dblEven z (A, B, Cc)).2.1 = (dblEven z (A, B, Cc)).2.1 ∧
    reflect (8 * M) (dblEven z (A, B, Cc)).2.2 = (dblEven z (A, B, Cc)).2.2 := by
  simp only [dblEven]
  have hQ2 : (Qp z ^ 2).natDegree ≤ 2 * 4 := refl_dpow (refl_Qdeg z) 2
  have rQ2 : reflect (2 * 4) (Qp z ^ 2) = Qp z ^ 2 := by rw [refl_rpow _ 4 (refl_Qdeg z) 2, refl_rQ]
  have eQA : reflect (4 * M) (Qp z ^ 2 * A ^ 4) = Qp z ^ 2 * (-(C t * A)) ^ 4 := by
    rw [show 4 * M = 2 * 4 + 4 * (M - 2) by omega, reflect_mul _ _ hQ2 (refl_dpow hA 4), rQ2,
      refl_rpow A _ hA 4, rA]
  have dQA : (Qp z ^ 2 * A ^ 4).natDegree ≤ 4 * M :=
    (refl_degmul hQ2 (refl_dpow hA 4)).trans (by omega)
  refine ⟨?_, ?_, ?_⟩
  · rw [show 4 * M - 2 = (M - 2 + M) + 2 * M by omega,
      show (2 : R[X]) * A * B * Cc = C 2 * ((A * B) * Cc) by rw [C_ofNat]; ring,
      reflect_C_mul, reflect_mul _ _ (refl_degmul hA hB) hC, reflect_mul _ _ hA hB, rA, rB, rC,
      C_ofNat]
    linear_combination (-2 * A * B * Cc) * ht
  · rw [reflect_sub, refl_rpow B M hB 4, eQA, rB]
    linear_combination (B ^ 4 - Qp z ^ 2 * A ^ 4) * (C t ^ 2 + 1) * ht
  · have d1 : (B ^ 4 + Qp z ^ 2 * A ^ 4).natDegree ≤ 4 * M := refl_dadd (refl_dpow hB 4) dQA
    have hQA2 : (Qp z * A ^ 2).natDegree ≤ 4 + 2 * (M - 2) :=
      refl_degmul (refl_Qdeg z) (refl_dpow hA 2)
    have hQAB : (Qp z * A ^ 2 * B ^ 2).natDegree ≤ 4 + 2 * (M - 2) + 2 * M :=
      refl_degmul hQA2 (refl_dpow hB 2)
    have d2 : (Cc ^ 2 - 2 * C z * Qp z * A ^ 2 * B ^ 2).natDegree ≤ 4 * M := by
      refine refl_dsub ((refl_dpow hC 2).trans (by omega)) ?_
      rw [show (2 : R[X]) * C z * Qp z * A ^ 2 * B ^ 2 = C (2 * z) * (Qp z * A ^ 2 * B ^ 2) by
        rw [C_mul, C_ofNat]; ring]
      exact refl_dC _ (hQAB.trans (by omega))
    have r1 : reflect (4 * M) (B ^ 4 + Qp z ^ 2 * A ^ 4) =
        (C t * B) ^ 4 + Qp z ^ 2 * (-(C t * A)) ^ 4 := by
      rw [reflect_add, refl_rpow B M hB 4, eQA, rB]
    have e1 : reflect (4 * M) (Cc ^ 2) = Cc ^ 2 := by
      rw [show 4 * M = 2 * (2 * M) by ring, refl_rpow Cc _ hC 2, rC]
    have e2 : reflect (4 * M) (2 * C z * Qp z * A ^ 2 * B ^ 2) =
        2 * C z * Qp z * (-(C t * A)) ^ 2 * (C t * B) ^ 2 := by
      rw [show (2 : R[X]) * C z * Qp z * A ^ 2 * B ^ 2 = C (2 * z) * (Qp z * A ^ 2 * B ^ 2) by
          rw [C_mul, C_ofNat]; ring, reflect_C_mul,
        show 4 * M = 4 + 2 * (M - 2) + 2 * M by omega, reflect_mul _ _ hQA2 (refl_dpow hB 2),
        reflect_mul _ _ (refl_Qdeg z) (refl_dpow hA 2), refl_rQ, refl_rpow A _ hA 2,
        refl_rpow B M hB 2, rA, rB, C_mul, C_ofNat]
      ring
    have e3 : reflect (8 * M) (4 * Qp z ^ 2 * A ^ 4 * B ^ 4) =
        4 * (Qp z ^ 2 * (-(C t * A)) ^ 4) * (C t * B) ^ 4 := by
      rw [show (4 : R[X]) * Qp z ^ 2 * A ^ 4 * B ^ 4 = C 4 * ((Qp z ^ 2 * A ^ 4) * B ^ 4) by
          rw [C_ofNat]; ring, reflect_C_mul, show 8 * M = 4 * M + 4 * M by ring,
        reflect_mul _ _ dQA (refl_dpow hB 4), eQA, refl_rpow B M hB 4, rB, C_ofNat]
      ring
    rw [reflect_add, show 8 * M = 4 * M + 4 * M by ring, reflect_mul _ _ d1 d2, r1,
      reflect_sub, e1, e2, ← show 8 * M = 4 * M + 4 * M by ring, e3]
    linear_combination ((C t ^ 2 + 1) * (B ^ 4 + Qp z ^ 2 * A ^ 4) * Cc ^ 2 +
      (C t ^ 2 + 1) * (C t ^ 4 + 1) * (-2 * C z * Qp z * A ^ 2 * B ^ 2 *
        (B ^ 4 + Qp z ^ 2 * A ^ 4) + 4 * Qp z ^ 2 * A ^ 4 * B ^ 4)) * ht

private theorem refl_rX {R : Type*} [CommRing R] (f : R[X]) (N : ℕ) (hf : f.natDegree ≤ N) :
    reflect (N + 1) f = reflect N f * X := by
  have := reflect_mul f 1 hf (show (1 : R[X]).natDegree ≤ 1 by simp)
  rwa [mul_one, reflect_one, pow_one] at this

private theorem refl_r_add {R : Type*} [CommRing R] [IsDomain R] (z s so te : R)
    (hso : C so ^ 2 = (1 : R[X])) (hte : C te ^ 2 = (1 : R[X])) (O E N : ℕ)
    (hN : N + 1 = 2 * O + 2 * E) (hO : 1 ≤ O) (hE : 4 ≤ E) (Ao Bo Co Ae Be Ce : R[X])
    (dAo : Ao.natDegree ≤ O) (dBo : Bo.natDegree ≤ O) (dCo : Co.natDegree ≤ 2 * O - 2)
    (dAe : Ae.natDegree ≤ E - 2) (dBe : Be.natDegree ≤ E) (dCe : Ce.natDegree ≤ 2 * E)
    (rAo : reflect O Ao = C so * Bo) (rBo : reflect O Bo = C so * Ao)
    (rCo : reflect (2 * O - 2) Co = Co) (rAe : reflect (E - 2) Ae = -(C te * Ae))
    (rBe : reflect E Be = C te * Be) (rCe : reflect (2 * E) Ce = Ce)
    (hcons : Ao * Bo * Ce - Qp z * Ae * Be * Co =
      C s * X * (Bo ^ 2 * Be ^ 2 - Qp z * Ao ^ 2 * Ae ^ 2))
    (hco : Qp z * Co ^ 2 = Bo ^ 4 - 2 * C z * Ao ^ 2 * Bo ^ 2 + Ao ^ 4)
    (hce : Ce ^ 2 = Be ^ 4 - 2 * C z * Qp z * Ae ^ 2 * Be ^ 2 + Qp z ^ 2 * Ae ^ 4)
    (dAn : (addStep z (Ao, Bo, Co) (Ae, Be, Ce)).1.natDegree ≤ N)
    (dBn : (addStep z (Ao, Bo, Co) (Ae, Be, Ce)).2.1.natDegree ≤ N)
    (hBn0 : (addStep z (Ao, Bo, Co) (Ae, Be, Ce)).2.1 ≠ 0) :
    reflect N (addStep z (Ao, Bo, Co) (Ae, Be, Ce)).1 =
        C s * (addStep z (Ao, Bo, Co) (Ae, Be, Ce)).2.1 ∧
      reflect N (addStep z (Ao, Bo, Co) (Ae, Be, Ce)).2.1 =
        C s * (addStep z (Ao, Bo, Co) (Ae, Be, Ce)).1 := by
  have hX : (X : R[X]) ≠ 0 := X_ne_zero
  have rA1 := refl_rX _ N dAn
  have rB1 := refl_rX _ N dBn
  simp only [addStep] at rA1 rB1 hBn0 ⊢
  have dAoBo : (Ao * Bo).natDegree ≤ O + O := refl_degmul dAo dBo
  have dQAe : (Qp z * Ae).natDegree ≤ 4 + (E - 2) := refl_degmul (refl_Qdeg z) dAe
  have dQAeBe : (Qp z * Ae * Be).natDegree ≤ 4 + (E - 2) + E := refl_degmul dQAe dBe
  have h2 : reflect (N + 1) (Ao * Bo * Ce + Qp z * Ae * Be * Co) =
      Ao * Bo * Ce - Qp z * Ae * Be * Co := by
    rw [reflect_add]
    have t1 : reflect (N + 1) (Ao * Bo * Ce) = C so * Bo * (C so * Ao) * Ce := by
      rw [hN, show 2 * O + 2 * E = (O + O) + 2 * E by ring, reflect_mul _ _ dAoBo dCe,
        reflect_mul _ _ dAo dBo, rAo, rBo, rCe]
    have t2 : reflect (N + 1) (Qp z * Ae * Be * Co) =
        Qp z * (-(C te * Ae)) * (C te * Be) * Co := by
      rw [hN, show 2 * O + 2 * E = (4 + (E - 2) + E) + (2 * O - 2) by omega,
        reflect_mul _ _ dQAeBe dCo, reflect_mul _ _ dQAe dBe, reflect_mul _ _ (refl_Qdeg z) dAe,
        refl_rQ, rAe, rBe, rCo]
    rw [t1, t2]
    linear_combination (Ao * Bo * Ce) * hso - (Qp z * Ae * Be * Co) * hte
  have h3 : reflect (N + 1) (Bo ^ 2 * Be ^ 2 - Qp z * Ao ^ 2 * Ae ^ 2) =
      Ao ^ 2 * Be ^ 2 - Qp z * Bo ^ 2 * Ae ^ 2 := by
    rw [reflect_sub]
    have t1 : reflect (N + 1) (Bo ^ 2 * Be ^ 2) = (C so * Ao) ^ 2 * (C te * Be) ^ 2 := by
      rw [hN, reflect_mul _ _ (refl_dpow dBo 2) (refl_dpow dBe 2), refl_rpow Bo _ dBo 2,
        refl_rpow Be _ dBe 2, rBo, rBe]
    have dQAo : (Qp z * Ao ^ 2).natDegree ≤ 4 + 2 * O := refl_degmul (refl_Qdeg z) (refl_dpow dAo 2)
    have t2 : reflect (N + 1) (Qp z * Ao ^ 2 * Ae ^ 2) =
        Qp z * (C so * Bo) ^ 2 * (-(C te * Ae)) ^ 2 := by
      rw [hN, show 2 * O + 2 * E = (4 + 2 * O) + 2 * (E - 2) by omega,
        reflect_mul _ _ dQAo (refl_dpow dAe 2), reflect_mul _ _ (refl_Qdeg z) (refl_dpow dAo 2),
        refl_rQ, refl_rpow Ao _ dAo 2, refl_rpow Ae _ dAe 2, rAo, rAe]
    rw [t1, t2]
    linear_combination (Ao ^ 2 * Be ^ 2 * C te ^ 2) * hso + (Ao ^ 2 * Be ^ 2) * hte -
      (Qp z * Bo ^ 2 * Ae ^ 2 * C te ^ 2) * hso - (Qp z * Bo ^ 2 * Ae ^ 2) * hte
  constructor
  · rw [h2, hcons] at rA1
    apply mul_right_cancel₀ hX
    linear_combination -rA1
  · have h4 : (Ao ^ 2 * Be ^ 2 - Qp z * Bo ^ 2 * Ae ^ 2) *
        (Bo ^ 2 * Be ^ 2 - Qp z * Ao ^ 2 * Ae ^ 2) =
        (Ao * Bo * Ce + Qp z * Ae * Be * Co) * (C s * X *
          (Bo ^ 2 * Be ^ 2 - Qp z * Ao ^ 2 * Ae ^ 2)) := by
      linear_combination (Ao * Bo * Ce + Qp z * Ae * Be * Co) * hcons -
        Ao ^ 2 * Bo ^ 2 * hce + Qp z * Ae ^ 2 * Be ^ 2 * hco
    rw [h3] at rB1
    apply mul_right_cancel₀ (mul_ne_zero hBn0 hX)
    linear_combination h4 - (Bo ^ 2 * Be ^ 2 - Qp z * Ao ^ 2 * Ae ^ 2) * rB1

/-- Derivative-reflection identity (27). -/
private theorem refl_rderiv {R : Type*} [CommRing R] (P : R[X]) (d : ℕ) (hd : 1 ≤ d)
    (hP : P.natDegree ≤ d) :
    reflect (d - 1) (derivative P) = C (d : R) * reflect d P - X * derivative (reflect d P) := by
  ext k
  rw [coeff_reflect, coeff_derivative, coeff_sub, coeff_C_mul]
  rcases k with _ | k
  · rw [coeff_X_mul_zero, sub_zero, coeff_reflect, revAt_le (by omega), revAt_le (by omega)]
    obtain ⟨j, rfl⟩ : ∃ j, d = j + 1 := ⟨d - 1, by omega⟩
    simp only [Nat.add_sub_cancel, Nat.sub_zero]
    push_cast; ring
  · rw [coeff_X_mul, coeff_derivative, coeff_reflect]
    by_cases hk : k + 2 ≤ d
    · rw [revAt_le (by omega), revAt_le (by omega)]
      obtain ⟨j, rfl⟩ : ∃ j, d = k + 2 + j := ⟨d - (k + 2), by omega⟩
      rw [show k + 2 + j - 1 - (k + 1) = j by omega, show k + 2 + j - (k + 1) = j + 1 by omega]
      push_cast; ring
    · rw [revAt_eq_self_of_lt (by omega)]
      rw [coeff_eq_zero_of_natDegree_lt (show P.natDegree < k + 1 + 1 by omega), zero_mul]
      by_cases hk2 : k + 1 = d
      · subst hk2; rw [revAt_le le_rfl, Nat.sub_self]; push_cast; ring
      · rw [revAt_eq_self_of_lt (by omega),
          coeff_eq_zero_of_natDegree_lt (show P.natDegree < k + 1 by omega)]
        ring

/-- Reflection of `C_n` for odd `n` from the Wronskian. -/
private theorem refl_r_C_odd {R : Type*} [CommRing R] [IsDomain R] [CharZero R] (s : R)
    (hs : C s ^ 2 = (1 : R[X])) (n N : ℕ) (hn : 1 ≤ n) (hNn : N = n ^ 2) (A B Cc : R[X])
    (dA : A.natDegree ≤ N) (dB : B.natDegree ≤ N) (dC : Cc.natDegree ≤ 2 * N - 2)
    (rA : reflect N A = C s * B) (rB : reflect N B = C s * A)
    (hW : derivative A * B - A * derivative B = (n : R[X]) * Cc) :
    reflect (2 * N - 2) Cc = Cc := by
  have hN1 : 1 ≤ N := by rw [hNn]; exact Nat.one_le_pow _ _ hn
  have dA' : (derivative A).natDegree ≤ N - 1 := (natDegree_derivative_le A).trans (by omega)
  have dB' : (derivative B).natDegree ≤ N - 1 := (natDegree_derivative_le B).trans (by omega)
  have h := congrArg (reflect (2 * N - 1)) hW
  rw [reflect_sub, show 2 * N - 1 = (N - 1) + N by omega, reflect_mul _ _ dA' dB,
    ← show 2 * N - 1 = (N - 1) + N by omega, show 2 * N - 1 = N + (N - 1) by omega,
    reflect_mul _ _ dA dB', refl_rderiv A N hN1 dA, refl_rderiv B N hN1 dB, rA, rB,
    show N + (N - 1) = (2 * N - 2) + 1 by omega, show (n : R[X]) = C (n : R) by simp,
    reflect_C_mul, refl_rX _ _ dC, derivative_C_mul, derivative_C_mul] at h
  have hn0 : (C (n : R) : R[X]) ≠ 0 := by
    rw [Ne, C_eq_zero]; exact_mod_cast (show n ≠ 0 by omega)
  have hX : (X : R[X]) ≠ 0 := X_ne_zero
  have h2 : (C (n : R) * X) * reflect (2 * N - 2) Cc = (C (n : R) * X) * Cc := by
    have hW' : derivative A * B - A * derivative B = C (n : R) * Cc := by
      rw [hW]; simp
    linear_combination -h + X * hW' + (C (N : R) * A * B -
      X * derivative B * A - C (N : R) * B * A + X * derivative A * B) * hs - X * hW' * 0
  exact mul_left_cancel₀ (mul_ne_zero hn0 hX) h2

end ReflectSteps

section Main

private theorem refl_sq_one {R : Type*} [CommRing R]
    (k : ℕ) : C ((-1 : R) ^ k) ^ 2 = (1 : R[X]) := by
  rw [← map_pow, ← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow, map_one]

private theorem refl_refl_all {R : Type*} [CommRing R] [IsDomain R] [CharZero R] (x z : R)
    (hz : z = 1 - 2 * x) (n : ℕ) (hn : 1 ≤ n) :
    (n % 2 = 1 → reflect (n ^ 2) (lad z n).1 = C ((-1) ^ ((n - 1) / 2)) * (lad z n).2.1 ∧
      reflect (n ^ 2) (lad z n).2.1 = C ((-1) ^ ((n - 1) / 2)) * (lad z n).1 ∧
      reflect (2 * n ^ 2 - 2) (lad z n).2.2 = (lad z n).2.2) ∧
    (n % 2 = 0 → reflect (n ^ 2 - 2) (lad z n).1 = -(C ((-1) ^ (n / 2)) * (lad z n).1) ∧
      reflect (n ^ 2) (lad z n).2.1 = C ((-1) ^ (n / 2)) * (lad z n).2.1 ∧
      reflect (2 * n ^ 2) (lad z n).2.2 = (lad z n).2.2) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  rcases Nat.lt_or_ge n 2 with h1 | h2
  · obtain rfl : n = 1 := by omega
    have hl : lad z 1 = (X, 1, 1) := by rw [lad]
    refine ⟨fun _ => ?_, fun h => by omega⟩
    rw [hl]
    refine ⟨?_, ?_, ?_⟩
    · simp
    · simp [reflect_one]
    · simp [reflect_one]
  obtain ⟨m, hm1, rfl | rfl⟩ : ∃ m, 1 ≤ m ∧ (n = 2 * m ∨ n = 2 * m + 1) :=
    ⟨n / 2, by omega, by omega⟩
  · -- even index `2m`
    refine ⟨fun h => by omega, fun _ => ?_⟩
    rw [refl_lad_even z m hm1]
    rw [show 2 * m / 2 = m by omega]
    rcases Nat.mod_two_eq_zero_or_one m with hm | hm
    · -- m even
      have hm2 : 2 ≤ m := by omega
      rw [ite_eq_right (by omega)]
      obtain ⟨rA, rB, rC⟩ := (ih m (by omega) hm1).2 hm
      obtain ⟨dA, dB, dC⟩ := (lad_deg z m hm1).2 hm
      have hM : 4 ≤ m ^ 2 := by nlinarith
      obtain ⟨r1, r2, r3⟩ := refl_r_dblEven z ((-1) ^ (m / 2)) (refl_sq_one _) (m ^ 2) hM _ _ _
        (dA.trans (by omega)) dB dC rA rB rC
      have hpow : ((-1 : R) ^ m) = 1 := by
        obtain ⟨k, rfl⟩ : ∃ k, m = 2 * k := ⟨m / 2, by omega⟩
        rw [pow_mul, neg_one_sq, one_pow]
      rw [hpow, map_one, one_mul, one_mul, show (2 * m) ^ 2 - 2 = 4 * m ^ 2 - 2 by ring_nf,
        show (2 * m) ^ 2 = 4 * m ^ 2 by ring, show 2 * (4 * m ^ 2) = 8 * m ^ 2 by ring]
      exact ⟨r1, r2, r3⟩
    · -- m odd
      rw [ite_eq_left hm]
      obtain ⟨rA, rB, rC⟩ := (ih m (by omega) hm1).1 hm
      obtain ⟨dA, dB, dC⟩ := (lad_deg z m hm1).1 hm
      have hM : 1 ≤ m ^ 2 := Nat.one_le_pow _ _ hm1
      obtain ⟨r1, r2, r3⟩ := refl_r_dblOdd z ((-1) ^ ((m - 1) / 2)) (refl_sq_one _) (m ^ 2) hM
        _ _ _ dA (dB.trans (by omega)) dC rA rB rC
      have hpow : ((-1 : R) ^ m) = -1 := by
        obtain ⟨k, rfl⟩ : ∃ k, m = 2 * k + 1 := ⟨m / 2, by omega⟩
        rw [pow_succ, pow_mul, neg_one_sq, one_pow, one_mul]
      rw [hpow, show (2 * m) ^ 2 - 2 = 4 * m ^ 2 - 2 by ring_nf,
        show (2 * m) ^ 2 = 4 * m ^ 2 by ring, show 2 * (4 * m ^ 2) = 8 * m ^ 2 by ring]
      refine ⟨?_, ?_, r3⟩
      · rw [r1]; simp
      · rw [r2]; simp
  · -- odd index `2m+1`
    refine ⟨fun _ => ?_, fun h => by omega⟩
    have hn1 : 1 ≤ 2 * m + 1 := by omega
    obtain ⟨dAn, dBn, dCn⟩ := (lad_deg z (2 * m + 1) hn1).1 (by omega)
    obtain ⟨-, hBn0, -⟩ := lad_const z (2 * m + 1) hn1
    obtain ⟨-, hWn⟩ := (lad_ident z (2 * m + 1) hn1).1 (by omega)
    rw [show (2 * m + 1 - 1) / 2 = m by omega]
    -- the two consecutive indices
    obtain ⟨o, e, ho, he, he1, ho1, hoe, hsum, hlad⟩ : ∃ o e : ℕ, o % 2 = 1 ∧ e % 2 = 0 ∧
        1 ≤ e ∧ 1 ≤ o ∧ ((o : R) - e = (-1) ^ m) ∧ (o = m ∧ e = m + 1 ∨ o = m + 1 ∧ e = m) ∧
        lad z (2 * m + 1) = addStep z (lad z o) (lad z e) := by
      rcases Nat.mod_two_eq_zero_or_one m with hm | hm
      · refine ⟨m + 1, m, by omega, hm, hm1, by omega, ?_, Or.inr ⟨rfl, rfl⟩, ?_⟩
        · obtain ⟨k, rfl⟩ : ∃ k, m = 2 * k := ⟨m / 2, by omega⟩
          rw [pow_mul, neg_one_sq, one_pow]; push_cast; ring
        · rw [refl_lad_odd z m hm1, ite_eq_right (by omega)]
      · refine ⟨m, m + 1, hm, by omega, by omega, hm1, ?_, Or.inl ⟨rfl, rfl⟩, ?_⟩
        · obtain ⟨k, rfl⟩ : ∃ k, m = 2 * k + 1 := ⟨m / 2, by omega⟩
          rw [pow_succ, pow_mul, neg_one_sq, one_pow]; push_cast; ring
        · rw [refl_lad_odd z m hm1, ite_eq_left hm]
    have hlt_o : o < 2 * m + 1 := by omega
    have hlt_e : e < 2 * m + 1 := by omega
    obtain ⟨rAo, rBo, rCo⟩ := (ih o hlt_o ho1).1 ho
    obtain ⟨rAe, rBe, rCe⟩ := (ih e hlt_e he1).2 he
    obtain ⟨dAo, dBo, dCo⟩ := (lad_deg z o ho1).1 ho
    obtain ⟨dAe, dBe, dCe⟩ := (lad_deg z e he1).2 he
    obtain ⟨hco, -⟩ := (lad_ident z o ho1).1 ho
    obtain ⟨hce, -⟩ := (lad_ident z e he1).2 he
    have he2 : 2 ≤ e := by omega
    have hcons := refl_consec x z hz o e ho he he1 ((-1) ^ m) hoe.symm (by
      rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow])
    have hN : (2 * m + 1) ^ 2 + 1 = 2 * o ^ 2 + 2 * e ^ 2 := by
      rcases hsum with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> ring
    rw [hlad] at dAn dBn hBn0 hWn dCn ⊢
    have hBn0' : (addStep z (lad z o) (lad z e)).2.1 ≠ 0 := by
      intro h0; rw [h0, coeff_zero] at hBn0; exact zero_ne_one hBn0
    obtain ⟨rA, rB⟩ := refl_r_add z ((-1) ^ m) ((-1) ^ ((o - 1) / 2)) ((-1) ^ (e / 2))
      (refl_sq_one _) (refl_sq_one _) (o ^ 2) (e ^ 2) ((2 * m + 1) ^ 2) hN
      (Nat.one_le_pow _ _ ho1) (by nlinarith) _ _ _ _ _ _ dAo (dBo.trans (by omega)) dCo
      (dAe.trans (by omega)) dBe dCe rAo rBo rCo rAe rBe rCe hcons hco hce dAn
      (dBn.trans (by omega)) hBn0'
    refine ⟨rA, rB, ?_⟩
    exact refl_r_C_odd ((-1) ^ m) (refl_sq_one _) (2 * m + 1) ((2 * m + 1) ^ 2) hn1 rfl _ _ _
      dAn (dBn.trans (by omega)) dCn rA rB hWn

/-- Reflection symmetry `rev_{n²}(A_n) = (-1)^{(n-1)/2} B_n` for odd `n`. -/
private theorem lad_refl {R : Type*} [CommRing R] [IsDomain R] [CharZero R] (x : R) (n : ℕ)
    (hn : n % 2 = 1) (k : ℕ) (hk : k ≤ n ^ 2) :
    (lad (1 - 2 * x) n).1.coeff (n ^ 2 - k) =
      (-1) ^ ((n - 1) / 2) * (lad (1 - 2 * x) n).2.1.coeff k := by
  have h := ((refl_refl_all x (1 - 2 * x) rfl n (by omega)).1 hn).1
  have := congrArg (fun f : R[X] => f.coeff k) h
  simp only [coeff_reflect, coeff_C_mul, revAt_le hk] at this
  exact this

end Main


end Reflection

section Assembly

open Finset Polynomial

private instance main_fact_discr : Fact (¬ IsSquare (QuadraticAlgebra.discr (-2 : ℤ) 1)) := by
  refine ⟨?_⟩
  rintro ⟨r, hr⟩
  rw [QuadraticAlgebra.discr_def] at hr
  nlinarith [sq_nonneg r]

private theorem main_x0_sq : x0 ^ 2 - x0 = (-16 : Zw) := by
  ext <;> simp [x0, pow_two]

private theorem main_cl_eq (n : ℕ) : (Cl n : Zw) = Lg n x0 ^ 2 := by
  rw [clausen, main_x0_sq, Cl]
  push_cast
  rfl

private theorem main_int_dvd (p : ℤ) (k : ℕ) (c : ℤ) (h : (p : Zw) ^ k ∣ (c : Zw)) : p ^ k ∣ c := by
  obtain ⟨w, hw⟩ := h
  refine ⟨w.re, ?_⟩
  have hw' : (c : Zw) = ((p ^ k : ℤ) : Zw) * w := by rw [Int.cast_pow]; exact hw
  have := congrArg QuadraticAlgebra.re hw'
  rw [QuadraticAlgebra.re_mul, QuadraticAlgebra.re_intCast, QuadraticAlgebra.re_intCast,
    QuadraticAlgebra.im_intCast] at this
  simpa using this

private theorem main_thm12 (p : ℕ) (hp : p.Prime) (hodd : p ≠ 2)
    (hv : (p : Zw) ∣ Lg ((p - 1) / 2) x0) :
    (p : Zw) ^ 3 ∣ Lg ((p ^ 2 - 1) / 2) x0 - (-1) ^ ((p - 1) / 2) * p := by
  have hpodd : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two hodd)
  have hp1 : 1 ≤ p := hp.one_lt.le
  set z : Zw := 1 - 2 * x0
  set a := (lad z p).1
  set b := (lad z p).2.1
  set c := (lad z p).2.2
  obtain ⟨ha0, hb0, hc0⟩ := lad_const z p hp1
  have hbu : IsUnit (b : PowerSeries Zw) := by
    rw [PowerSeries.isUnit_iff_constantCoeff, Polynomial.constantCoeff_coe, hb0]
    exact isUnit_one
  set bi : PowerSeries Zw := ↑hbu.unit⁻¹
  have hbbi : (b : PowerSeries Zw) * bi = 1 := hbu.mul_val_inv
  set h : PowerSeries Zw := (a : PowerSeries Zw) * bi
  have hab : (a : PowerSeries Zw) = (b : PowerSeries Zw) * h := by
    rw [show (b : PowerSeries Zw) * h = (a : PowerSeries Zw) * ((b : PowerSeries Zw) * bi) by
      ring, hbbi, mul_one]
  refine coeff_step p hp hodd x0 a b h hab hb0 ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact ((lad_deg z p hp1).1 hpodd).2.1.trans (Nat.sub_le _ _)
  · intro k hk
    exact lad_refl x0 p hpodd k hk
  · rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul,
      Polynomial.constantCoeff_coe, ha0, zero_mul]
  · have hpar := fun k => lad_parity z p k
    have hra : PowerSeries.rescale (-1 : Zw) (a : PowerSeries Zw) = -(a : PowerSeries Zw) := by
      refine PowerSeries.ext fun n => ?_
      rw [PowerSeries.coeff_rescale, Polynomial.coeff_coe, map_neg, Polynomial.coeff_coe]
      rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · rw [← two_mul, (hpar k).1]
        simp
      · rw [Odd.neg_one_pow ⟨k, rfl⟩]
        ring
    have hrb : PowerSeries.rescale (-1 : Zw) (b : PowerSeries Zw) = (b : PowerSeries Zw) := by
      refine PowerSeries.ext fun n => ?_
      rw [PowerSeries.coeff_rescale, Polynomial.coeff_coe]
      rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · rw [Even.neg_one_pow ⟨k, rfl⟩]
        ring
      · rw [(hpar k).2.1]
        simp
    have hrh : PowerSeries.rescale (-1 : Zw) h = -h := by
      have h1 := congrArg (PowerSeries.rescale (-1 : Zw)) hab
      rw [map_mul, hra, hrb] at h1
      have h2 : (b : PowerSeries Zw) * (PowerSeries.rescale (-1 : Zw) h + h) = 0 := by
        rw [mul_add, ← h1, ← hab]
        ring
      have h3 := (hbu.mul_right_eq_zero).mp h2
      linear_combination h3
    intro k
    have h1 := congrArg (PowerSeries.coeff (2 * k)) hrh
    rw [PowerSeries.coeff_rescale, map_neg, pow_mul, neg_one_sq, one_pow, one_mul] at h1
    have h2 : (2 : Zw) * PowerSeries.coeff (2 * k) h = 0 := by linear_combination h1
    rcases mul_eq_zero.mp h2 with h3 | h3
    · exact absurd h3 two_ne_zero
    · exact h3
  · intro j
    have hW := ((lad_ident z p hp1).1 hpodd).2
    have h1 := congrArg PowerSeries.derivative hab
    rw [Derivation.leibniz, PowerSeries.derivative_coe, PowerSeries.derivative_coe, smul_eq_mul,
      smul_eq_mul] at h1
    have key : (b : PowerSeries Zw) ^ 2 * PowerSeries.derivative h =
        (p : PowerSeries Zw) * c := by
      have h2 := congrArg (Polynomial.coeToPowerSeries.ringHom (R := Zw)) hW
      simp only [map_sub, map_mul, map_natCast, Polynomial.coeToPowerSeries.ringHom_apply] at h2
      rw [← h2, h1, hab]
      ring
    have hD : PowerSeries.derivative h =
        (p : PowerSeries Zw) * ((c : PowerSeries Zw) * bi ^ 2) := by
      calc PowerSeries.derivative h
          = ((b : PowerSeries Zw) * bi) ^ 2 * PowerSeries.derivative h := by rw [hbbi]; ring
        _ = bi ^ 2 * ((b : PowerSeries Zw) ^ 2 * PowerSeries.derivative h) := by ring
        _ = _ := by rw [key]; ring
    have h3 := congrArg (PowerSeries.coeff j) hD
    rw [PowerSeries.coeff_derivative, show (p : PowerSeries Zw) = PowerSeries.C (p : Zw) by simp,
      PowerSeries.coeff_C_mul] at h3
    refine ⟨PowerSeries.coeff j ((c : PowerSeries Zw) * bi ^ 2), ?_⟩
    rw [mul_comm, h3]
  · intro N
    exact lad_log x0 p hpodd h hab N
  · intro q
    have hs := schur p hp hodd x0 q ((p - 1) / 2) (by omega)
    have h2 : (p : Zw) ∣ Lg q (x0 ^ p) * Lg ((p - 1) / 2) x0 := dvd_mul_of_dvd_right hv _
    simpa using dvd_add hs h2

private theorem half_square_congruence (p : ℕ) (hp : p.Prime)
    (h7 : p % 7 = 3 ∨ p % 7 = 5 ∨ p % 7 = 6) :
    Nat.ModEq (p ^ 4) (centralBinomialCubeSum ((p ^ 2 - 1) / 2)) (p ^ 2) := by
  have hodd : p ≠ 2 := by rintro rfl; omega
  rcases (show p = 3 ∨ 5 ≤ p by have := hp.two_le; omega) with rfl | h5
  · decide
  have hv := velu p hp h7
  set m := (p - 1) / 2 with hmdef
  have hm : (p : ℤ) ^ 2 ∣ Cl m := by
    apply main_int_dvd
    rw [main_cl_eq]
    push_cast
    exact pow_dvd_pow_of_dvd hv 2
  have hpm : (p : ℤ) ^ 2 ∣ Cl (p + m) := by
    apply main_int_dvd
    rw [main_cl_eq]
    push_cast
    apply pow_dvd_pow_of_dvd
    have hs := schur p hp hodd x0 1 m (by omega)
    have h2 : (p : Zw) ∣ Lg 1 (x0 ^ p) * Lg m x0 := dvd_mul_of_dvd_right hv _
    have h3 := dvd_add hs h2
    rw [sub_add_cancel, one_mul] at h3
    exact h3
  have hfin := cl_modeq_cbs p hp h5 (block_dvd p hp h5 hm hpm)
  obtain ⟨w, hw⟩ := main_thm12 p hp hodd hv
  have hcl : (p : ℤ) ^ 4 ∣ Cl ((p ^ 2 - 1) / 2) - (p : ℤ) ^ 2 := by
    apply main_int_dvd
    push_cast
    rw [main_cl_eq]
    have hL : Lg ((p ^ 2 - 1) / 2) x0 = (-1) ^ m * p + p ^ 3 * w := by
      linear_combination hw
    rw [hL]
    refine ⟨(-1) ^ m * 2 * w + p ^ 2 * w ^ 2, ?_⟩
    have hs : ((-1 : Zw) ^ m) ^ 2 = 1 := by
      rw [← pow_mul, mul_comm, pow_mul]
      simp
    linear_combination (p : Zw) ^ 2 * hs
  have hd : (p : ℤ) ^ 4 ∣ (centralBinomialCubeSum ((p ^ 2 - 1) / 2) : ℤ) - (p : ℤ) ^ 2 := by
    have h1 := dvd_sub hcl hfin
    rwa [sub_sub_sub_cancel_left] at h1
  rw [Nat.modEq_iff_dvd]
  push_cast
  rw [← dvd_neg, neg_sub]
  exact hd


end Assembly

/-- Bala's conjecture 3 in OEIS A079727: for every prime p ≡ 3, 5 or 6 (mod 7), a((p² − 1)/2) ≡ p²
(mod p⁴).

Moved from `OpenConjectures/NumberTheory/OeisA79727`. -/
public theorem central_binomial_cube_half_square_congruence_holds :
    central_binomial_cube_half_square_congruence := by
  intro p hp
  exact half_square_congruence p hp.1 hp.2

end MathlibExt.NumberTheory.OeisA79727Wanted
