/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Complex.Norm
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import MathlibExt.Algebra.Polynomial.KasselReutenauerLaurentCoefficients
import Mathlib.Data.Finset.NatDivisors
import Mathlib.NumberTheory.LegendreSymbol.ZModChar
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-!
# Almost multiplicativity of the Kassel–Reutenauer polynomial at a sixth root

Evaluation at a primitive sixth root reduces to evaluation at `1`. A periodic evaluation of
Chebyshev partial sums gives a weighted divisor sum; the coprime divisor decomposition and its
residue weights give the three norm identities.

Source: C. Kassel and C. Reutenauer, *Pairs of Intertwined Integer Sequences*, Journal of Integer
Sequences 29 (2026), Article 26.4.4 (arXiv:2507.15780), Proposition 2.3
(`jis-2026-26.4.4-prop-3`).
-/

open Polynomial

namespace MetaMathlibExt

private theorem add_inv_eq_one_of_isPrimitiveRoot_six {ω : ℂ} (hω : IsPrimitiveRoot ω 6) :
    ω + ω⁻¹ = 1 := by
  have h3 : ω ^ 3 = -1 := by
    have h6 : (ω ^ 3) ^ 2 = 1 := by simpa [← pow_mul] using hω.pow_eq_one
    exact (sq_eq_one_iff.mp h6).resolve_left
      (hω.pow_ne_one_of_pos_of_lt (by decide) (by decide))
  have hne : ω + 1 ≠ 0 := by
    intro h
    have hw : ω = -1 := by linear_combination h
    have h2 : ω ^ 2 = 1 := by rw [hw]; norm_num
    exact hω.pow_ne_one_of_pos_of_lt (by decide) (by decide) h2
  have hfactor : (ω + 1) * (ω ^ 2 - ω + 1) = 0 := by linear_combination h3
  have hq : ω ^ 2 - ω + 1 = 0 := (mul_eq_zero.mp hfactor).resolve_left hne
  apply (mul_right_cancel₀ (hω.ne_zero (by decide)))
  rw [add_mul, inv_mul_cancel₀ (hω.ne_zero (by decide)), one_mul]
  linear_combination hq

private theorem aeval_one_eq_intCast_eval (P : ℤ[X]) :
    aeval (1 : ℂ) P = ((P.eval 1 : ℤ) : ℂ) := by
  simpa using aeval_algebraMap_apply_eq_algebraMap_eval (R := ℤ) (A := ℂ) 1 P

private theorem norm_aeval_add_inv (ω : ℂ) (hω : IsPrimitiveRoot ω 6) (k : ℕ) :
    ‖aeval (ω + ω⁻¹) (kasselReutenauerPoly k)‖ = ((|(kasselReutenauerPoly k).eval 1| : ℤ) : ℝ) := by
  rw [add_inv_eq_one_of_isPrimitiveRoot_six hω, aeval_one_eq_intCast_eval,
    Complex.norm_intCast, Int.cast_abs]

private def sixthPrefix (r : ℤ) : ℤ :=
  if r % 6 = 0 then 1 else if r % 6 = 1 then 2 else if r % 6 = 2 then 1
  else if r % 6 = 3 then -1 else if r % 6 = 4 then -2 else -1

private theorem sixthPrefix_recurrence (r : ℤ) :
    sixthPrefix (r + 2) = sixthPrefix (r + 1) - sixthPrefix r := by
  have hlo := Int.emod_nonneg r (by decide : (6 : ℤ) ≠ 0)
  have hhi := Int.emod_lt_of_pos r (by decide : (0 : ℤ) < 6)
  interval_cases h : r % 6 <;> norm_num [sixthPrefix, Int.add_emod, h]

private theorem sixthPrefix_reflect (r : ℤ) :
    sixthPrefix r = -sixthPrefix (-r - 1) := by
  have hm : (-r - 1) % 6 = (-(r % 6) - 1) % 6 := by omega
  have hlo := Int.emod_nonneg r (by decide : (6 : ℤ) ≠ 0)
  have hhi := Int.emod_lt_of_pos r (by decide : (0 : ℤ) < 6)
  interval_cases h : r % 6 <;> norm_num [sixthPrefix, hm, h]

private theorem partialSum_eval_one (n : ℕ) :
    (chebyshevCPartialSum n).eval 1 = sixthPrefix n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [chebyshevCPartialSum_zero, sixthPrefix]
  | one => simp [chebyshevCPartialSum_one_two.1, sixthPrefix]
  | more n ih ih' =>
    rw [chebyshevCPartialSum_recurrence (n + 1) (by omega)]
    simp only [Nat.add_sub_cancel, eval_sub, eval_mul, eval_X, one_mul, ih, ih']
    simpa only [Nat.cast_add, Nat.cast_one, Nat.cast_ofNat] using
      (sixthPrefix_recurrence (n : ℤ)).symm

private def paritySign (n : ℕ) : ℤ := if n % 2 = 0 then -1 else 1

private def thirdWeight (d t : ℕ) : ℤ :=
  if (d % 3 = 0 ∧ t % 3 = 0) ∨ (d % 3 = 1 ∧ t % 3 = 2) ∨
      (d % 3 = 2 ∧ t % 3 = 1) then -2 else 1

private def divisorWeight (d t : ℕ) : ℤ := ZMod.χ₄ (d : ZMod 4) * thirdWeight d t

private theorem sixthPrefix_weight (d t : ℕ) (hd : Odd d) :
    sixthPrefix ((t : ℤ) - ((d + 1) / 2 : ℕ)) =
      paritySign t * divisorWeight d t := by
  have hodd : d % 2 = 1 := Nat.odd_iff.mp hd
  have hr : ((t : ℤ) - ((d + 1) / 2 : ℕ)) % 6 =
      ((t % 6 : ℕ) - (((d % 12 + 1) / 2 : ℕ) : ℤ)) % 6 := by omega
  have hd4 : d % 4 = (d % 12) % 4 := by omega
  have hd3 : d % 3 = (d % 12) % 3 := by omega
  have ht2 : t % 2 = (t % 6) % 2 := by omega
  have ht3 : t % 3 = (t % 6) % 3 := by omega
  have hdlo := Nat.mod_lt d (by decide : 0 < 12)
  have htlo := Nat.mod_lt t (by decide : 0 < 6)
  have hodd' : (d % 12) % 2 = 1 := by omega
  simp only [sixthPrefix, paritySign, divisorWeight, ZMod.χ₄_nat_eq_if_mod_four, thirdWeight,
    hr, hd4, hd3, ht2, ht3, hodd]
  interval_cases h : d % 12 <;> interval_cases h' : t % 6 <;>
    norm_num [h, h'] at *

private theorem divisorWeight_even (d t : ℕ) (hd : ¬Odd d) : divisorWeight d t = 0 := by
  have hodd : d % 2 ≠ 1 := by simpa only [Nat.odd_iff] using hd
  have heven : d % 2 = 0 := by omega
  simp only [divisorWeight, ZMod.χ₄_nat_eq_if_mod_four, heven, ↓reduceIte, zero_mul]

private theorem signed_endpoint_eval (r : ℤ) :
    (if 0 ≤ r then (chebyshevCPartialSum r.toNat).eval 1 else 0) -
      (if r < 0 then (chebyshevCPartialSum (-r - 1).toNat).eval 1 else 0) =
        sixthPrefix r := by
  by_cases hr : 0 ≤ r
  · simp [hr, not_lt.mpr hr, partialSum_eval_one, Int.toNat_of_nonneg hr]
  · have hneg : r < 0 := by omega
    have hnonneg : 0 ≤ -r - 1 := by omega
    simp only [hr, hneg, ↓reduceIte, partialSum_eval_one, Int.toNat_of_nonneg hnonneg,
      zero_sub]
    exact (sixthPrefix_reflect r).symm

private theorem eval_one_eq_weighted_sum (n : ℕ) :
    (kasselReutenauerPoly n).eval 1 =
      paritySign n * ∑ d ∈ n.divisors, divisorWeight d (n / d) := by
  classical
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have h0 : kasselReutenauerPoly 0 = 0 := by
      simp [kasselReutenauerPoly, kasselReutenauerCoeff]
    simp [h0]
  rw [kasselReutenauerPoly_eq_oddDivisor_sum n hn]
  simp only [eval_sub, eval_finsetSum, Finset.sum_filter, apply_ite, eval_zero]
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d hd
  by_cases hodd : Odd d
  · simp only [hodd, true_and]
    rw [signed_endpoint_eval, sixthPrefix_weight d (n / d) hodd]
    have hdm := Nat.div_mul_cancel (Nat.dvd_of_mem_divisors hd)
    have hmod := congrArg (fun k : ℕ => k % 2) hdm
    rw [Nat.mul_mod, Nat.odd_iff.mp hodd, mul_one, Nat.mod_mod] at hmod
    simp only [paritySign, hmod]
  · simp [hodd, divisorWeight_even d (n / d) hodd]

private theorem abs_eval_eq_abs_weighted_sum (n : ℕ) :
    |(kasselReutenauerPoly n).eval 1| =
      |∑ d ∈ n.divisors, divisorWeight d (n / d)| := by
  rw [eval_one_eq_weighted_sum n, abs_mul]
  have hsign : |paritySign n| = 1 := by
    unfold paritySign
    split <;> norm_num
  rw [hsign, one_mul]

private def residueFactor (m n : ℕ) : ℤ :=
  if m % 3 = 0 ∧ n % 3 = 2 then -2 else if m % 3 = 2 ∧ n % 3 = 2 then 4 else 1

private theorem thirdWeight_product (a b c e : ℕ)
    (hres : (a * b) % 3 = 0 ∧ (c * e) % 3 = 1 ∨
      (a * b) % 3 = 1 ∧ (c * e) % 3 = 1 ∨
      (a * b) % 3 = 1 ∧ (c * e) % 3 = 2 ∨
      (a * b) % 3 = 0 ∧ (c * e) % 3 = 2 ∨
      (a * b) % 3 = 2 ∧ (c * e) % 3 = 2) :
    thirdWeight a b * thirdWeight c e =
      residueFactor (a * b) (c * e) * thirdWeight (a * c) (b * e) := by
  have ha := Nat.mod_lt a (by decide : 0 < 3)
  have hb := Nat.mod_lt b (by decide : 0 < 3)
  have hc := Nat.mod_lt c (by decide : 0 < 3)
  have he := Nat.mod_lt e (by decide : 0 < 3)
  simp only [thirdWeight, residueFactor]
  rw [Nat.mul_mod a b, Nat.mul_mod c e] at hres ⊢
  rw [Nat.mul_mod a c, Nat.mul_mod b e]
  interval_cases h : a % 3 <;> interval_cases h' : b % 3 <;>
    interval_cases h'' : c % 3 <;> interval_cases h''' : e % 3 <;>
      norm_num [h, h', h'', h'''] at *

private theorem divisorWeight_product (a b c e : ℕ)
    (hres : (a * b) % 3 = 0 ∧ (c * e) % 3 = 1 ∨
      (a * b) % 3 = 1 ∧ (c * e) % 3 = 1 ∨
      (a * b) % 3 = 1 ∧ (c * e) % 3 = 2 ∨
      (a * b) % 3 = 0 ∧ (c * e) % 3 = 2 ∨
      (a * b) % 3 = 2 ∧ (c * e) % 3 = 2) :
    divisorWeight a b * divisorWeight c e =
      residueFactor (a * b) (c * e) * divisorWeight (a * c) (b * e) := by
  unfold divisorWeight
  rw [Nat.cast_mul, map_mul]
  calc
    ZMod.χ₄ (a : ZMod 4) * thirdWeight a b * (ZMod.χ₄ (c : ZMod 4) * thirdWeight c e) =
        (ZMod.χ₄ (a : ZMod 4) * ZMod.χ₄ (c : ZMod 4)) *
          (thirdWeight a b * thirdWeight c e) := by ring
    _ = _ := by rw [thirdWeight_product a b c e hres]; ring

private theorem weighted_sum_almost_mul (m n : ℕ)
    (hmn : m.Coprime n)
    (hres : m % 3 = 0 ∧ n % 3 = 1 ∨ m % 3 = 1 ∧ n % 3 = 1 ∨
      m % 3 = 1 ∧ n % 3 = 2 ∨ m % 3 = 0 ∧ n % 3 = 2 ∨ m % 3 = 2 ∧ n % 3 = 2) :
    (∑ a ∈ m.divisors, divisorWeight a (m / a)) *
      (∑ b ∈ n.divisors, divisorWeight b (n / b)) =
        residueFactor m n * ∑ d ∈ (m * n).divisors, divisorWeight d (m * n / d) := by
  rw [Finset.sum_mul_sum, ← Finset.sum_product', Nat.divisors_mul, Finset.mul_def,
    Finset.sum_image hmn.mul_injOn_divisors, Finset.mul_sum]
  apply Finset.sum_congr rfl
  rintro ⟨a, b⟩ hab
  obtain ⟨ha, hb⟩ := Finset.mem_product.mp hab
  have hma := Nat.dvd_of_mem_divisors ha
  have hnb := Nat.dvd_of_mem_divisors hb
  simpa only [Nat.mul_div_cancel' hma, Nat.mul_div_cancel' hnb, Nat.div_mul_div_comm hma hnb]
    using divisorWeight_product a (m / a) b (n / b)
      (by rwa [Nat.mul_div_cancel' hma, Nat.mul_div_cancel' hnb])

private theorem abs_eval_relation (m n : ℕ)
    (hmn : m.Coprime n)
    (hres : m % 3 = 0 ∧ n % 3 = 1 ∨ m % 3 = 1 ∧ n % 3 = 1 ∨
      m % 3 = 1 ∧ n % 3 = 2 ∨ m % 3 = 0 ∧ n % 3 = 2 ∨ m % 3 = 2 ∧ n % 3 = 2) :
    |(kasselReutenauerPoly m).eval 1| * |(kasselReutenauerPoly n).eval 1| =
      |residueFactor m n| * |(kasselReutenauerPoly (m * n)).eval 1| := by
  rw [abs_eval_eq_abs_weighted_sum m, abs_eval_eq_abs_weighted_sum n,
    abs_eval_eq_abs_weighted_sum (m * n)]
  simpa only [abs_mul] using congrArg abs (weighted_sum_almost_mul m n hmn hres)

/-- Integer core of almost multiplicativity: the three relations for
`|(kasselReutenauerPoly _).eval 1|`. -/
private theorem abs_eval_almost_multiplicative (m n : ℕ)
    (hmn : m.Coprime n) :
    ((m % 3 = 0 ∧ n % 3 = 1 ∨ m % 3 = 1 ∧ n % 3 = 1 ∨ m % 3 = 1 ∧ n % 3 = 2) →
        |(kasselReutenauerPoly m).eval 1| * |(kasselReutenauerPoly n).eval 1| =
          |(kasselReutenauerPoly (m * n)).eval 1|) ∧
      (m % 3 = 0 ∧ n % 3 = 2 →
        |(kasselReutenauerPoly m).eval 1| * |(kasselReutenauerPoly n).eval 1| =
          2 * |(kasselReutenauerPoly (m * n)).eval 1|) ∧
      (m % 3 = 2 ∧ n % 3 = 2 →
        |(kasselReutenauerPoly m).eval 1| * |(kasselReutenauerPoly n).eval 1| =
          4 * |(kasselReutenauerPoly (m * n)).eval 1|) := by
  refine ⟨fun h => h.elim ?_ (fun h' => h'.elim ?_ ?_), ?_, ?_⟩
  all_goals
    rintro ⟨hm, hn⟩
    simpa [residueFactor, hm, hn] using abs_eval_relation m n hmn (by simp [hm, hn])

/-- **Almost multiplicativity at a primitive sixth root of unity.** Let $\omega \in \mathbb{C}$ be a
primitive sixth root of unity, and for every natural number $n$ let
$v_n = |\bar P_n(\omega + \omega^{-1})|$, where $\bar P_n$ is the Kassel–Reutenauer polynomial.
Let $m, n$ be coprime natural numbers. Then
$v_m v_n = v_{mn}$ if $(m \bmod 3, n \bmod 3)$ is $(0, 1)$, $(1, 1)$ or $(1, 2)$;
$v_m v_n = 2 v_{mn}$ if $(m \bmod 3, n \bmod 3) = (0, 2)$; and $v_m v_n = 4 v_{mn}$ if
$(m \bmod 3, n \bmod 3) = (2, 2)$. The residue pairs are ordered: nothing is claimed for the
swapped pairs.

Since $|\omega| = 1$, $v_n$ is the absolute value $|P_n(\omega)|$ of the paper's polynomial
$P_n(q) = q^{n-1} \bar P_n(q + q^{-1})$.

The source's Proposition 2.3 is the special case $m, n \ge 1$. If $m = 0$ or $n = 0$, coprimality
forces the other index to be $1$ and $v_0 = 0$, since $\bar P_0 = 0$ by the library's convention;
then only the case $(m \bmod 3, n \bmod 3) = (0, 1)$ can apply, and it reads $0 = 0$.

Source: C. Kassel and C. Reutenauer, *Pairs of Intertwined Integer Sequences*,
Journal of Integer Sequences 29 (2026), Article 26.4.4, Proposition 2.3
(`jis-2026-26.4.4-prop-3`). -/
public theorem kasselReutenauerPoly_norm_almost_multiplicative_sixth (ω : ℂ)
    (hω : IsPrimitiveRoot ω 6) (m n : ℕ) (hmn : m.Coprime n) :
    ((m % 3 = 0 ∧ n % 3 = 1 ∨ m % 3 = 1 ∧ n % 3 = 1 ∨ m % 3 = 1 ∧ n % 3 = 2) →
        ‖aeval (ω + ω⁻¹) (kasselReutenauerPoly m)‖ * ‖aeval (ω + ω⁻¹) (kasselReutenauerPoly n)‖ =
          ‖aeval (ω + ω⁻¹) (kasselReutenauerPoly (m * n))‖) ∧
      (m % 3 = 0 ∧ n % 3 = 2 →
        ‖aeval (ω + ω⁻¹) (kasselReutenauerPoly m)‖ * ‖aeval (ω + ω⁻¹) (kasselReutenauerPoly n)‖ =
          2 * ‖aeval (ω + ω⁻¹) (kasselReutenauerPoly (m * n))‖) ∧
      (m % 3 = 2 ∧ n % 3 = 2 →
        ‖aeval (ω + ω⁻¹) (kasselReutenauerPoly m)‖ * ‖aeval (ω + ω⁻¹) (kasselReutenauerPoly n)‖ =
          4 * ‖aeval (ω + ω⁻¹) (kasselReutenauerPoly (m * n))‖)
    := by
  simp only [norm_aeval_add_inv ω hω]
  exact_mod_cast abs_eval_almost_multiplicative m n hmn

end MetaMathlibExt
