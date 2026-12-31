/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ModularForms.FormalHeckeReduction
import MathlibExt.NumberTheory.ModularForms.HeckeMultiplicative

/-!
# Formal Hecke eigensystems from prime values

At a positive index, isolate one prime in the product of the prime-power coefficients.
Changing its exponent leaves every other factor fixed. This gives the recursion even when
some coefficients vanish or the coefficient ring has zero divisors.
-/

open FormalHecke MetaMathlibExt.HeckeMultiplicative
open ArithmeticFunction (ofPrimePowerValues isMultiplicative_ofPrimePowerValues)

namespace MathlibExt

variable {A : Type*} [CommRing A]

private lemma exists_prescribed (e α : ℕ → A) :
    ∃! a, (a 0 = 0 ∧ IsEigensystem e a) ∧ ∀ p : ℕ, p.Prime → a p = α p := by
  let f (p : ℕ) := heckeSeq (α p) (e p)
  let a := ofPrimePowerValues f
  have hmul : a.IsMultiplicative := isMultiplicative_ofPrimePowerValues f
  have hpp (p : ℕ) (hp : p.Prime) (r : ℕ) : a (p ^ r) = heckeSeq (α p) (e p) r := by
    rw [← heckeMult_prime_pow α e hp,
      heckeMult_eq_ofPrimePowerValues α e (pow_ne_zero r hp.ne_zero)]
  have hap (p : ℕ) (hp : p.Prime) : a p = α p := by
    simpa only [pow_one, heckeSeq] using hpp p hp 1
  refine ⟨a, ⟨⟨ArithmeticFunction.map_zero, hmul.map_one, ?_⟩, hap⟩, ?_⟩
  · intro p hp n
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    obtain ⟨k, m, hm, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn p hp.ne_one
    have hcop := hp.coprime_iff_not_dvd.mpr hm
    have hpow (r : ℕ) : a (p ^ r * m) = heckeSeq (α p) (e p) r * a m := by
      rw [hmul.map_mul_of_coprime (hcop.pow_left r), hpp p hp]
    cases k with
    | zero =>
      rw [pow_zero, one_mul, ite_eq_right hm, mul_zero, add_zero, hmul.map_mul_of_coprime hcop]
    | succ k =>
      have hd : p ∣ p ^ (k + 1) * m := dvd_mul_of_dvd_left (dvd_pow_self p k.succ_ne_zero) m
      have hdiv : p ^ (k + 1) * m / p = p ^ k * m := by
        rw [pow_succ', mul_assoc, Nat.mul_div_cancel_left _ hp.pos]
      rw [ite_eq_left hd, hdiv, ← mul_assoc, ← pow_succ', hpow, hpow, hpow, hap p hp,
        heckeSeq, sub_mul, mul_assoc, mul_assoc, sub_add_cancel]
  · rintro b ⟨⟨hb0, hb⟩, hbp⟩
    -- At level one the recursion determines every positive coefficient.
    have hc : IsHeckeRec α e 1 b := by
      intro p hp _ n
      rw [hb.2 p hp n, hbp p hp]
    funext n
    rcases eq_or_ne n 0 with rfl | hn
    · exact hb0.trans ArithmeticFunction.map_zero.symm
    simpa only [one_mul, hb.1, heckeMult_eq_ofPrimePowerValues α e hn] using
      mul_eq_mul_heckeMult hc 1 n hn (by simp) (by simp)

/-- **Eigensystems with prescribed values at the primes, and their reduction.** Over any
commutative ring, given `e` and arbitrary prime values `α`, there is a unique formal Hecke
eigensystem vanishing at zero with those prime values. It takes value one at one and satisfies
$a_{pn}+e_p a_{n/p}=a_p a_n$ for every prime $p$ and every $n\ge 0$, with $a_{n/p}=0$ when
$p\nmid n$. Under any ring homomorphism it reduces to a given eigensystem vanishing at zero
if the prime values match. For a surjection a lift exists, with any choice of prime lifts. -/
public theorem prescribed_prime_eigensystem (e : ℕ → A) :
    (∀ α : ℕ → A, ∃! a, (a 0 = 0 ∧ IsEigensystem e a) ∧ ∀ p : ℕ, p.Prime → a p = α p) ∧
    ∀ {B : Type*} [CommRing B] (π : A →+* B) (b : ℕ → B), b 0 = 0 ∧ IsEigensystem (π ∘ e) b →
      (∀ a, (a 0 = 0 ∧ IsEigensystem e a) → (∀ p : ℕ, p.Prime → π (a p) = b p) → π ∘ a = b) ∧
      (Function.Surjective π → (∃ a, (a 0 = 0 ∧ IsEigensystem e a) ∧ π ∘ a = b) ∧
        ∀ α : ℕ → A, (∀ p : ℕ, p.Prime → π (α p) = b p) →
          ∃ a, (a 0 = 0 ∧ IsEigensystem e a) ∧ (∀ p : ℕ, p.Prime → a p = α p) ∧ π ∘ a = b) := by
  refine ⟨exists_prescribed e, ?_⟩
  intro B _ π b hb
  have reduce (a : ℕ → A) (ha : a 0 = 0 ∧ IsEigensystem e a)
      (hp : ∀ p : ℕ, p.Prime → π (a p) = b p) : π ∘ a = b := by
    apply (exists_prescribed (π ∘ e) b).unique _ ⟨hb, fun _ _ ↦ rfl⟩
    refine ⟨⟨by simp [ha.1], by simp [ha.2.1], ?_⟩, hp⟩
    intro p hprime n
    simpa only [Function.comp_apply, map_add, map_mul, apply_ite π, map_zero] using
      congrArg π (ha.2.2 p hprime n)
  refine ⟨reduce, fun hπ ↦ ?_⟩
  have lift (α : ℕ → A) (hα : ∀ p : ℕ, p.Prime → π (α p) = b p) :
      ∃ a, (a 0 = 0 ∧ IsEigensystem e a) ∧ (∀ p : ℕ, p.Prime → a p = α p) ∧ π ∘ a = b := by
    obtain ⟨a, ⟨ha, hap⟩, _⟩ := exists_prescribed e α
    exact ⟨a, ha, hap, reduce a ha fun p hp ↦ (congrArg π (hap p hp)).trans (hα p hp)⟩
  obtain ⟨a, ha, _, hab⟩ := lift (Function.surjInv hπ ∘ b) fun _ _ ↦ Function.surjInv_eq hπ _
  exact ⟨⟨a, ha, hab⟩, lift⟩

end MathlibExt
