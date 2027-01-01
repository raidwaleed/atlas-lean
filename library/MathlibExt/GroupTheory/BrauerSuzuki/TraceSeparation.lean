/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.Group
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.Archimedean.Basic

/-!
# Twisted trace separation

For a permutation `p` of a finite set with only even cycles and a `p`-invariant integral
kernel `D` squaring to an odd multiple of itself, doubling shows that the twisted trace
`∑ x, D x (p x)` vanishes. A conjugacy average then separates values of
class functions invariant under odd powers.
-/

namespace BrauerSuzuki

open Finset

variable {A : Type*} [Fintype A]

private def doublePerm (p : Equiv.Perm A) : Equiv.Perm (A × A) :=
  (Equiv.prodComm A A).trans ((Equiv.refl A).prodCongr p)

private def tensorKernel (D : A → A → ℤ) (x y : A × A) := D x.1 y.1 * D x.2 y.2

private def Periods (p : Equiv.Perm A) (k : ℕ) := ∀ x n, (p ^ n) x = x → 2 ^ k ∣ n

omit [Fintype A] in
private lemma doublePerm_pow (p : Equiv.Perm A) (x : A × A) (n : ℕ) :
    (doublePerm p ^ (2 * n)) x = ((p ^ n) x.1, (p ^ n) x.2) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ, Nat.add_comm (2 * n), pow_add, Equiv.Perm.mul_apply, ih, pow_succ']
    simp [pow_succ' p n, doublePerm, Equiv.Perm.mul_apply]

-- A period on pairs is even by considering twice that period. Half the period
-- then fixes both coordinates of the pair.
omit [Fintype A] in
private lemma periods_doublePerm (p : Equiv.Perm A) (k : ℕ) (hk : 0 < k) (h : Periods p k) :
    Periods (doublePerm p) (k + 1) := by
  intro x n hn
  have ht := doublePerm_pow p x n
  rw [two_mul, pow_add, Equiv.Perm.mul_apply, hn, hn] at ht
  have hd : 2 ^ k ∣ n := h x.1 n (congrArg Prod.fst ht.symm)
  have hd2 : 2 ∣ n := dvd_trans (by simpa using (pow_dvd_pow 2 hk : 2 ^ 1 ∣ (2 : ℕ) ^ k)) hd
  obtain ⟨m, rfl⟩ := hd2
  rw [doublePerm_pow] at hn
  rw [pow_succ']
  exact Nat.mul_dvd_mul_left _ (h x.1 m (congrArg Prod.fst hn))

private lemma tensorKernel_sq (D : A → A → ℤ) (c : ℤ)
    (s : ∀ x y, ∑ z, D x z * D z y = c * D x y)
    (x y : A × A) : ∑ z, tensorKernel D x z * tensorKernel D z y = c * c * tensorKernel D x y := by
  simp only [Fintype.sum_prod_type, tensorKernel, mul_mul_mul_comm (D x.1 _)]
  rw [← sum_mul_sum, s, s]
  ring

omit [Fintype A] in
private lemma tensorKernel_invariant (p : Equiv.Perm A) (D : A → A → ℤ)
    (h : ∀ x y, D (p x) (p y) = D x y)
    (x y : A × A) : tensorKernel D (doublePerm p x) (doublePerm p y) = tensorKernel D x y := by
  change D x.2 y.2 * D (p x.1) (p y.1) = D x.1 y.1 * D x.2 y.2
  rw [h, mul_comm]

private lemma twistedTrace_doublePerm (p : Equiv.Perm A) (D : A → A → ℤ) (c : ℤ)
    (s : ∀ x y, ∑ z, D x z * D z y = c * D x y) :
    ∑ x, tensorKernel D x (doublePerm p x) = c * ∑ x, D x (p x) := by
  rw [Fintype.sum_prod_type, mul_sum]
  apply sum_congr rfl
  intro a _
  exact s a (p a)

-- Group the sum by the cycles of `p`. No point is fixed as `0 < k`, the function `f` is
-- constant on each cycle, and the length of a cycle is a period of its points.
private lemma dvd_orbit_sum (p : Equiv.Perm A) (k : ℕ) (hk : 0 < k) (h : Periods p k)
    (f : A → ℤ) (hf : ∀ x, f (p x) = f x) : (2 : ℤ) ^ k ∣ ∑ x, f x := by
  classical
  rw [sum_partition (Equiv.Perm.SameCycle.setoid p)]
  refine dvd_sum fun q hq => ?_
  obtain ⟨x, -, rfl⟩ := mem_image.mp hq
  have hx : x ∈ p.supportFinset := Equiv.Perm.mem_supportFinset_iff.mpr fun he =>
    (Nat.one_lt_two_pow hk.ne').ne' (Nat.dvd_one.mp (h x 1 (by simpa using he)))
  have hs : ({y | (⟦y⟧ : Quotient (Equiv.Perm.SameCycle.setoid p)) = ⟦x⟧} : Finset A) =
      (p.cycleOf x).supportFinset := by
    ext y
    rw [mem_filter_univ, Quotient.eq, Equiv.Perm.mem_supportFinset_cycleOf_iff, and_iff_left hx]
    exact Equiv.Perm.sameCycle_comm
  have hh : ∀ y ∈ (p.cycleOf x).supportFinset, f y = f x := by
    intro y hy
    obtain ⟨n, rfl⟩ := (Equiv.Perm.mem_supportFinset_cycleOf_iff.mp hy).1.exists_nat_pow_eq
    clear hy
    induction n with
    | zero => rfl
    | succ n ih => rw [pow_succ', Equiv.Perm.mul_apply, hf, ih]
  rw [hs, sum_congr rfl hh, sum_const, nsmul_eq_mul]
  refine dvd_mul_of_dvd_left ?_ _
  rw [← (p.isCycle_cycleOf (Equiv.Perm.mem_supportFinset_iff.mp hx)).orderOf]
  exact_mod_cast h x _ (by rw [← p.cycleOf_pow_apply_self, pow_orderOf_eq_one]; rfl)

-- Each doubling improves the divisor of every period, but multiplies the twisted
-- trace only by the odd scale. Induct with the underlying finite set generalized.
private lemma dvd_twistedTrace (n : ℕ) :
    ∀ {A : Type*} [Fintype A] (p : Equiv.Perm A) (k : ℕ), 0 < k → Periods p k →
    ∀ (D : A → A → ℤ) (c : ℤ), Odd c → (∀ x y, ∑ z, D x z * D z y = c * D x y) →
    (∀ x y, D (p x) (p y) = D x y) → (2 : ℤ) ^ (k + n) ∣ ∑ x, D x (p x) := by
  induction n with
  | zero =>
    intro A i p k hk h D c hc hs hi
    exact dvd_orbit_sum p k hk h (fun x => D x (p x)) (fun x => hi x (p x))
  | succ n ih =>
    intro A i p k hk h D c hc hs hi
    have step := ih (doublePerm p) (k + 1) (by omega) (periods_doublePerm p k hk h)
      (tensorKernel D) (c * c)
      (hc.mul hc) (tensorKernel_sq D c hs) (tensorKernel_invariant p D hi)
    rw [twistedTrace_doublePerm p D c hs, show k + 1 + n = k + n.succ by omega] at step
    have cop : IsCoprime (2 : ℤ) c := by
      obtain ⟨a, ha⟩ := hc
      exact ⟨-a, 1, by rw [ha]; ring⟩
    exact cop.pow_left.dvd_of_dvd_mul_left step

private lemma twistedTrace_eq_zero (p : Equiv.Perm A) (h : Periods p 1) (D : A → A → ℤ)
    (c : ℤ) (hc : Odd c)
    (hs : ∀ x y, ∑ z, D x z * D z y = c * D x y) (hi : ∀ x y, D (p x) (p y) = D x y) :
    ∑ x, D x (p x) = 0 := by
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (∑ x, D x (p x)).natAbs (show 1 < (2 : ℕ) by decide)
  apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (dvd_twistedTrace n p 1 (by decide) h D c hc hs hi)
  rw [Int.natAbs_pow]
  exact lt_of_lt_of_le hn (Nat.pow_le_pow_right (by decide) (by omega))

variable {G : Type*} [Group G] [Fintype G]

private def twist (g x : G) : Equiv.Perm G :=
  (Equiv.mulLeft g⁻¹).trans (Equiv.mulRight x)

omit [Fintype G] in
private lemma twist_pow (g x y : G) (n : ℕ) :
    (twist g x ^ n) y = (g ^ n)⁻¹ * y * x ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ih, pow_succ, pow_succ]
    simp only [twist, Equiv.trans_apply, Equiv.coe_mulLeft, Equiv.coe_mulRight, mul_inv_rev,
      mul_assoc]

-- An odd period would make odd powers conjugate. This detects the off-diagonal
-- entries after summing over the conjugacy class, not entry by entry.
private lemma sum_conjugates_eq_zero (D : G → G → ℤ) (c : ℤ) (hc : Odd c)
    (hs : ∀ x y, ∑ z, D x z * D z y = c * D x y)
    (hi : ∀ g x y z, D (g * y * x) (g * z * x) = D y z)
    (f : G → ℂ) (hf : ∀ y x, f (y * x * y⁻¹) = f x) (ho : ∀ y (n : ℕ), Odd n → f (y ^ n) = f y)
    (g x : G) (hn : f g ≠ f x) : ∑ y, D g (y * x * y⁻¹) = 0 := by
  have hp : Periods (twist g x) 1 := by
    intro y n he
    rw [twist_pow] at he
    rw [pow_one, ← even_iff_two_dvd]
    by_contra heven
    have hodd := Nat.not_even_iff_odd.mp heven
    have hy : y * x ^ n * y⁻¹ = g ^ n := by
      rwa [mul_inv_eq_iff_eq_mul, ← inv_mul_eq_iff_eq_mul, ← mul_assoc]
    apply hn
    rw [← ho g n hodd, ← hy, hf, ho _ n hodd]
  refine (sum_congr rfl fun y _ => ?_).trans
    (twistedTrace_eq_zero (twist g x) hp D c hc hs (hi g⁻¹ x))
  rw [← hi g y⁻¹ y (twist g x y)]
  simp only [twist, Equiv.trans_apply, Equiv.coe_mulLeft, Equiv.coe_mulRight]
  congr 1 <;> group

/-- On a finite group an integral kernel invariant under simultaneous left and right
translations whose square is an odd multiple of itself commutes, on class functions, with
multiplication by any complex class function invariant under odd natural powers. -/
public theorem commute_of_odd_powers (D : G → G → ℤ) (c : ℤ) (hc : Odd c)
    (hs : ∀ x y, ∑ z, D x z * D z y = c * D x y)
    (hi : ∀ g x y z, D (g * y * x) (g * z * x) = D y z)
    (f : G → ℂ) (hf : ∀ y x, f (y * x * y⁻¹) = f x) (ho : ∀ y (n : ℕ), Odd n → f (y ^ n) = f y)
    (w : G → ℂ) (hw : ∀ y x, w (y * x * y⁻¹) = w x) (g : G) :
    ∑ x, (D g x : ℂ) * (f x * w x) = f g * ∑ x, (D g x : ℂ) * w x := by
  rw [mul_sum, ← sub_eq_zero, ← sum_sub_distrib]
  let H (x : G) := (D g x : ℂ) * (f x * w x) - f g * ((D g x : ℂ) * w x)
  have step (x : G) : ∑ y, H (y * x * y⁻¹) = 0 := by
    by_cases e : f g = f x
    · simp [H, hf, e, mul_left_comm]
    simp only [H, hf, hw, sum_sub_distrib, ← mul_sum, ← sum_mul, ← Int.cast_sum,
      sum_conjugates_eq_zero D c hc hs hi f hf ho g x e,
      Int.cast_zero, zero_mul, mul_zero, sub_zero]
  have sub (y : G) : ∑ x, H (y * x * y⁻¹) = ∑ x, H x :=
    Fintype.sum_equiv (MulAut.conj y).toEquiv _ _ fun _ => rfl
  have z : ∑ y, ∑ x, H (y * x * y⁻¹) = 0 := sum_comm.trans (sum_eq_zero fun x _ => step x)
  simp only [sub, sum_const, card_univ, nsmul_eq_mul] at z
  exact (mul_eq_zero.mp z).resolve_left (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)

end BrauerSuzuki
