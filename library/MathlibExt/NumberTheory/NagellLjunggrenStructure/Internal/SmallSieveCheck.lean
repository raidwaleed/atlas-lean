/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.Tactic.LinearCombination

namespace MetaMathlibExt.NagellLjunggrenStructure.Internal.SmallSieve

-- All arithmetic in the certificate is on natural-number representatives.
@[expose] public def power (a i t : ℕ) : ℕ := Nat.pow a i % t

private lemma power_def (a i t : ℕ) : power a i t = a ^ i % t := rfl

@[expose] public def eqm (t a b : ℕ) : Bool := a % t == b % t

@[expose] public def subm (t a b : ℕ) : ℕ := (a + t - b % t) % t

@[expose] public def reject (t d m N D y v : ℕ) : Bool :=
  let a := subm t N (D * y)
  let b := subm t N (D * v)
  !eqm t a 0 && !eqm t b 0 &&
    !eqm t (power (power y m t * a % t) d t) (power b d t)

-- A candidate is represented by N/D, so the tests need no inversion.
@[expose] public def ruled (r t d z m N D : ℕ) : Bool :=
  eqm t D 0 || eqm t N 0 || eqm t N D || eqm t (N + D) 0 ||
    (List.range (r / 2 - 1)).any fun j =>
      reject t d m N D (power z (j + 2) t) (power z (r - (j + 2)) t)

-- For an ordinary ratio take m = 0. With the extra phase z^m the
-- first equation gives (z^m - w) X = z^m z - w / z for a d-th root of unity w.
@[expose] public def checkTwist (r l t z g m : ℕ) : Bool :=
  let d := (t - 1) / l
  let v := power z (r - 1) t
  let q := power z m t
  (t - 1) % r == 0 && (t - 1) % l == 0 && !eqm t z 1 && eqm t (power z r t) 1 &&
    eqm t (power g d t) 1 && ruled r t d z m z 1 && ruled r t d z m v 1 &&
    (List.range d).all fun i =>
      let w := power g i t
      (i == 0 || !eqm t w 1) && ruled r t d z m (subm t (q * z) (w * v)) (subm t q w)

@[expose] public def check (r l t z g : ℕ) : Bool := checkTwist r l t z g 0

variable {r l t z g d m : ℕ} [Fact t.Prime]

private lemma eqm_iff (a b : ℕ) : eqm t a b = true ↔ (a : ZMod t) = b := by
  rw [eqm, beq_iff_eq, ZMod.natCast_eq_natCast_iff]
  rfl

private lemma neqm_iff (a b : ℕ) : (!eqm t a b) = true ↔ (a : ZMod t) ≠ b := by
  rw [Bool.not_eq_true', ← Bool.not_eq_true, eqm_iff]

private lemma cast_subm (a b : ℕ) : (subm t a b : ZMod t) = a - (b : ZMod t) := by
  have ht := (Fact.out : t.Prime).pos
  rw [subm, ZMod.natCast_mod, Nat.cast_sub ((Nat.mod_lt b ht).le.trans (Nat.le_add_left _ _)),
    Nat.cast_add, ZMod.natCast_self, ZMod.natCast_mod, add_zero]

private lemma cast_pow (a i : ℕ) : (power a i t : ZMod t) = (a : ZMod t) ^ i := by
  rw [power_def, ZMod.natCast_mod, Nat.cast_pow]

private lemma root_of_checks {y : ZMod t} (hd : 0 < d) (hy : y ^ d = 1)
    (h : ∀ i < d, i = 0 ∨ y ^ i ≠ 1) : IsPrimitiveRoot y d := by
  rw [IsPrimitiveRoot.iff_orderOf, orderOf_eq_iff hd]
  exact ⟨hy, fun i hi hi' => (h i hi).resolve_left hi'.ne'⟩

private lemma cast_inverse (hz : IsPrimitiveRoot (z : ZMod t) r) {i : ℕ} (hi : i ≤ r) :
    (power z (r - i) t : ZMod t) = ((z : ZMod t) ^ i)⁻¹ := by
  rw [cast_pow]
  apply eq_inv_of_mul_eq_one_left
  rw [← pow_add, Nat.sub_add_cancel hi, hz.pow_eq_one]

private def Fits (r d m : ℕ) (x : ZMod t) : Prop := ∀ y : ZMod t, IsPrimitiveRoot y r →
  x ≠ y → x ≠ y⁻¹ → (y ^ m * (x - y)) ^ d = (x - y⁻¹) ^ d

private def Trivial (x : ZMod t) : Prop := x = 0 ∨ x = 1 ∨ x = -1

private lemma not_rejected {x : ZMod t} {N D y v : ℕ} (hx : Fits r d m x)
    (hN : (N : ZMod t) = D * x) (hy : IsPrimitiveRoot (y : ZMod t) r)
    (hv : (v : ZMod t) = (y : ZMod t)⁻¹) : reject t d m N D y v ≠ true := by
  intro h
  simp only [reject, Bool.and_eq_true, neqm_iff, cast_pow, cast_subm, Nat.cast_zero,
    ZMod.natCast_mod, Nat.cast_mul, hN, hv, ← mul_sub] at h
  obtain ⟨⟨ha, hb⟩, hne⟩ := h
  have hxy : x ≠ y := fun he => ha (by rw [he, sub_self, mul_zero])
  have hxv : x ≠ (y : ZMod t)⁻¹ := fun he => hb (by rw [he, sub_self, mul_zero])
  apply hne
  rw [mul_left_comm, mul_pow (D : ZMod t), mul_pow (D : ZMod t), hx _ hy hxy hxv]

private lemma ruled_sound {x : ZMod t} {N D : ℕ} (hr : r.Prime)
    (hz : IsPrimitiveRoot (z : ZMod t) r) (hx : Fits r d m x) (hN : (N : ZMod t) = D * x)
    (hD : (D : ZMod t) ≠ 0) (h : ruled r t d z m N D = true) : Trivial x := by
  simp only [ruled, Bool.or_eq_true, eqm_iff, Nat.cast_add, Nat.cast_zero, List.any_eq_true,
    List.mem_range] at h
  rcases h with ((((h | h) | h) | h) | ⟨j, hj, h⟩)
  · exact (hD h).elim
  · exact .inl (mul_left_cancel₀ hD (by rw [← hN, mul_zero, h]))
  · exact .inr (.inl (mul_left_cancel₀ hD (by rw [← hN, mul_one, h])))
  · refine .inr (.inr (mul_left_cancel₀ hD ?_))
    rwa [← hN, mul_neg_one, eq_neg_iff_add_eq_zero]
  · have hlt : j + 2 < r := by omega
    have hcop : (j + 2).Coprime r :=
      (hr.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by omega) hlt)).symm
    refine (not_rejected hx hN ?_ ?_ h).elim
    · rw [cast_pow]
      exact hz.pow_of_coprime _ hcop
    · rw [cast_pow z (j + 2)]
      exact cast_inverse hz hlt.le

omit [Fact t.Prime] in
public theorem check_divides (h : checkTwist r l t z g m = true) : l ∣ t - 1 := by
  simp only [checkTwist, Bool.and_eq_true, beq_iff_eq] at h
  exact Nat.dvd_of_mod_eq_zero h.1.1.1.1.1.1.2

public lemma check_root (hr : r.Prime) (h : checkTwist r l t z g m = true) :
    IsPrimitiveRoot (z : ZMod t) r := by
  have : Fact r.Prime := ⟨hr⟩
  simp only [checkTwist, Bool.and_eq_true, neqm_iff, eqm_iff, cast_pow, Nat.cast_one] at h
  exact IsPrimitiveRoot.iff_orderOf.mpr (orderOf_eq_prime h.1.1.1.1.2 h.1.1.1.1.1.2)

public theorem check_residues {x : ZMod t} (hr : r.Prime) (hr3 : 3 ≤ r) (hl : 0 < l)
    (h : checkTwist r l t z g m = true)
    (hx : ∀ y : ZMod t, IsPrimitiveRoot y r → x ≠ y → x ≠ y⁻¹ →
      (y ^ m * (x - y)) ^ ((t - 1) / l) = (x - y⁻¹) ^ ((t - 1) / l)) :
    x = 0 ∨ x = 1 ∨ x = -1 := by
  let d := (t - 1) / l
  have ht := (Fact.out : t.Prime).one_lt
  have hd : 0 < d := Nat.div_pos (Nat.le_of_dvd (by omega) (check_divides h)) hl
  have : NeZero d := ⟨hd.ne'⟩
  have hz := check_root hr h
  simp only [checkTwist, Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true,
    beq_iff_eq, neqm_iff, eqm_iff, cast_pow, Nat.cast_one] at h
  obtain ⟨⟨⟨⟨_, hgpow⟩, hfirst⟩, hsecond⟩, hall⟩ := h
  have hg : IsPrimitiveRoot (g : ZMod t) d :=
    root_of_checks hd hgpow (fun i hi => (hall i hi).1)
  have hv : (power z (r - 1) t : ZMod t) = (z : ZMod t)⁻¹ := by
    simpa only [pow_one] using cast_inverse hz (show 1 ≤ r by omega)
  change Fits r d m x at hx
  by_cases hx₁ : x = (z : ZMod t)
  · exact ruled_sound hr hz hx (by simp [hx₁]) (by simp) hfirst
  by_cases hx₂ : x = (z : ZMod t)⁻¹
  · exact ruled_sound hr hz hx (by simp [hx₂, hv]) (by simp) hsecond
  have hden := sub_ne_zero.mpr hx₂
  have hw : ((z ^ m * (x - z)) / (x - (z : ZMod t)⁻¹)) ^ d = 1 := by
    rw [div_pow, hx _ hz hx₁ hx₂, div_self (pow_ne_zero _ hden)]
  obtain ⟨i, hi, he⟩ := hg.eq_pow_of_pow_eq_one hw
  have he' : (g : ZMod t) ^ i * (x - (z : ZMod t)⁻¹) = (z : ZMod t) ^ m * (x - z) := by
    rw [he, div_mul_cancel₀ _ hden]
  refine ruled_sound hr hz hx ?_ ?_ (hall i hi).2
  · simp only [cast_subm, Nat.cast_mul, hv, cast_pow]
    linear_combination he'
  · rw [cast_subm, cast_pow, cast_pow]
    apply sub_ne_zero.mpr
    intro hq
    rw [← hq] at he'
    have heq := mul_left_cancel₀ (pow_ne_zero m (hz.ne_zero hr.ne_zero)) he'
    have hinv := sub_right_injective heq
    have htwo := mul_inv_cancel₀ (hz.ne_zero hr.ne_zero)
    rw [hinv, ← sq] at htwo
    exact hz.pow_ne_one_of_pos_of_lt (by decide : 2 ≠ 0) (by omega) htwo

end MetaMathlibExt.NagellLjunggrenStructure.Internal.SmallSieve
