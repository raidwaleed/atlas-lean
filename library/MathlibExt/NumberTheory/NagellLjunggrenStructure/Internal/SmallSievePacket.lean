/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.NagellLjunggrenStructure.Internal.SmallSieve
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Tactic.LinearCombination

namespace MetaMathlibExt.NagellLjunggrenStructure.Internal.SmallSieve

-- A row contains the modulus and the two roots used to check it.
public abbrev Row := ℕ × ℕ × ℕ

@[expose] public def product (rows : List Row) := (rows.map Prod.fst).prod

@[expose] public def packetTwist (r l m : ℕ) (rows : List Row) : Bool :=
  decide ((rows.map Prod.fst).Pairwise (· < ·)) && rows.all fun q =>
    decide (2 ≤ q.1 ∧ q.1.minFac = q.1) && checkTwist r l q.1 q.2.1 q.2.2 m

@[expose] public def packet (r l : ℕ) (rows : List Row) : Bool := packetTwist r l 0 rows

@[expose] public def strong (r l : ℕ) (rows : List Row) : Bool :=
  rows.all fun q => power r ((q.1 - 1) / l) q.1 != 1

@[expose] public def phase (r : ℕ) (rows : List Row) : Bool :=
  rows.all fun q => ((q.1 - 1) / r) % r != 0

variable {r l t z g m X W c N : ℕ} {rows : List Row}

private lemma primes_product_dvd {ts : List ℕ} (hs : ts.Pairwise (· < ·))
    (ht : ∀ t ∈ ts, t.Prime ∧ t ∣ N) : ts.prod ∣ N := by
  induction ts with
  | nil => simp
  | cons p ts ih =>
    rw [List.pairwise_cons] at hs
    obtain ⟨hp, hd⟩ := ht p (by simp)
    have htail (q : ℕ) (hq : q ∈ ts) := ht q (List.mem_cons_of_mem _ hq)
    have hcop : p.Coprime ts.prod := Nat.coprime_list_prod_right_iff.mpr fun q hq =>
      (Nat.coprime_primes hp (htail q hq).1).mpr (hs.1 q hq).ne
    rw [List.prod_cons]
    exact hcop.mul_dvd_of_dvd_of_dvd hd (ih hs.2 htail)

private lemma packet_dvd (h : packetTwist r l m rows = true)
    (f : ∀ q ∈ rows, q.1.Prime → checkTwist r l q.1 q.2.1 q.2.2 m = true → q.1 ∣ N) :
    product rows ∣ N := by
  simp only [packetTwist, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  refine primes_product_dvd h.1 ?_
  intro t ht
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp ht
  obtain ⟨hmin, hc⟩ := h.2 q hq
  have hp := Nat.prime_def_minFac.mpr hmin
  exact ⟨hp, f q hq hp hc⟩

variable {L : Type*} [Field L] [NumberField L] [IsCyclotomicExtension {r} ℚ L] {ζ U : L}

public theorem packet_strong (hr : r.Prime) (hr3 : 3 ≤ r) (hl : 0 < l) (hx : 2 ≤ X)
    (h : packet r l rows = true) (hs : strong r l rows = true) (hc : c = 1 ∨ c = r)
    (he : (X ^ r - 1) / (X - 1) = c * W ^ l) (hζ : IsPrimitiveRoot ζ r)
    (hU : U ^ l = ((X : L) - ζ) / ((X : L) - ζ⁻¹)) :
    (c = 1 → product rows ∣ X * (X + 1)) ∧ (c = r → product rows ∣ X - 1) ∧
      product rows ≤ X ^ 2 + X := by
  simp only [strong, List.all_eq_true, bne_iff_ne] at hs
  have localize (q : Row) (hq : q ∈ rows) (ht : q.1.Prime)
      (hcheck : checkTwist r l q.1 q.2.1 q.2.2 0 = true) :=
    refine_residues hr hr3 hl ht hx hcheck (hs q hq) he
      (check_sound hr hr3 hl ht hcheck hζ hU)
  have h1 (hc1 : c = 1) : product rows ∣ X * (X + 1) := by
    refine packet_dvd (m := 0) h fun q hq ht hcheck => ?_
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    rcases (localize q hq ht hcheck).1 hc1 with h0 | hneg
    · rw [h0, zero_mul]
    · rw [hneg, neg_add_cancel, mul_zero]
  have h2 (hc2 : c = r) : product rows ∣ X - 1 := by
    refine packet_dvd (m := 0) h fun q hq ht hcheck => ?_
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub (by omega), Nat.cast_one,
      (localize q hq ht hcheck).2 hc2, sub_self]
  refine ⟨h1, h2, ?_⟩
  rcases hc with h0 | hr'
  · rw [sq, ← Nat.mul_succ]
    exact Nat.le_of_dvd (by positivity) (h1 h0)
  · exact (Nat.le_of_dvd (by omega) (h2 hr')).trans (by omega)

-- The untwisted ratio (x − y)/(x − y⁻¹) is y² at x = 0 and −x·y at x = ±1.
private lemma phase_cases [Fact t.Prime] {d : ℕ} {x y : ZMod t} (hr : r.Prime) (hr3 : 3 ≤ r)
    (hy : IsPrimitiveRoot y r) (hm : m < r) (hd : ¬r ∣ d)
    (hres : x = 0 ∨ x = 1 ∨ x = -1)
    (h : x ≠ y → x ≠ y⁻¹ → (y ^ m * (x - y)) ^ d = (x - y⁻¹) ^ d) :
    (m = r - 1 ∧ x ^ 2 = 1) ∨ (m = r - 2 ∧ x = 0) := by
  have hy0 := hy.ne_zero hr.ne_zero
  have hpow {w : ZMod t} (h₁ : x ≠ y) (h₂ : x ≠ y⁻¹)
      (hw : y ^ m * (x - y) = w * (x - y⁻¹)) : w ^ d = 1 := by
    have he := h h₁ h₂
    rw [hw, mul_pow] at he
    exact mul_right_cancel₀ (pow_ne_zero d (sub_ne_zero.mpr h₂)) (he.trans (one_mul _).symm)
  rcases hres with hx | hx
  · have he : (y ^ (m + 2)) ^ d = 1 := by
      apply hpow (by rw [hx]; exact hy0.symm) (by rw [hx]; exact (inv_ne_zero hy0).symm)
      rw [hx, zero_sub, zero_sub, mul_neg, mul_neg, pow_succ y (m + 1), mul_assoc,
        mul_inv_cancel₀ hy0, mul_one, pow_succ]
    rw [← pow_mul] at he
    have hdiv := (hr.dvd_mul.mp (hy.dvd_of_pow_eq_one _ he)).resolve_right hd
    have := Nat.eq_of_dvd_of_lt_two_mul (by omega) hdiv (by omega)
    exact .inr ⟨by omega, hx⟩
  · have hx2 : x ^ 2 = 1 := by rcases hx with h1 | h1 <;> simp [h1]
    have h₁ : x ≠ y := by
      intro he
      rw [he] at hx2
      exact hy.pow_ne_one_of_pos_of_lt (by decide : 2 ≠ 0) (by omega) hx2
    have h₂ : x ≠ y⁻¹ := by
      intro he
      rw [he] at hx2
      exact hy.inv.pow_ne_one_of_pos_of_lt (by decide : 2 ≠ 0) (by omega) hx2
    have he : (-x * y ^ (m + 1)) ^ d = 1 := by
      apply hpow h₁ h₂
      have heq : x - y = -x * y * (x - y⁻¹) := by
        rw [mul_sub, mul_assoc (-x) y y⁻¹, mul_inv_cancel₀ hy0]
        linear_combination y * hx2
      rw [heq, pow_succ]
      ring
    have hs := congrArg (fun a : ZMod t => a ^ 2) he
    rw [pow_right_comm, mul_pow, neg_sq, hx2, one_mul, one_pow, ← pow_mul, ← pow_mul] at hs
    have hrd : ¬r ∣ 2 * d := fun h =>
      Nat.not_dvd_of_pos_of_lt (by decide) hr3 ((hr.dvd_mul.mp h).resolve_right hd)
    have hdiv := (hr.dvd_mul.mp (hy.dvd_of_pow_eq_one _ hs)).resolve_right hrd
    have := Nat.eq_of_dvd_of_lt_two_mul (by omega) hdiv (by omega)
    exact .inl ⟨by omega, hx2⟩

private lemma diagonal_residues (hr : r.Prime) (hr3 : 3 ≤ r) (ht : t.Prime) (hm : m < r)
    (h : checkTwist r r t z g m = true) (hd : ¬r ∣ (t - 1) / r)
    (hζ : IsPrimitiveRoot ζ r) (hU : U ^ r = ζ ^ m * (((X : L) - ζ) / ((X : L) - ζ⁻¹))) :
    (m = r - 1 ∧ (X : ZMod t) ^ 2 = 1) ∨ (m = r - 2 ∧ (X : ZMod t) = 0) := by
  have : Fact t.Prime := ⟨ht⟩
  have hz := check_root hr h
  exact phase_cases hr hr3 hz hm hd (checkTwist_sound hr hr3 hr.pos ht h hζ hU)
    (local_twist hr.pos hr.pos (check_divides h) hζ hU hz)

public theorem packet_diagonal (hr : r.Prime) (hr3 : 3 ≤ r) (hx : 2 ≤ X)
    (h : packetTwist r r m rows = true) (hs : phase r rows = true)
    (hm : m = r - 1 ∨ m = r - 2) (hζ : IsPrimitiveRoot ζ r)
    (hU : U ^ r = ζ ^ m * (((X : L) - ζ) / ((X : L) - ζ⁻¹))) :
    (m = r - 1 → product rows ∣ X ^ 2 - 1) ∧ (m = r - 2 → product rows ∣ X) ∧
      product rows ≤ X ^ 2 := by
  simp only [phase, List.all_eq_true, bne_iff_ne] at hs
  have localize (q : Row) (hq : q ∈ rows) (ht : q.1.Prime)
      (hcheck : checkTwist r r q.1 q.2.1 q.2.2 m = true) :=
    diagonal_residues hr hr3 ht (by omega) hcheck (fun hd => hs q hq (Nat.mod_eq_zero_of_dvd hd))
      hζ hU
  have h1 (hm1 : m = r - 1) : product rows ∣ X ^ 2 - 1 := by
    refine packet_dvd h fun q hq ht hcheck => ?_
    have hres := (localize q hq ht hcheck).resolve_right (fun he => by have := he.1; omega)
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub (Nat.one_le_pow 2 X (by omega)), Nat.cast_pow,
      Nat.cast_one, hres.2, sub_self]
  have h2 (hm2 : m = r - 2) : product rows ∣ X := by
    refine packet_dvd h fun q hq ht hcheck => ?_
    have hres := (localize q hq ht hcheck).resolve_left (fun he => by have := he.1; omega)
    exact (ZMod.natCast_eq_zero_iff _ _).mp hres.2
  refine ⟨h1, h2, ?_⟩
  rcases hm with hm1 | hm2
  · have hpos := Nat.sub_pos_of_lt (Nat.one_lt_pow (by decide : 2 ≠ 0) hx)
    exact (Nat.le_of_dvd hpos (h1 hm1)).trans (Nat.sub_le _ _)
  · exact (Nat.le_of_dvd (by omega) (h2 hm2)).trans (Nat.le_self_pow (by decide) _)

private lemma phase_certificate (hcnd : r ∈ [7, 11, 13, 17, 19, 23]) :
    ∃ t z g : ℕ, r.Prime ∧ 3 ≤ r ∧ t.Prime ∧ ¬r ∣ (t - 1) / r ∧
      ((List.range r).all fun i => checkTwist r r t z g i) = true := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hcnd
  rcases hcnd with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨29, 16, 12, by decide +kernel⟩
  · exact ⟨23, 2, 22, by decide +kernel⟩
  · exact ⟨53, 16, 30, by decide +kernel⟩
  · exact ⟨103, 72, 57, by decide +kernel⟩
  · exact ⟨191, 52, 82, by decide +kernel⟩
  · exact ⟨47, 25, 46, by decide +kernel⟩

public theorem diagonal_phase (hcnd : r ∈ [7, 11, 13, 17, 19, 23]) (hm : m < r)
    (hζ : IsPrimitiveRoot ζ r) (hU : U ^ r = ζ ^ m * (((X : L) - ζ) / ((X : L) - ζ⁻¹))) :
    m = r - 1 ∨ m = r - 2 := by
  obtain ⟨t, z, g, hr, hr3, ht, hd, hchecks⟩ := phase_certificate hcnd
  have h := List.all_eq_true.mp hchecks m (List.mem_range.mpr hm)
  exact (diagonal_residues hr hr3 ht hm h hd hζ hU).imp And.left And.left

end MetaMathlibExt.NagellLjunggrenStructure.Internal.SmallSieve
