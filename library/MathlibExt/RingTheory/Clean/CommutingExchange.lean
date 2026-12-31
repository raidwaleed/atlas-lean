/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.Jacobson.Radical
public import Mathlib.RingTheory.Nilpotent.Defs
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.Ring.Idempotent
import Mathlib.RingTheory.Jacobson.Ideal
import Mathlib.RingTheory.Nilpotent.Basic

/-! # Left exchange and unipotent units from commuting sums -/

namespace MathlibExt

/-- Let `R` be a ring with identity, not necessarily commutative. Suppose every element is the
sum of an idempotent and a commuting nilpotent. In **every** such decomposition `a = e + u`,
the idempotent `e` is a left multiple of `a` and `1 - e` is a left multiple of `1 - a`.
If `a` is a unit then `e = 1`. In particular, `a - 1` is nilpotent for every unit `a`. -/
public theorem commuting_nilpotent_exchange {R : Type*} [Ring R] :
    let D := fun a e u : R ↦ a = e + u ∧ e * e = e ∧ Commute e u ∧ IsNilpotent u
    (∀ a, ∃ e u, D a e u) →
      (∀ a e u, D a e u → (∃ b, e = b * a) ∧ (∃ c, 1 - e = c * (1 - a)) ∧
        (IsUnit a → e = 1)) ∧ (∀ a : R, IsUnit a → IsNilpotent (a - 1)) := by
  intro D h
  -- If p*x is nilpotent, the geometric sum factors p on the left of 1-x.
  have factor (p x : R) (hp : IsIdempotentElem p) (hc : Commute p x)
      (hn : IsNilpotent (p * x)) : ∃ b, p = b * (1 - x) := by
    obtain ⟨n, hn⟩ := hn
    have hz : (p * x) ^ (n + 1) = 0 := by rw [pow_succ, hn, zero_mul]
    rw [hc.mul_pow, hp.pow_succ_eq] at hz
    exact ⟨p * ∑ i ∈ Finset.range (n + 1), x ^ i, by
      rw [mul_assoc, geom_sum_mul_neg, mul_sub, mul_one, hz, sub_zero]⟩
  have exchange (a e u : R) (hD : D a e u) :
      (∃ b, e = b * a) ∧ (∃ c, 1 - e = c * (1 - a)) ∧ (IsUnit a → e = 1) := by
    obtain ⟨ha, he, heu, hu⟩ := hD
    have hi : IsIdempotentElem e := he
    have hea : Commute e a := ha.symm ▸ (Commute.refl e).add_right heu
    have hca := (Commute.one_left a).sub_left hea
    have hleft : IsNilpotent (e * (1 - a)) := by
      rw [ha, mul_sub, mul_one, mul_add, he, ← sub_sub, sub_self, zero_sub]
      exact (heu.isNilpotent_mul_left hu).neg
    have hright : IsNilpotent ((1 - e) * a) := by
      rw [ha, mul_add, hi.one_sub_mul_self, zero_add]
      exact ((Commute.one_left u).sub_left heu).isNilpotent_mul_left hu
    refine ⟨?_, factor (1 - e) a hi.one_sub hca hright, fun hunit ↦ ?_⟩
    · simpa only [sub_sub_cancel] using factor e (1 - a) hi ((Commute.one_right e).sub_right hea)
        hleft
    · have hn := (hunit.isNilpotent_mul_unit_of_commute_iff hca).mp hright
      exact (sub_eq_zero.mp (hi.one_sub.eq_zero_of_isNilpotent hn)).symm
  refine ⟨exchange, fun a ha ↦ ?_⟩
  obtain ⟨e, u, hD⟩ := h a
  have he := (exchange a e u hD).2.2 ha
  rw [hD.1, he, add_sub_cancel_left]
  exact hD.2.2.2

/-- Let `R` be a ring with identity in which every element is a sum of an idempotent and a
commuting nilpotent. Each element of the Jacobson radical `J` is nilpotent, and `R ⧸ J` has
zero Jacobson radical. For every `a` in this quotient there is an idempotent `e` such that
`e = b * a` and `1 - e = c * (1 - a)` for some `b, c` in the quotient. For every unit `a` in
the quotient, `a - 1` is nilpotent. The exponents may vary, and the zero ring is allowed. -/
public theorem jacobson_commuting_nilpotent_exchange {R : Type*} [Ring R]
    (h : ∀ a : R, ∃ e u : R, a = e + u ∧ e * e = e ∧ Commute e u ∧ IsNilpotent u) :
    (∀ x ∈ Ring.jacobson R, IsNilpotent x) ∧ Ring.jacobson (R ⧸ Ring.jacobson R) = ⊥ ∧
    (∀ a : R ⧸ Ring.jacobson R, ∃ e b c, e * e = e ∧ e = b * a ∧ 1 - e = c * (1 - a)) ∧
    (∀ a : R ⧸ Ring.jacobson R, IsUnit a → IsNilpotent (a - 1)) := by
  refine ⟨?_, Ring.jacobson_quotient_jacobson R, ?_⟩
  · intro x hx
    obtain ⟨e, u, hD⟩ := h x
    obtain ⟨b, hb⟩ := ((commuting_nilpotent_exchange h).1 x e u hD).1
    -- Left exchange puts e in the radical, so 1-e has a left inverse.
    have hj : -e ∈ (⊥ : Ideal R).jacobson := by
      rw [Ideal.jacobson_bot, hb]
      exact (Ring.jacobson R).neg_mem ((Ring.jacobson R).mul_mem_left b hx)
    obtain ⟨z, hz⟩ := Ideal.exists_mul_add_sub_mem_of_mem_jacobson (-e) hj
    rw [Ideal.mem_bot, sub_eq_zero, neg_add_eq_sub] at hz
    have he : e = 0 := by
      calc
        e = z * (1 - e) * e := by rw [hz, one_mul]
        _ = 0 := by rw [mul_assoc, sub_mul, one_mul, hD.2.1, sub_self, mul_zero]
    rw [hD.1, he, zero_add]
    exact hD.2.2.2
  · -- Map decompositions of arbitrary representatives, without lifting units to units.
    let q := Ideal.Quotient.mk (Ring.jacobson R)
    have hq : ∀ a : R ⧸ Ring.jacobson R,
        ∃ e u, a = e + u ∧ e * e = e ∧ Commute e u ∧ IsNilpotent u := by
      intro a
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective a
      obtain ⟨e, u, hx, he, hc, hu⟩ := h x
      exact ⟨q e, q u, by rw [hx, map_add], by rw [← map_mul, he], hc.map q, hu.map q⟩
    obtain ⟨hex, hunits⟩ := commuting_nilpotent_exchange hq
    refine ⟨fun a ↦ ?_, hunits⟩
    obtain ⟨e, u, hD⟩ := hq a
    obtain ⟨⟨b, hb⟩, ⟨c, hc⟩, _⟩ := hex a e u hD
    exact ⟨e, b, c, hD.2.1, hb, hc⟩

end MathlibExt
