/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Ring.Equiv
public import Mathlib.RingTheory.NonUnitalSubring.Defs
public import Mathlib.RingTheory.TwoSidedIdeal.Operations

/-!
# The second isomorphism theorem without identities

Pull back the congruence of a two-sided ideal along the two subring inclusions. On representatives
from the smaller subring the relations agree, and each class in the larger ring has such a
representative.
-/

namespace NonUnitalSubring

/-- **Second isomorphism theorem for rings.** Let $I$ be a subring of an associative ring $R$
and $J$ a two-sided ideal of $R$. Neither ring needs an identity or commutative multiplication.
The sums $a+b$ with $a \in I$ and $b \in J$ form a subring $K$. The ideal of $I$ obtained by
pulling back $J$ is $I \cap J$, and its analogue in $K$ is $J$ viewed inside $K$. The resulting
quotients $I/(I \cap J)$ and $(I+J)/J$ are isomorphic as rings.

The page *Second isomorphism theorem for rings* credits T. W. Judson, *Abstract Algebra: Theory
and Applications*, revision `a2ee960cb1dd024b791bb745289beab69316e22f`, §16.3, Second Isomorphism
Theorem and Chapter 16, Exercise 20 (not read; unverified). -/
public theorem quotient_inter_equiv_sum_quotient {R : Type*} [NonUnitalRing R]
    (I : NonUnitalSubring R) (J : TwoSidedIdeal R) :
    ∃ K : NonUnitalSubring R, (∀ x : R, x ∈ K ↔ ∃ a ∈ I, ∃ b ∈ J, a + b = x) ∧
      Nonempty ((J.comap (NonUnitalSubringClass.subtype I)).ringCon.Quotient ≃+*
        (J.comap (NonUnitalSubringClass.subtype K)).ringCon.Quotient) := by
  let K : NonUnitalSubring R :=
    { carrier := {x | ∃ a ∈ I, ∃ b ∈ J, a + b = x}
      zero_mem' := ⟨0, I.zero_mem, 0, J.zero_mem, add_zero _⟩
      add_mem' := by
        rintro _ _ ⟨a, ha, b, hb, rfl⟩ ⟨c, hc, d, hd, rfl⟩
        exact ⟨a + c, I.add_mem ha hc, b + d, J.add_mem hb hd, add_add_add_comm a c b d⟩
      neg_mem' := by
        rintro _ ⟨a, ha, b, hb, rfl⟩
        exact ⟨-a, I.neg_mem ha, -b, J.neg_mem hb, by rw [neg_add_rev, add_comm]⟩
      mul_mem' := by
        rintro _ _ ⟨a, ha, b, hb, rfl⟩ ⟨c, hc, d, hd, rfl⟩
        refine ⟨a * c, I.mul_mem ha hc, b * c + (a + b) * d,
          J.add_mem (J.mul_mem_right b c hb) (J.mul_mem_left _ d hd), ?_⟩
        rw [mul_add, add_mul a b c, add_assoc] }
  refine ⟨K, fun _ ↦ Iff.rfl, ?_⟩
  let s := (J.comap (NonUnitalSubringClass.subtype I)).ringCon
  let t := (J.comap (NonUnitalSubringClass.subtype K)).ringCon
  let ι : I → K := fun a ↦ ⟨a.val, a.val, a.property, 0, J.zero_mem, add_zero _⟩
  let f : s.Quotient → t.Quotient :=
    Quotient.lift (s := s.toSetoid) (fun a : I ↦ (ι a : t.Quotient))
      (fun a b h ↦ (t.eq (a := ι a) (b := ι b)).mpr h)
  have hinj : Function.Injective f := by
    intro x y
    refine Quotient.inductionOn₂ x y ?_
    intro a b h
    exact (s.eq (a := a) (b := b)).mpr ((t.eq (a := ι a) (b := ι b)).mp h)
  have hsurj : Function.Surjective f := by
    intro y
    refine Quotient.inductionOn y ?_
    intro x
    obtain ⟨a, ha, b, hb, hab⟩ := x.property
    refine ⟨(⟨a, ha⟩ : I), Eq.symm ?_⟩
    apply (t.eq (a := x) (b := ι ⟨a, ha⟩)).mpr
    change J.ringCon x.val a
    rw [J.rel_iff, ← hab, add_sub_cancel_left]
    exact hb
  let e : s.Quotient ≃+* t.Quotient :=
    { Equiv.ofBijective f ⟨hinj, hsurj⟩ with
      map_mul' := fun x y ↦ Quotient.inductionOn₂ x y fun _ _ ↦ rfl
      map_add' := fun x y ↦ Quotient.inductionOn₂ x y fun _ _ ↦ rfl }
  exact ⟨e⟩

end NonUnitalSubring
