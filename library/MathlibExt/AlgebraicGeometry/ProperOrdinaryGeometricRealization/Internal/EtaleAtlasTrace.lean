/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.RingTheory.Invariant.Basic
public import Mathlib.RingTheory.Ideal.GoingUp
public import Mathlib.LinearAlgebra.LinearIndependent.Basic

/-!
# Weights for a finite group action on a clopen locus

Suppose an invariant idempotent cuts out a locus on which the action on field-valued points
is free. Then the idempotent is a sum of translates of one element supported on that locus.
Use lying over for the fixed subring and linear independence of distinct characters. No
assumption about invertibility of the order of the group is needed.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.OrdinaryRealization.Internal.EtaleAtlas

universe u v

variable (G : Type v) [Group G] [Fintype G] {R : Type u} [CommRing R] [MulSemiringAction G R]

/- The sum of the translates of `x`. -/
def orbitSum (x : R) : R := ∑ g : G, g • x

private theorem orbitSum_fixed (g : G) (x : R) : g • orbitSum G x = orbitSum G x := by
  rw [orbitSum, Finset.smul_sum]
  exact Fintype.sum_equiv (Equiv.mulLeft g) _ _ fun h => (mul_smul g h x).symm

private theorem orbitSum_mul {a : R} (h : ∀ g : G, g • a = a) (x : R) :
    orbitSum G (a * x) = a * orbitSum G x := by
  simp only [orbitSum, Finset.mul_sum, smul_mul', h]

variable (d : R)

/- At every field-valued point where `d` is nonzero, the group acts freely. -/
def FreeAt : Prop := ∀ (K : Type u) [Field K] (f : R →+* K), f d ≠ 0 →
  Function.Injective fun g : G => f.comp (MulSemiringAction.toRingHom G R g)

private theorem nonzero_orbit (h : FreeAt G d) {K : Type u} [Field K] (f : R →+* K) (hf : f d ≠ 0) :
    ∃ x : R, f (orbitSum G x) ≠ 0 := by
  by_contra! he
  let χ (g : G) : R →* K := (f.comp (MulSemiringAction.toRingHom G R g)).toMonoidHom
  have hχ : Function.Injective χ := by
    intro a b e
    apply h K f hf
    exact RingHom.ext fun x => congrArg (fun p : R →* K => p x) e
  have li := (linearIndependent_monoidHom R K).comp χ hχ
  have hz : ∑ g : G, (1 : K) • (χ g : R → K) = 0 := by
    funext x
    simpa only [orbitSum, map_sum, one_smul, Finset.sum_apply] using! he x
  exact one_ne_zero (Fintype.linearIndependent_iff.mp li (fun _ => 1) hz 1)

private abbrev invariants (G : Type v) [Group G] (R : Type u) [CommRing R]
    [MulSemiringAction G R] :=
  FixedPoints.subalgebra ℤ R G

private def traceIdeal : Ideal (invariants G R) where
  carrier := {a | ∃ x y : R, orbitSum G x + (1 - d) * y = a.val}
  zero_mem' := ⟨0, 0, by simp [orbitSum]⟩
  add_mem' := by
    rintro a b ⟨x, y, ha⟩ ⟨z, t, hb⟩
    refine ⟨x + z, y + t, ?_⟩
    change _ = a.val + b.val
    rw [← ha, ← hb, mul_add, orbitSum, orbitSum, orbitSum]
    simp only [smul_add, Finset.sum_add_distrib]
    abel
  smul_mem' := by
    rintro a b ⟨x, y, hb⟩
    refine ⟨a.val * x, a.val * y, ?_⟩
    change _ = a.val * b.val
    rw [orbitSum_mul G (a := a.val) a.property, ← hb, mul_add, mul_left_comm (1 - d)]

private theorem traceIdeal_top (h : FreeAt G d) (hd : ∀ g : G, g • d = d) : traceIdeal G d = ⊤ := by
  by_contra ht
  obtain ⟨P, hp, he⟩ := Ideal.exists_le_maximal (traceIdeal G d) ht
  have hi : Algebra.IsIntegral (invariants G R) R := Algebra.IsInvariant.isIntegral _ _ G
  obtain ⟨Q, hq, hqp⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := R) P
  let := Ideal.Quotient.field Q
  let f := Ideal.Quotient.mk Q
  have hz (a : invariants G R) (ha : a ∈ traceIdeal G d) : f a.val = 0 := by
    have h₁ := he ha
    rw [hqp.over] at h₁
    exact Ideal.Quotient.eq_zero_iff_mem.mpr ((Ideal.mem_under _ _).mp h₁)
  let t : invariants G R := ⟨d, hd⟩
  have h₀ : f (1 - d) = 0 := hz (1 - t) ⟨0, 1, by simp [orbitSum, t]⟩
  have hf : f d ≠ 0 := by rw [map_sub, map_one, sub_eq_zero] at h₀; rw [← h₀]; exact one_ne_zero
  obtain ⟨x, hx⟩ := nonzero_orbit G d h f hf
  exact hx (hz ⟨orbitSum G x, fun g => orbitSum_fixed G g x⟩ ⟨x, 0, by simp⟩)

/- If `G` acts freely where `d` is nonzero, `d` is the orbit sum of some `x` fixed by `d`. -/
theorem trace_weight (h : FreeAt G d) (hd : ∀ g : G, g • d = d) (he : IsIdempotentElem d) :
    ∃ x : R, d * x = x ∧ orbitSum G x = d := by
  obtain ⟨x, y, e⟩ := (Ideal.eq_top_iff_one _).mp (traceIdeal_top G d h hd)
  change orbitSum G x + (1 - d) * y = 1 at e
  refine ⟨d * x, by rw [← mul_assoc, he.eq], ?_⟩
  have hz := congrArg (fun r => d * r) e
  rw [mul_add, ← mul_assoc d (1 - d), mul_sub, mul_one, he.eq, sub_self, zero_mul,
    add_zero] at hz
  exact (orbitSum_mul G hd x).trans hz

end MathlibExt.AlgebraicGeometry.OrdinaryRealization.Internal.EtaleAtlas
