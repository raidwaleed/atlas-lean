/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.GroupTheory.GroupAction.Quotient
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Data.Finsupp.Basic
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Tactic.FieldSimp

/-!
# Orbit sums weighted by the orders of the stabilizers
-/

@[expose] public section

namespace MathlibExt.GroupTheory.Kourovka13Problem12Wanted.Internal

open MulAction

variable (G : Type*) [Group G]

/- The sum over the orbits of the inverse orders of the stabilizers. Orbits with an infinite
stabilizer contribute zero. -/
noncomputable def weight (X : Type*) [MulAction G X] : ℝ :=
  ∑ᶠ ω : orbitRel.Quotient G X, (Nat.card (stabilizer G ω.out) : ℝ)⁻¹

variable {G} {X Y : Type*} [MulAction G X] [MulAction G Y]

/- Only finitely many group elements move a point with finite stabilizer into a finite set. -/
theorem finite_smul_mem [∀ x : X, Finite (stabilizer G x)] (x : X) {S : Set X} (hS : S.Finite) :
    {g : G | g • x ∈ S}.Finite := by
  refine Set.Finite.preimage' (f := fun g : G => g • x) hS fun b _ => ?_
  by_cases h : ∃ g : G, g • x = b
  · obtain ⟨g, rfl⟩ := h
    refine ((Set.toFinite (stabilizer G x : Set G)).image (g * ·)).subset fun k hk => ?_
    refine ⟨g⁻¹ * k, ?_, mul_inv_cancel_left _ _⟩
    change (g⁻¹ * k) • x = x
    rw [mul_smul, show k • x = g • x from hk, inv_smul_smul]
  · convert Set.finite_empty
    exact Set.eq_empty_of_forall_notMem fun k hk => h ⟨k, hk⟩

/- The elements moving `x` to `g • x` are as many as the elements of the stabilizer of `x`. -/
theorem card_smul_eq (x : X) (g : G) :
    Nat.card {k : G | k • x = g • x} = Nat.card (stabilizer G x) := by
  refine Nat.card_congr ⟨fun k => ⟨g⁻¹ * k.val, ?_⟩, fun k => ⟨g * k.val, ?_⟩, ?_, ?_⟩
  · change (g⁻¹ * k.val) • x = x
    rw [mul_smul, show k.val • x = g • x from k.property, inv_smul_smul]
  · change (g * k.val) • x = g • x
    rw [mul_smul, show k.val • x = x from k.property]
  · exact fun k => Subtype.ext (mul_inv_cancel_left _ _)
  · exact fun k => Subtype.ext (inv_mul_cancel_left _ _)

/- For an action with finite stabilizers, a finitely supported sum over the points is the sum over
the orbits of the sums along the group, divided by the orders of the stabilizers. -/
theorem finsum_eq_orbits [∀ x : X, Finite (stabilizer G x)]
    (f : X → ℝ) (hf : f.support.Finite) :
    ∑ᶠ x, f x = ∑ᶠ ω : orbitRel.Quotient G X,
      (Nat.card (stabilizer G ω.out) : ℝ)⁻¹ * ∑ᶠ g : G, f (g • ω.out) := by
  classical
  have fin (h : X →₀ ℝ) (z : X) : (Function.support fun g : G => h (g • z)).Finite :=
    (finite_smul_mem z h.hasFiniteSupport).subset fun g hg => hg
  have finite_orbits (h : X →₀ ℝ) : (Function.support fun ω : orbitRel.Quotient G X =>
      (Nat.card (stabilizer G ω.out) : ℝ)⁻¹ * ∑ᶠ g : G, h (g • ω.out)).Finite := by
    refine (h.hasFiniteSupport.image (Quotient.mk (orbitRel G X))).subset ?_
    intro ω hω
    by_contra he
    apply hω
    dsimp only
    rw [finsum_eq_zero_of_forall_eq_zero, mul_zero]
    intro g
    by_contra hne
    exact he ⟨g • ω.out, hne, (Quotient.sound (show orbitRel G X (g • ω.out) ω.out from
      ⟨g, rfl⟩)).trans (Quotient.out_eq ω)⟩
  suffices H : ∀ h : X →₀ ℝ, ∑ᶠ x, h x = ∑ᶠ ω : orbitRel.Quotient G X,
      (Nat.card (stabilizer G ω.out) : ℝ)⁻¹ * ∑ᶠ g : G, h (g • ω.out) from
    H (Finsupp.ofSupportFinite f hf)
  intro h
  induction h using Finsupp.induction_linear with
  | zero => simp
  | add h k ih ik =>
    simp only [Finsupp.coe_add, Pi.add_apply]
    rw [finsum_add_distrib h.hasFiniteSupport k.hasFiniteSupport, ih, ik,
      ← finsum_add_distrib (finite_orbits h) (finite_orbits k)]
    refine finsum_congr fun ω => ?_
    rw [finsum_add_distrib (fin h _) (fin k _), mul_add]
  | single x r =>
    let ω₀ : orbitRel.Quotient G X := Quotient.mk'' x
    have hx : orbitRel G X ω₀.out x := Quotient.exact (Quotient.out_eq ω₀)
    obtain ⟨k, hk⟩ : ∃ k : G, k • ω₀.out = x := by
      obtain ⟨k, hk⟩ := hx
      exact ⟨k⁻¹, by rw [← hk]; exact inv_smul_smul _ _⟩
    rw [finsum_eq_single _ x (fun y hy => Finsupp.single_eq_of_ne hy),
      finsum_eq_single _ ω₀, Finsupp.single_eq_same]
    · have hf := finite_smul_mem (G := G) ω₀.out (Set.finite_singleton x)
      rw [finsum_eq_sum_of_support_subset (s := hf.toFinset)]
      · rw [Finset.sum_congr rfl (g := fun _ => r)]
        · rw [Finset.sum_const, nsmul_eq_mul]
          have hc := card_smul_eq ω₀.out k
          rw [hk] at hc
          have : hf.toFinset.card = Nat.card (stabilizer G ω₀.out) := by
            rw [← hc, ← Nat.card_eq_card_finite_toFinset hf]; rfl
          rw [this]
          have : (Nat.card (stabilizer G ω₀.out) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
          field_simp
        · intro g hg
          have : g • ω₀.out = x := by simpa using hg
          rw [this, Finsupp.single_eq_same]
      · intro g hg
        by_contra h
        refine hg (Finsupp.single_eq_of_ne fun h' => h ?_)
        simpa using h'
    · intro ω hω
      rw [finsum_eq_zero_of_forall_eq_zero, mul_zero]
      intro g
      refine Finsupp.single_eq_of_ne fun h' => hω ?_
      rw [← Quotient.out_eq ω]
      exact Quotient.sound ⟨g⁻¹, by change g⁻¹ • x = _; rw [← h', inv_smul_smul]⟩

/- The mass transport principle for invariant kernels with finite rows and columns, between sets
with finitely many orbits and finite stabilizers. -/
theorem transport [Finite (orbitRel.Quotient G X)] [∀ x : X, Finite (stabilizer G x)]
    [Finite (orbitRel.Quotient G Y)] [∀ y : Y, Finite (stabilizer G y)]
    (F : X → Y → ℝ) (hF : ∀ (g : G) x y, F (g • x) (g • y) = F x y)
    (h₁ : ∀ x, (F x).support.Finite) (h₂ : ∀ y, (fun x => F x y).support.Finite) :
    ∑ᶠ ω : orbitRel.Quotient G X, (Nat.card (stabilizer G ω.out) : ℝ)⁻¹ * ∑ᶠ y, F ω.out y =
      ∑ᶠ ω : orbitRel.Quotient G Y, (Nat.card (stabilizer G ω.out) : ℝ)⁻¹ *
        ∑ᶠ x, F x ω.out := by
  classical
  let _ := Fintype.ofFinite (orbitRel.Quotient G X)
  let _ := Fintype.ofFinite (orbitRel.Quotient G Y)
  have hs (x : X) (y : Y) : ∑ᶠ g : G, F (g • x) y = ∑ᶠ g : G, F x (g • y) := by
    rw [← finsum_comp_equiv (Equiv.inv G) (f := fun g : G => F x (g • y))]
    refine finsum_congr fun g => ?_
    rw [Equiv.inv_apply, ← hF g x, smul_inv_smul]
  simp_rw [fun x => finsum_eq_orbits (G := G) (F x) (h₁ x),
    fun y => finsum_eq_orbits (G := G) (fun x => F x y) (h₂ y), hs,
    finsum_eq_sum_of_fintype (α := orbitRel.Quotient G X),
    finsum_eq_sum_of_fintype (α := orbitRel.Quotient G Y), Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

end MathlibExt.GroupTheory.Kourovka13Problem12Wanted.Internal
