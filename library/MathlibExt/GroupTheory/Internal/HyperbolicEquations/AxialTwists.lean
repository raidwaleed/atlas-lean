/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.HyperbolicGroup.Conjugators
public import MathlibExt.GroupTheory.Internal.HyperbolicEquations.AxialDeformation
public import MathlibExt.GroupTheory.Internal.HyperbolicEquations.LineLimitAction

/-!
# Twists with small displacement on an invariant line
-/

@[expose] public section

open Group.Generators (commute_factorial)

open Filter Set Metric Topology
open scoped commutatorElement

namespace MathlibExt.GroupTheory.Shortening.Internal

open Metric.TreeAction.Internal

variable {G : Type*} [Group G] {L : Submodule ℤ ℝ}

namespace LineCoordinates

variable (D : LineCoordinates G L)

-- The subgroup preserving orientation in the given line action.
def positive : Subgroup G where
  carrier := {g | D.flip g = false}
  one_mem' := D.one.2
  mul_mem' := by
    intro g h hg hh
    change D.flip g = false at hg
    change D.flip h = false at hh
    change D.flip (g * h) = false
    rw [D.flip_mul, hg, hh]; rfl
  inv_mem' := by
    intro g hg
    change D.flip g⁻¹ = false
    rw [D.flip_inv]; exact hg

-- Orientation-preserving elements have finite index.
theorem positive_index : D.positive.FiniteIndex := by
  let r : (G ⧸ D.positive) → G := Quotient.out
  have hi : Function.Injective (D.flip ∘ r) := by
    intro x y he
    have hh : D.flip (r x) = D.flip (r y) := he
    have hr : (r x)⁻¹ * r y ∈ D.positive := by
      change D.flip _ = false
      simp [D.flip_mul, D.flip_inv, hh]
    exact (Quotient.out_eq x).symm.trans ((QuotientGroup.eq.mpr hr).trans (Quotient.out_eq y))
  have : Finite (G ⧸ D.positive) := Finite.of_injective _ hi
  exact Subgroup.finiteIndex_of_finite_quotient

-- If an element `a` commutes with all orientation-preserving elements, conjugating it by any
-- two elements of the same orientation gives the same result.
private theorem conj_eq_of_flip_eq {a g h : G} (ha : ∀ x, D.flip x = false → Commute a x)
    (he : D.flip g = D.flip h) : g * a * g⁻¹ = h * a * h⁻¹ := by
  have h₁ := ha (h⁻¹ * g) (by simp [D.flip_mul, D.flip_inv, he])
  calc
    _ = h * (h⁻¹ * g * a) * g⁻¹ := by group
    _ = _ := by rw [← h₁.eq]; group

-- A central translation `a` of the orientation-preserving subgroup and a reversing element
-- `r` give a twist translating by twice the offset of `a`.
private theorem twist_of_reversing {a r : G} (ha : ∀ x, D.flip x = false → Commute a x)
    (h₀ : D.flip a = false) (hr : D.flip r = true) :
    D.Twist (a * (r * a * r⁻¹)⁻¹) ∧ D.offset (a * (r * a * r⁻¹)⁻¹) = D.offset a + D.offset a := by
  have h₁ : ∀ x, D.flip x = false → x * a * x⁻¹ = a := fun x hx => by
    rw [← (ha x hx).eq, mul_inv_cancel_right]
  refine ⟨⟨by simp [D.flip_mul, D.flip_inv, hr, h₀], fun g => ?_⟩, ?_⟩
  · have he : g * (a * (r * a * r⁻¹)⁻¹) * g⁻¹ =
        (g * a * g⁻¹) * (g * r * a * (g * r)⁻¹)⁻¹ := by group
    rw [he]
    cases hg : D.flip g with
    | false =>
      rw [h₁ _ hg, D.conj_eq_of_flip_eq (g := g * r) (h := r) ha (by simp [D.flip_mul, hg])]
      rfl
    | true =>
      rw [D.conj_eq_of_flip_eq (g := g) (h := r) ha (hg.trans hr.symm),
        h₁ (g * r) (by simp [D.flip_mul, hg, hr])]
      simp
  · simp [D.offset_mul, D.offset_inv, D.flip_inv, hr, h₀]

-- If the orientation-preserving subgroup has finitely many commutator values and there are
-- arbitrarily small positive translations, then there are twists with arbitrarily small positive
-- offset.
theorem exists_twist [Finite (commutatorSet D.positive)]
    (hd : ∀ ε : ℝ, 0 < ε → ∃ z : G, D.flip z = false ∧ 0 < (D.offset z : ℝ) ∧
      (D.offset z : ℝ) < ε) (ε : ℝ) (hε : 0 < ε) :
    ∃ z, D.Twist z ∧ 0 < (D.offset z : ℝ) ∧ (D.offset z : ℝ) < ε := by
  let N := (Nat.card (commutatorSet D.positive)).factorial
  have hN : (0 : ℝ) < N := by exact_mod_cast Nat.factorial_pos _
  obtain ⟨z, hz, hp, hzε⟩ := hd (ε / (2 * N)) (by positivity)
  let a := z ^ N
  have ha : ∀ x, D.flip x = false → Commute a x := by
    intro x hx
    exact congrArg Subtype.val (commute_factorial (⟨z, hz⟩ : D.positive) ⟨x, hx⟩).eq
  have hf : D.flip a = false := (D.offset_pow hz N).1
  have he : (D.offset a : ℝ) = N * (D.offset z : ℝ) := by
    unfold a
    rw [(D.offset_pow hz N).2, Submodule.coe_smul_of_tower, nsmul_eq_mul]
  have ha₀ : 0 < (D.offset a : ℝ) := by rw [he]; positivity
  have haε : 2 * (D.offset a : ℝ) < ε := by
    rw [he, ← mul_assoc, mul_comm]
    exact (lt_div_iff₀ (by positivity)).mp hzε
  by_cases hr : ∃ r : G, D.flip r = true
  · obtain ⟨r, hr⟩ := hr
    obtain ⟨ht, hδ⟩ := D.twist_of_reversing ha hf hr
    refine ⟨_, ht, ?_⟩
    rw [hδ, Submodule.coe_add]; constructor <;> linarith
  · have h : ∀ g, D.flip g = false := by
      intro g
      cases hg : D.flip g
      · rfl
      · exact (hr ⟨g, hg⟩).elim
    exact ⟨a, ⟨hf, fun g => by rw [h, ← (ha g (h g)).eq, mul_inv_cancel_right]; rfl⟩,
      ha₀, by linarith⟩

end LineCoordinates

end MathlibExt.GroupTheory.Shortening.Internal
