/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Annulus.Internal.IsometryForms
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
/-!
# The boundary lagrangian of the right part of a glued form

For a nonsingular glued form, the solutions of the port equation of the right part form a lagrangian
of the hyperbolic module of the port. It is the image of an explicit bounded idempotent.
-/

@[expose] public section

open Set Function Module

namespace MathlibExt.Topology.Annulus.Internal

variable {X : Type} [PseudoMetricSpace X] {L N P : Type} [AddCommGroup L] [AddCommGroup N]
  [AddCommGroup P]
  {C : Geo X L} {B : Geo X N} {E : Geo X P} {ε : ℤ} {α : BHom C C} {j : BHom B C} {T : BHom E E}
    {π : BHom E B}

-- The endomorphism that is the idempotent onto the boundary lagrangian if `ν` is an inverse of the
-- glued form.
@[nolint docBlame]
noncomputable def bdryIdem (ε : ℤ) (j : BHom B C) (π : BHom E B) (ν : BHom (C.prod E) (C.prod E)) :
    BHom (B.prod B) (B.prod B) :=
  (BHom.inl B B).comp (π.comp ((BHom.snd C E).comp (ν.comp (BHom.blocks j 0 0 π.star)))) +
    (BHom.inr B B).comp
      (BHom.snd B B - ε • j.star.comp ((BHom.fst C E).comp (ν.comp (BHom.blocks j 0 0 π.star))))

-- The value of the boundary map.
theorem bdryIdem_apply (ν : BHom (C.prod E) (C.prod E)) (z : N × N) :
    bdryIdem ε j π ν z =
    (π (ν (j z.1, π.star z.2)).2, z.2 - ε • j.star (ν (j z.1, π.star z.2)).1) := by
  simp [bdryIdem, BHom.sub_apply]

variable (hε : ε * ε = 1) {ν : BHom (C.prod E) (C.prod E)} (hν1 : ∀ x, lam ε (glue α j T π) (ν x) =
  x)
  (hν2 : ∀ x, ν (lam ε (glue α j T π) x) = x)
include hν1 hν2

omit hν1 in
-- The idempotent fixes the solutions of the port equation.
theorem bdryIdem_fix {v : P} {ξ : N} (h : lam ε T v = π.star ξ) : bdryIdem ε j π ν (π v, ξ) =
    (π v, ξ) := by
  have h1 : ν (j (π v), π.star ξ) = (0, v) := by
    rw [← hν2 (0, v), lam_glue]
    simp [h]
  rw [bdryIdem_apply, h1]
  simp

omit hν2 in
-- The image of the idempotent consists of solutions of the port equation.
theorem bdryIdem_mem (z : N × N) : ∃ v, lam ε T v = π.star (bdryIdem ε j π ν z).2 ∧
    (bdryIdem ε j π ν z).1 = π v := by
  set w := ν (j z.1, π.star z.2) with hw
  refine ⟨w.2, ?_, by rw [bdryIdem_apply]⟩
  have h1 := hν1 (j z.1, π.star z.2)
  rw [← hw, lam_glue] at h1
  have h2 : lam ε T w.2 + ε • π.star (j.star w.1) = π.star z.2 := congrArg Prod.snd h1
  rw [bdryIdem_apply, ← hw, BHom.map_sub, BHom.map_zsmul, ← h2]
  abel

omit hν2 in
-- The boundary lagrangian is its own orthogonal.
theorem bdryIdem_of_orth (hε : ε * ε = 1) {y : N × N}
    (h : ∀ v ξ, lam ε T v = π.star ξ → hb ε B y (π v, ξ) = 0) : bdryIdem ε j π ν y = y := by
  have hstar : (lam ε (glue α j T π)).star = ε • lam ε (glue α j T π) := star_lam hε _
  set w := ν (j y.1, π.star y.2) with hw
  have h1 : lam ε (glue α j T π) w = (j y.1, π.star y.2) := hν1 _
  have key : ∀ (p' : L) (ζ' : N), ε * C.dot w.1 p' + ε * B.dot (π w.2) ζ' = ε * B.dot y.1 ζ' :=
      fun p' ζ' => by
    set w' := ν (p', π.star ζ')
    have h2 : lam ε (glue α j T π) w' = (p', π.star ζ') := hν1 _
    have h2' := h2
    rw [lam_glue] at h2'
    have h3 : lam ε T w'.2 = π.star (ζ' - ε • j.star w'.1) := by
      have h4 : lam ε T w'.2 + ε • π.star (j.star w'.1) = π.star ζ' := congrArg Prod.snd h2'
      rw [BHom.map_sub, BHom.map_zsmul, ← h4]
      abel
    have h5 := h w'.2 _ h3
    simp only [hb, map_sub, map_zsmul, smul_eq_mul] at h5
    have hA : C.dot (j y.1) w'.1 + E.dot (π.star y.2) w'.2 = ε *
        (C.dot w.1 p' + B.dot (π w.2) ζ') := by
      have h6 : (C.prod E).dot (lam ε (glue α j T π) w) w' = ε * (C.prod E).dot w
          (lam ε (glue α j T π) w') := by
        rw [BHom.dot_left, hstar, BHom.zsmul_apply, map_zsmul, smul_eq_mul]
      rw [h1, h2, Geo.dot_prod, Geo.dot_prod] at h6
      rw [h6, ← BHom.dot_left π]
    have hB : E.dot (π.star y.2) w'.2 + C.dot (j y.1) w'.1 = ε * B.dot y.1 ζ' := by
      rw [← BHom.dot_right π, BHom.dot_left j]
      linear_combination h5 - (B.dot y.1 (j.star w'.1)) * hε
    linear_combination hB - hA
  have hw1 : w.1 = 0 := C.ext_dot fun p' => by
    have := key p' 0
    simp only [map_zero, mul_zero, add_zero] at this
    rw [map_zero, LinearMap.zero_apply]
    have h2 := congrArg (ε * ·) this
    simp only [← mul_assoc, hε, one_mul, mul_zero] at h2
    exact h2
  have hw2 : π w.2 = y.1 := B.ext_dot fun ζ' => by
    have := key 0 ζ'
    simp only [map_zero, mul_zero, zero_add] at this
    have h2 := congrArg (ε * ·) this
    simp only [← mul_assoc, hε, one_mul] at h2
    exact h2
  rw [bdryIdem_apply, ← hw, hw1, hw2, BHom.map_zero, smul_zero, sub_zero]

end MathlibExt.Topology.Annulus.Internal
