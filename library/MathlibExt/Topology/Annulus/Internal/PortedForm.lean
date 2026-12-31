/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Annulus.Internal.StablyHyperbolic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
/-!
# Forms with a port

A form `T` on `D` with a bounded map `π` from `D` to `B`, its port, defines the isotropic subgroup
of all `(π v, ξ)` with `λ v = π* ξ` in the hyperbolic module of `B`. An isometry of hyperbolic
modules is reachable if the image of the first lagrangian is such a subgroup and the corresponding
inhomogeneous equations have a bounded solution (`Realises`).
-/

@[expose] public section

open Set Function Module

namespace MathlibExt.Topology.Annulus.Internal

variable {X : Type} [PseudoMetricSpace X] {M N P K : Type} [AddCommGroup M] [AddCommGroup N]
  [AddCommGroup P] [AddCommGroup K]
  {A : Geo X M} {B : Geo X N} {D : Geo X P} {k : Geo X K} {ε : ℤ}

-- A right inverse of the symmetrisation is enough.
private theorem IsNonsing.of_right_inverse (hε : ε * ε = 1) {θ : BHom A A} (ν : BHom A A)
    (h : ∀ x, lam ε θ (ν x) = x) :
    IsNonsing ε θ := by
  have h1 : ∀ x, ε • ν.star (lam ε θ x) = x := fun x => A.ext_dot fun z => by
    have h2 := congrArg (A.dot x) (h z)
    rw [_root_.map_zsmul, LinearMap.smul_apply, BHom.dot_left, BHom.star_star]
    rw [BHom.dot_right, star_lam hε, BHom.zsmul_apply, _root_.map_zsmul, LinearMap.smul_apply] at h2
    exact h2
  refine ⟨ν, h, fun x => ?_⟩
  have h3 := h1 (ν (lam ε θ x))
  rw [h, h1] at h3
  exact h3.symm

-- An isometry from the hyperbolic module of `A` to the one of `B`: a bounded map with its inverse.
@[nolint docBlame]
structure HIso (ε : ℤ) (A : Geo X M) (B : Geo X N) where
  /-- The isometry. -/
  f : BHom (A.prod A) (B.prod B)
  /-- The inverse. -/
  g : BHom (B.prod B) (A.prod A)
  f_g : ∀ x, f (g x) = x
  g_f : ∀ x, g (f x) = x
  isom : QEq ε (hyp A) (pull f (hyp B))

-- The form `T` with the port `π` realises the image of the first lagrangian under the isometry `U`:
-- the subgroup of all `(π v, ξ)` with `λ v = π* ξ` lies in this image, and a bounded map `Φ` solves
-- the inhomogeneous equations. For `w = 0` the solutions show that it is the whole image.
@[nolint docBlame]
def Realises (U : HIso (-ε) A B) (T : BHom D D) (π : BHom D B) : Prop :=
  (∀ v ξ, lam ε T v = π.star ξ → (U.g (π v, ξ)).2 = 0) ∧
    ∃ Φ : BHom (D.prod A) (D.prod B), ∀ w η, lam ε T (Φ (w, η)).1 - π.star (Φ (w, η)).2 = w ∧
      (U.g (π (Φ (w, η)).1, (Φ (w, η)).2)).1 = η

-- The isometry `U` is reachable.
@[nolint docBlame]
def Reach (U : HIso (-ε) A B) : Prop :=
  ∃ (P : Type) (_ : AddCommGroup P) (D : Geo X P) (T : BHom D D) (π : BHom D B), Realises U T π

-- The form that is obtained by gluing `T` to `α` along the port.
@[nolint docBlame]
noncomputable def glue (α : BHom A A) (j : BHom B A) (T : BHom D D) (π : BHom D B) : BHom (A.prod D)
    (A.prod D) :=
  BHom.blocks α (j.comp π) 0 T

-- The symmetrisation of a glued form.
theorem lam_glue (α : BHom A A) (j : BHom B A) (T : BHom D D) (π : BHom D B) (x : M × P) :
    lam ε (glue α j T π) x = (lam ε α x.1 + j (π x.2), lam ε T x.2 + ε • π.star (j.star x.1)) := by
  ext
  · simp only [glue, lam_apply, BHom.blocks_apply, BHom.star_blocks, BHom.comp_apply,
      BHom.star_zero, BHom.zero_apply, add_zero, Prod.fst_add, Prod.smul_fst]
    module
  · simp only [glue, lam_apply, BHom.blocks_apply, BHom.star_blocks, BHom.comp_apply,
      BHom.star_comp, BHom.zero_apply, zero_add, Prod.snd_add, Prod.smul_snd]
    module

-- Exchange of ported forms. If the subgroup defined by `T` lies in the image of the first
-- lagrangian under `U`, which `T'` realises, and if the glued form of `T` is nonsingular, then so
-- is the one of `T'`.
theorem IsNonsing.glue (hε : ε * ε = 1) {P' : Type} [AddCommGroup P'] {D' : Geo X P'} {L : Type}
    [AddCommGroup L]
    {C : Geo X L} {U : HIso (-ε) A B} {α : BHom C C} {j : BHom B C} {T : BHom D D} {π : BHom D B}
    {T' : BHom D' D'}
    {π' : BHom D' B} (h : IsNonsing ε (Internal.glue α j T π))
    (hT : ∀ v ξ, lam ε T v = π.star ξ → (U.g (π v, ξ)).2 = 0) (hT' : Realises U T' π') :
    IsNonsing ε (Internal.glue α j T' π') := by
  obtain ⟨N₁, h1, -⟩ := h
  obtain ⟨h2, Φ, h3⟩ := hT'
  let v₀ : BHom (C.prod D') D' :=
    (BHom.fst D' B).comp (Φ.comp ((BHom.inl D' A).comp (BHom.snd C D')))
  let ξ₀ : BHom (C.prod D') B :=
    (BHom.snd D' B).comp (Φ.comp ((BHom.inl D' A).comp (BHom.snd C D')))
  let y : BHom (C.prod D') (C.prod D) :=
    N₁.comp ((BHom.inl C D).comp (BHom.fst C D' - j.comp (π'.comp v₀)) +
    (BHom.inr C D).comp (-(π.star.comp ξ₀)))
  let ξ₁ : BHom (C.prod D') B := -(ε • j.star.comp ((BHom.fst C D).comp y)) - ξ₀
  let η : BHom (C.prod D') A :=
    (BHom.fst A A).comp (U.g.comp ((BHom.inl B B).comp (π.comp ((BHom.snd C D).comp y)) +
    (BHom.inr B B).comp ξ₁))
  let v : BHom (C.prod D') D' := v₀ + (BHom.fst D' B).comp (Φ.comp ((BHom.inr D' A).comp η))
  refine .of_right_inverse hε ((BHom.inl C D').comp ((BHom.fst C D).comp y) + (BHom.inr C D').comp
    v) fun z => ?_
  have hv₀ : v₀ z = (Φ (z.2, 0)).1 := rfl
  have hξ₀ : ξ₀ z = (Φ (z.2, 0)).2 := rfl
  have hy : lam ε (Internal.glue α j T π) (y z) = (z.1 - j (π' (v₀ z)), -π.star (ξ₀ z)) := by
    have h4 : y z = N₁ (z.1 - j (π' (v₀ z)), -π.star (ξ₀ z)) := by
      change N₁ (((BHom.fst C D' - j.comp (π'.comp v₀)) z, 0) + (0, (-(π.star.comp ξ₀)) z)) = _
      rw [BHom.sub_apply, BHom.neg_apply]
      simp
    rw [h4, h1]
  rw [lam_glue] at hy
  have hy1 := congrArg Prod.fst hy
  have hy2 := congrArg Prod.snd hy
  simp only at hy1 hy2
  have hξ₁ : ξ₁ z = -(ε • j.star (y z).1) - ξ₀ z := by
    change (-(ε • j.star.comp ((BHom.fst C D).comp y)) - ξ₀) z = _
    rw [BHom.sub_apply]
    rfl
  have hη : η z = (U.g (π (y z).2, ξ₁ z)).1 := by
    change (U.g ((π (y z).2, 0) + (0, ξ₁ z))).1 = _
    simp
  -- the solution of the port equation of `T`
  have h4 : lam ε T (y z).2 = π.star (ξ₁ z) := by
    rw [hξ₁, BHom.map_sub, BHom.map_neg, BHom.map_zsmul]
    linear_combination (norm := module) hy2
  have h5 : U.g (π (y z).2, ξ₁ z) = (η z, 0) := Prod.ext hη.symm (hT _ _ h4)
  have h6 : lam ε T' (Φ (0, η z)).1 - π'.star (Φ (0, η z)).2 = 0 := (h3 0 (η z)).1
  have h7 : U.g (π' (Φ (0, η z)).1, (Φ (0, η z)).2) = (η z, 0) := Prod.ext (h3 0 (η z)).2
    (h2 _ _ (sub_eq_zero.1 h6))
  have h8 : (π' (Φ (0, η z)).1, (Φ (0, η z)).2) = (π (y z).2, ξ₁ z) := by
    rw [← U.f_g (π' (Φ (0, η z)).1, (Φ (0, η z)).2), h7, ← h5, U.f_g]
  have h9 := congrArg Prod.fst h8
  have h10 := congrArg Prod.snd h8
  simp only at h9 h10
  have hv : v z = v₀ z + (Φ (0, η z)).1 := rfl
  have h11 : ((BHom.inl C D').comp ((BHom.fst C D).comp y) + (BHom.inr C D').comp v) z =
      ((y z).1, v z) := by
    change ((y z).1, 0) + (0, v z) = _
    simp
  rw [h11, lam_glue, hv, BHom.map_add, BHom.map_add, BHom.map_add, h9]
  have h12 := (h3 z.2 0).1
  rw [← hv₀, ← hξ₀] at h12
  refine Prod.ext ?_ ?_
  · simp only
    linear_combination (norm := module) hy1
  · simp only
    have h13 := congrArg π'.star hξ₁
    rw [BHom.map_sub, BHom.map_neg, BHom.map_zsmul] at h13
    rw [h10] at h6
    linear_combination (norm := module) h12 + h6 + h13

end MathlibExt.Topology.Annulus.Internal
