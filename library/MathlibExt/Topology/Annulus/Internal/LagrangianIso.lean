/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Annulus.Internal.ReachMoves
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
/-!
# Lagrangians with a basis

A lagrangian of a hyperbolic module that is the image of a bounded injection with a bounded left
inverse is the image of the first lagrangian under an isometry.
-/

@[expose] public section

open Set Function Module

namespace MathlibExt.Topology.Annulus.Internal

variable {X : Type} [PseudoMetricSpace X] {M N : Type} [AddCommGroup M] [AddCommGroup N]
  {A' : Geo X M} {B : Geo X N}
  {ε : ℤ}

-- A lagrangian with a basis is the image of the first lagrangian.
theorem exists_hiso_of_lagrangian (hε : ε * ε = 1) (ι : BHom A' (B.prod B))
    (ι' : BHom (B.prod B) A')
    (hι : ∀ a, ι' (ι a) = a) (hiso : QEq (-ε) 0 (pull ι (hyp B)))
    (hlag : ∀ x, ι.star (lam (-ε) (hyp B) x) = 0 → ι (ι' x) = x) :
    ∃ U : HIso (-ε) A' B, ∀ a, U.f (a, 0) = ι a := by
  have hδ : (-ε) * (-ε) = 1 := by rw [neg_mul_neg, hε]
  obtain ⟨ν, hν1, hν2⟩ := isNonsing_hyp hδ B
  obtain ⟨LH, hLH⟩ : ∃ LH : BHom (B.prod B) (B.prod B), LH = lam (-ε) (hyp B) := ⟨_, rfl⟩
  rw [← hLH] at hν1 hν2 hlag
  obtain ⟨χ₀, hχ₀⟩ := hiso
  -- the isotropy of the lagrangian
  have hP1 : ∀ a, ι.star (LH (ι a)) = 0 := fun a => by
    have h1 := QEq.lam_eq hδ ⟨χ₀, hχ₀⟩
    rw [lam_pull, ← hLH] at h1
    have h2 := congrArg (fun F : BHom A' A' => F a) h1
    simp only [lam_zero, BHom.zero_apply, pull_apply] at h2
    exact h2
  have hP2 : LH.star = (-ε) • LH := by rw [hLH]; exact star_lam hδ _
  obtain ⟨κ₀, hκ₀⟩ : ∃ κ₀ : BHom A' (B.prod B), κ₀ = ν.comp ι'.star := ⟨_, rfl⟩
  have hκ₀1 : ∀ a, ι.star (LH (κ₀ a)) = a := fun a => by
    rw [hκ₀, BHom.comp_apply, hν1, BHom.star_inv hι]
  obtain ⟨ψ, hψ⟩ : ∃ ψ : BHom A' A', ψ = pull κ₀ (hyp B) := ⟨_, rfl⟩
  obtain ⟨κ, hκ⟩ : ∃ κ : BHom A' (B.prod B), κ = κ₀ + ε • ι.comp ψ := ⟨_, rfl⟩
  have hκa : ∀ a, κ a = κ₀ a + ε • ι (ψ a) := fun a => by rw [hκ]; rfl
  have hκ1 : ∀ a, ι.star (LH (κ a)) = a := fun a => by
    rw [hκa, BHom.map_add, BHom.map_zsmul, BHom.map_add, BHom.map_zsmul, hκ₀1, hP1, smul_zero,
      add_zero]
  -- the pairing in the other order
  have hε' : ∀ {P : Type} [AddCommGroup P] (y : P), ε • ε • y = y :=
    fun y => by rw [smul_smul, hε, one_smul]
  have hQ1 : ∀ a, κ₀.star (LH (ι a)) = -ε • a := fun a => A'.ext_dot fun z => by
    calc
      A'.dot (κ₀.star (LH (ι a))) z = (B.prod B).dot (LH (ι a)) (κ₀ z) :=
          (BHom.dot_right κ₀ z _).symm
      _ = (B.prod B).dot (ι a) (LH.star (κ₀ z)) := BHom.dot_left LH (ι a) (κ₀ z)
      _ = (B.prod B).dot (ι a) ((-ε) • LH (κ₀ z)) := by rw [hP2]; rfl
      _ = -ε * (B.prod B).dot (ι a) (LH (κ₀ z)) := by rw [map_zsmul]; rfl
      _ = -ε * A'.dot a (ι.star (LH (κ₀ z))) := by rw [BHom.dot_left ι a]
      _ = A'.dot (-ε • a) z := by rw [hκ₀1, map_zsmul, LinearMap.smul_apply, smul_eq_mul]
  have hE1 : ∀ a, ι.star (hyp B (ι a)) = χ₀ a + ε • χ₀.star a := fun a => by
    have h1 := hχ₀ a
    simp only [pull_apply, BHom.zero_apply, zero_add, neg_smul, sub_neg_eq_add] at h1
    exact h1
  have hE2 : ∀ z, (hyp B).star z = ε • (hyp B z - LH z) := fun z => by
    rw [hLH, lam_apply]
    simp only [smul_sub, smul_add, neg_smul, smul_neg, hε']
    abel
  have hψa : ∀ α, ψ α = κ₀.star (hyp B (κ₀ α)) := fun α => by rw [hψ]; rfl
  -- the second lagrangian is isotropic
  obtain ⟨χκ, hχκ⟩ : ∃ χκ : BHom A' A',
      χκ = ψ.star.comp (χ₀.comp ψ) + ε • ψ.star.comp (ι.star.comp ((hyp B).comp κ₀)) := ⟨_, rfl⟩
  have hχκa : ∀ α, χκ α = ψ.star (χ₀ (ψ α)) + ε • ψ.star (ι.star (hyp B (κ₀ α))) :=
    fun α => by rw [hχκ]; rfl
  have hχκs : ∀ α, χκ.star α = ψ.star (χ₀.star (ψ α)) + ε • κ₀.star ((hyp B).star (ι (ψ α))) :=
      fun α => by
    rw [hχκ]; rfl
  have hks : ∀ z, κ.star z = κ₀.star z + ε • ψ.star (ι.star z) := fun z => by rw [hκ]; rfl
  have hE4 : ∀ α, κ.star (hyp B (κ α)) = χκ α + ε • χκ.star α := fun α => by
    have h1 : κ.star (hyp B (κ α)) = κ₀.star (hyp B (κ₀ α)) + ε • κ₀.star (hyp B (ι (ψ α))) +
        ε • ψ.star (ι.star (hyp B (κ₀ α))) + ψ.star (ι.star (hyp B (ι (ψ α)))) := by
      rw [hks, hκa]
      simp only [BHom.map_add, BHom.map_zsmul, smul_add, hε']
      abel
    have h2 : κ₀.star ((hyp B).star (ι (ψ α))) = ε • κ₀.star (hyp B (ι (ψ α))) + ψ α := by
      rw [hE2, BHom.map_zsmul, BHom.map_sub, hQ1, smul_sub, neg_smul, smul_neg, hε', sub_neg_eq_add]
    rw [h1, hχκa, hχκs, h2, ← hψa, hE1]
    simp only [BHom.map_add, BHom.map_zsmul, smul_add, hε']
    abel
  -- the isometry
  let f : BHom (A'.prod A') (B.prod B) := ι.comp (BHom.fst A' A') + κ.comp (BHom.snd A' A')
  have hf : ∀ y : M × M, f y = ι y.1 + κ y.2 := fun y => rfl
  have hfs : ∀ z, f.star z = (ι.star z, κ.star z) := fun z => by simp [f]
  let g : BHom (B.prod B) (A'.prod A') := (BHom.inl A' A').comp
    (ι'.comp (BHom.id _ - κ.comp (ι.star.comp LH))) +
    (BHom.inr A' A').comp (ι.star.comp LH)
  have hg : ∀ x, g x = (ι' (x - κ (ι.star (LH x))), ι.star (LH x)) :=
    fun x => by simp [g, BHom.sub_apply]
  have hfg : ∀ x, f (g x) = x := fun x => by
    rw [hg, hf]
    have h1 : ι.star (LH (x - κ (ι.star (LH x)))) =
      0 := by rw [BHom.map_sub, BHom.map_sub, hκ1, sub_self]
    rw [hlag _ h1, sub_add_cancel]
  have hgf : ∀ y, g (f y) = y := fun y => by
    have h1 : ι.star (LH (f y)) = y.2 := by rw [hf, BHom.map_add, BHom.map_add, hP1, hκ1, zero_add]
    rw [hg, h1, hf, add_sub_cancel_right, hι]
  have h2 : ∀ α, ι.star (hyp B (κ α)) = α + ε • ι.star ((hyp B).star (κ α)) := fun α => by
    rw [hE2 (κ α), BHom.map_zsmul, BHom.map_sub, hκ1]
    simp only [smul_sub, hε']
    abel
  refine ⟨⟨f, g, hfg, hgf, qeq_prod (χ := BHom.blocks χ₀ 0 (κ.star.comp ((hyp B).comp ι)) χκ)
    (fun y => ?_)
    fun y => ?_⟩, fun a => ?_⟩
  · simp only [pull_apply, hfs, hf, BHom.map_add]
    rw [hE1, h2]
    simp only [hyp_apply, BHom.blocks_apply, BHom.star_blocks, BHom.zero_apply, add_zero,
      BHom.comp_apply, BHom.star_comp, BHom.star_star, BHom.star_zero, neg_smul, smul_add]
    abel
  · simp only [pull_apply, hfs, hf, BHom.map_add]
    rw [hE4]
    simp only [hyp_apply, BHom.blocks_apply, BHom.star_blocks, BHom.zero_apply, zero_add,
      BHom.comp_apply, BHom.star_zero, neg_smul, sub_neg_eq_add]
    abel
  · change f (a, 0) = ι a
    rw [hf, BHom.map_zero, add_zero]

end MathlibExt.Topology.Annulus.Internal
