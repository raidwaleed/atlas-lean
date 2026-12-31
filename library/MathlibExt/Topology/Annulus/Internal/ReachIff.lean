/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Annulus.Internal.ReachSwap
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
/-!
# Reachability and the generators

Composition with an elementary isometry, the isometry of an isomorphism or a partial swap does not
change whether an isometry is reachable.
-/

@[expose] public section

open Set Function Module

namespace MathlibExt.Topology.Annulus.Internal

variable {X : Type} [PseudoMetricSpace X] {M N L : Type} [AddCommGroup M] [AddCommGroup N]
  [AddCommGroup L]
  {A : Geo X M} {B : Geo X N} {C : Geo X L} {ε : ℤ} {U : HIso (-ε) A B}

private theorem Reach.congr {V : HIso (-ε) A B} (h : Reach U) (hUV : ∀ x, U.g x = V.g x) :
    Reach V := by
  obtain ⟨P, _, D, T, π, h⟩ := h
  exact ⟨P, _, D, T, π, h.congr hUV⟩

-- Reachability is preserved by elementary isometries.
theorem Reach.elem (h : Reach U) (μ : BHom B B) : Reach ((HIso.elem μ).comp U) := by
  obtain ⟨P, _, D, T, π, h⟩ := h
  exact ⟨P, _, D, _, π, h.elem μ⟩

-- Reachability is preserved by isometries that come from isomorphisms.
theorem Reach.hmap (h : Reach U) (u : BHom B C) (u' : BHom C B) (hu1 : ∀ x, u (u' x) = x)
    (hu2 : ∀ x, u' (u x) = x) : Reach ((HIso.hmap u u' hu1 hu2).comp U) := by
  obtain ⟨P, _, D, T, π, h⟩ := h
  exact ⟨P, _, D, T, _, h.hmap u u' hu1 hu2⟩

-- Reachability is preserved by partial exchanges.
theorem Reach.swap (hε : ε * ε = 1) (h : Reach U) (S : Set B.ι) :
    Reach ((HIso.swap hε S).comp U) := by
  obtain ⟨P, _, D, T, π, h⟩ := h
  exact ⟨_, _, _, _, _, h.swap hε S⟩

-- Reachability does not change under elementary isometries.
theorem reach_elem_iff (μ : BHom B B) : Reach ((HIso.elem μ).comp U) ↔ Reach U := by
  refine ⟨fun h => (h.elem (-μ)).congr fun x => ?_, fun h => h.elem μ⟩
  have h1 : lam ε (-μ) = -lam ε μ := lam_neg μ
  simp only [HIso.comp, HIso.elem, BHom.comp_apply, BHom.blocks_apply, BHom.id_apply,
    BHom.zero_apply, add_zero, h1, BHom.neg_apply, neg_neg]
  congr 1
  ext
  · rfl
  · simp only
    abel

-- Reachability does not change under isometries that come from isomorphisms.
theorem reach_hmap_iff (u : BHom B C) (u' : BHom C B) (hu1 : ∀ x, u (u' x) = x)
    (hu2 : ∀ x, u' (u x) = x) :
    Reach ((HIso.hmap u u' hu1 hu2).comp U) ↔ Reach U := by
  refine ⟨fun h => (h.hmap u' u hu2 hu1).congr fun x => ?_, fun h => h.hmap u u' hu1 hu2⟩
  simp only [HIso.comp, HIso.hmap, BHom.comp_apply, BHom.blocks_apply, BHom.zero_apply, add_zero,
    zero_add, hu2, BHom.star_inv hu2]

-- The value of the square of the inverse of a partial exchange.
theorem HIso.swap_swap (hε : ε * ε = 1) (S : Set B.ι) (x : N × N) :
    (HIso.swap hε S).g ((HIso.swap hε S).g x) =
      (x.1 - proj B S x.1 - ε • proj B S x.1, x.2 - proj B S x.2 - ε • proj B S x.2) := by
  have hp := proj_proj (B := B) S
  simp only [HIso.swap, BHom.blocks_apply, BHom.sub_apply, BHom.id_apply, BHom.neg_apply,
    BHom.zsmul_apply, BHom.map_add, BHom.map_sub, BHom.map_neg, BHom.map_zsmul, hp]
  refine Prod.ext ?_ ?_
  · simp only
    module
  · simp only
    module

-- Reachability does not change under partial exchanges.
theorem reach_swap_iff (hε : ε * ε = 1) (S : Set B.ι) : Reach ((HIso.swap hε S).comp U) ↔
    Reach U := by
  refine ⟨fun h => (((h.swap hε S).swap hε S).swap hε S).congr fun x => ?_, fun h => h.swap hε S⟩
  have hp := HIso.proj_proj (B := B) S
  have h1 : ∀ y : N, y - HIso.proj B S y - ε • HIso.proj B S y - HIso.proj B S
    (y - HIso.proj B S y - ε • HIso.proj B S y) -
      ε • HIso.proj B S (y - HIso.proj B S y - ε • HIso.proj B S y) = y := fun y => by
    simp only [BHom.map_sub, BHom.map_zsmul, hp, smul_sub, smul_smul, hε, one_smul]
    abel
  change U.g ((HIso.swap hε S).g ((HIso.swap hε S).g ((HIso.swap hε S).g ((HIso.swap hε S).g x)))) =
    U.g x
  rw [HIso.swap_swap, HIso.swap_swap]
  simp only [h1]

end MathlibExt.Topology.Annulus.Internal
