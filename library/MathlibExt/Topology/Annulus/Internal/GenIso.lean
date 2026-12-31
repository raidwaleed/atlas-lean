/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Annulus.Internal.HIsoSum
import MathlibExt.Topology.Annulus.Internal.ReachPointMoves
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
/-!
# Products of generators

The isometries of hyperbolic modules that are products of elementary isometries, isometries of
isomorphisms and partial swaps. They preserve reachability, and they are closed under inverses and
sums.
-/

@[expose] public section

open Set Function Module

namespace MathlibExt.Topology.Annulus.Internal

variable {X : Type} [PseudoMetricSpace X] {M N M' N' L K : Type} [AddCommGroup M] [AddCommGroup N]
  [AddCommGroup M']
  [AddCommGroup N'] [AddCommGroup L] [AddCommGroup K] {A : Geo X M} {B : Geo X N} {A' : Geo X M'}
    {B' : Geo X N'}
  {C : Geo X L} {ε : ℤ}

-- The products of generators.
@[nolint docBlame]
inductive Gen (hε : ε * ε = 1) :
    ∀ {M N : Type} [AddCommGroup M] [AddCommGroup N] {A : Geo X M} {B : Geo X N},
    HIso (-ε) A B → Prop
  | elem {N : Type} [AddCommGroup N] {B : Geo X N} (μ : BHom B B) : Gen hε (HIso.elem μ)
  | hmap {M N : Type} [AddCommGroup M] [AddCommGroup N] {A : Geo X M} {B : Geo X N} (u : BHom A B)
    (u' : BHom B A)
      (h1 : ∀ x, u (u' x) = x) (h2 : ∀ x, u' (u x) = x) : Gen hε (HIso.hmap u u' h1 h2)
  | swap {N : Type} [AddCommGroup N] {B : Geo X N} (S : Set B.ι) : Gen hε (HIso.swap hε S)
  | comp {M N L : Type} [AddCommGroup M] [AddCommGroup N] [AddCommGroup L] {A : Geo X M}
    {B : Geo X N} {C : Geo X L}
      {V : HIso (-ε) A B} {W : HIso (-ε) B C} : Gen hε V → Gen hε W → Gen hε (W.comp V)

variable {hε : ε * ε = 1}

-- Products of generators preserve reachability.
private theorem Gen.reach {G : HIso (-ε) B C} (h : Gen hε G) {U : HIso (-ε) A B} (hU : Reach U) :
    Reach (G.comp U) := by
  induction h generalizing M with
  | elem μ => exact hU.elem μ
  | hmap u u' h1 h2 => exact hU.hmap u u' h1 h2
  | swap S => exact hU.swap hε S
  | comp _ _ ih₁ ih₂ => exact ih₂ (ih₁ hU)

-- Products of generators are reachable.
theorem Gen.reach_self {G : HIso (-ε) A B} (h : Gen hε G) : Reach G := by
  have h1 := h.reach (U := HIso.id A) ⟨M, inferInstance, A, 0, BHom.id A, realises_id⟩
  rwa [HIso.comp_id] at h1

-- The projection to all basis elements is the identity.
theorem proj_univ (x : N) : HIso.proj B univ x = x := by
  have h1 := BHom.incl_add_incl (A := B) univ x
  have h2 : (BHom.incl B univᶜ).star x = 0 := Finsupp.ext fun i => absurd (mem_univ i.val) i.2
  rw [h2, BHom.map_zero, add_zero] at h1
  exact h1

-- The inverse of a product of generators is a product of generators.
theorem Gen.inv {G : HIso (-ε) A B} (h : Gen hε G) : Gen hε G.inv := by
  induction h with
  | @elem N _ B μ =>
    have h1 : (HIso.elem μ : HIso (-ε) B B).inv = HIso.elem (-μ) := HIso.ext_g fun x => by
      simp only [HIso.inv, HIso.elem, BHom.blocks_apply, BHom.id_apply, BHom.zero_apply, add_zero,
        lam_neg, BHom.neg_apply, neg_neg]
    exact h1 ▸ Gen.elem _
  | hmap u u' h1 h2 => exact Gen.hmap u' u h2 h1
  | @swap N _ B S =>
    have h1 : ((HIso.swap hε S).comp (HIso.swap hε S)).comp (HIso.swap hε S) =
        (HIso.swap hε S).inv := by
      refine HIso.ext_g fun x => ?_
      have h1 : ∀ y, (HIso.swap hε S).g
          ((HIso.swap hε S).g ((HIso.swap hε S).g ((HIso.swap hε S).g y))) = y := by
        intro y
        rw [HIso.swap_swap, HIso.swap_swap]
        have hp := HIso.proj_proj (B := B) S
        have hε' : ∀ z : N, ε • ε • z = z := fun z => by rw [smul_smul, hε, one_smul]
        refine Prod.ext ?_ ?_ <;>
          simp only [BHom.map_sub, BHom.map_zsmul, hp, smul_sub, hε'] <;> abel
      have h2 := h1 ((HIso.swap hε S).f x)
      rw [(HIso.swap hε S).g_f] at h2
      exact h2
    exact h1 ▸ ((Gen.swap S).comp (Gen.swap S)).comp (Gen.swap S)
  | comp _ _ ih₁ ih₂ => exact ih₂.comp ih₁

-- Isometries that fix the first lagrangian are products of generators.
theorem gen_of_fix (W : HIso (-ε) B B) (hW : ∀ b, W.f (b, 0) = (b, 0)) : Gen hε W := by
  have hε' : ∀ z : N, ε • ε • z = z := fun z => by rw [smul_smul, hε, one_smul]
  obtain ⟨χ, hχ⟩ := W.isom
  -- the second coordinate is kept
  have h2 : ∀ ξ, (W.f (0, ξ)).2 = ξ := fun ξ => B.ext_dot fun b => by
    have h3 := W.hb_f hε (b, 0) (0, ξ)
    rw [hW] at h3
    simp only [hb, map_zero, LinearMap.zero_apply, zero_sub, neg_inj] at h3
    have h4 := congrArg (ε * ·) h3
    simp only [← mul_assoc, hε, one_mul] at h4
    rw [B.dot_comm, h4, B.dot_comm]
  let y : BHom B B := (BHom.fst B B).comp (W.f.comp (BHom.inr B B))
  have hWf : ∀ x : N × N, W.f x = (x.1 + y x.2, x.2) := fun x => by
    have h3 : x = (x.1, 0) + (0, x.2) := by simp
    conv_lhs => rw [h3]
    rw [BHom.map_add, hW]
    refine Prod.ext rfl ?_
    simp [h2]
  -- the quadratic condition
  let c : BHom B B := (BHom.snd B B).comp (χ.comp (BHom.inr B B))
  have hyc : y.star = lam ε c := BHom.ext fun ξ => by
    have h3 := congrArg Prod.snd (hχ (0, ξ))
    rw [pull_apply, hWf, hyp_apply, hyp_apply] at h3
    have h4 : y.star ξ = (W.f.star (ξ, 0)).2 := rfl
    rw [h4]
    refine h3.trans ?_
    change 0 + c ξ - (-ε) • c.star ξ = c ξ + ε • c.star ξ
    module
  have hyc' : y = ε • lam ε c := by rw [← star_lam hε, ← hyc, BHom.star_star]
  have h5 : W = ((HIso.swap hε univ).comp (HIso.elem (-c))).comp (HIso.swap hε univ).inv :=
      HIso.ext_f fun x => by
    rw [hWf, hyc']
    change _ = (HIso.swap hε univ).f ((HIso.elem (-c)).f ((HIso.swap hε univ).g x))
    have h6 : (HIso.swap hε (B := B) univ).g x = (-(ε • x.2), x.1) := by
      simp [HIso.swap, proj_univ]
    have h7 : ∀ z, (HIso.swap hε (B := B) univ).f z = (z.2, -(ε • z.1)) := fun z => by
      simp [HIso.swap, proj_univ]
    rw [h6, h7]
    simp only [HIso.elem, BHom.blocks_apply, BHom.id_apply, BHom.zero_apply, add_zero, lam_neg,
      BHom.neg_apply, BHom.map_neg, BHom.map_zsmul, neg_neg, smul_neg, hε', BHom.zsmul_apply]
    rw [add_comm]
  rw [h5]
  exact (Gen.swap univ).inv.comp ((Gen.elem _).comp (Gen.swap univ))

private theorem proj_inl (Z : Geo X K) (S : Set B.ι) :
    HIso.proj (B.prod Z) (Sum.inl '' S) = BHom.blocks (HIso.proj B S) 0 0 0 := by
  classical
  refine BHom.ext fun x => (B.prod Z).basis.ext_elem fun i => ?_
  rw [repr_proj, BHom.blocks_apply]
  rcases i with i | i
  · change _ = B.basis.repr (HIso.proj B S x.1 + (0 : BHom Z B) x.2) i
    rw [BHom.zero_apply, add_zero, repr_proj]
    have h1 : (Sum.inl i : B.ι ⊕ Z.ι) ∈ (Sum.inl '' S : Set (B.ι ⊕ Z.ι)) ↔ i ∈ S := by simp
    simp only [h1]
    rfl
  · change _ = Z.basis.repr ((0 : BHom B Z) x.1 + (0 : BHom Z Z) x.2) i
    have h1 : ¬ (Sum.inr i : B.ι ⊕ Z.ι) ∈ (Sum.inl '' S : Set (B.ι ⊕ Z.ι)) := by simp
    simp [h1]

-- The sum with an identity.
theorem Gen.osum_id {G : HIso (-ε) A B} (h : Gen hε G) (Z : Geo X K) :
    Gen hε (G.osum (HIso.id Z)) := by
  induction h with
  | @elem N _ B μ =>
    have h1 : (HIso.elem μ : HIso (-ε) B B).osum (HIso.id Z) = HIso.elem (osum μ 0) :=
        HIso.ext_f fun x => by
      rw [HIso.osum_f]
      simp only [HIso.elem, HIso.id, BHom.blocks_apply, BHom.id_apply, BHom.zero_apply, add_zero,
        lam_osum, osum_apply, lam_zero]
      refine Prod.ext rfl (Prod.ext rfl ?_)
      simp
    exact h1 ▸ Gen.elem _
  | @hmap M N _ _ A B u u' h1 h2 =>
    have h3 : (HIso.hmap u u' h1 h2 : HIso (-ε) A B).osum (HIso.id Z) =
        HIso.hmap (BHom.blocks u 0 0 (BHom.id Z)) (BHom.blocks u' 0 0 (BHom.id Z))
          (fun x => by simp [h1])
          (fun x => by simp [h2]) := HIso.ext_f fun x => by
      rw [HIso.osum_f]
      simp [HIso.hmap, HIso.id]
    exact h3 ▸ Gen.hmap _ _ _ _
  | @swap N _ B S =>
    have h1 : (HIso.swap hε S).osum (HIso.id Z) = HIso.swap hε (B := B.prod Z) (Sum.inl '' S) :=
        HIso.ext_f fun x => by
      have hp : ∀ y, HIso.proj (B.prod Z) (Sum.inl '' S) y = (HIso.proj B S y.1, 0) := fun y => by
        rw [proj_inl]
        simp
      have hr : ∀ y, (HIso.swap hε (B := B.prod Z) (Sum.inl '' S)).f y =
          (y.1 - HIso.proj (B.prod Z) (Sum.inl '' S) y.1 + HIso.proj (B.prod Z) (Sum.inl '' S) y.2,
            -(ε • HIso.proj (B.prod Z) (Sum.inl '' S) y.1) +
              (y.2 - HIso.proj (B.prod Z) (Sum.inl '' S) y.2)) :=
        fun y => by
          simp only [HIso.swap, BHom.blocks_apply, BHom.sub_apply, BHom.id_apply, BHom.neg_apply,
          BHom.zsmul_apply]
      rw [HIso.osum_f, hr, hp, hp]
      refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_)
      · change _ = x.1.1 - HIso.proj B S x.1.1 + HIso.proj B S x.2.1
        simp [HIso.swap]
      · change _ = x.1.2 - 0 + 0
        simp [HIso.id]
      · change _ = -(ε • HIso.proj B S x.1.1) + (x.2.1 - HIso.proj B S x.2.1)
        simp [HIso.swap]
      · change _ = -(ε • (0 : K)) + (x.2.2 - 0)
        simp [HIso.id]
    exact h1 ▸ Gen.swap _
  | comp _ _ ih₁ ih₂ =>
    have h1 := ih₁.comp ih₂
    rwa [HIso.osum_comp, HIso.id_comp] at h1

end MathlibExt.Topology.Annulus.Internal
