/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.Internal.HyperbolicEquations.VirtualPresentation

/-!
# Virtually abelian subgroups of stable quotients
-/

@[expose] public section

open Group.Generators (commute_inv_mul_of_commutator_eq)
open Group.Generators (finite_centralizer_test)

open Metric Filter Set MulAction
open scoped commutatorElement IsMulCommutative

namespace MathlibExt.GroupTheory.Shortening.Internal

open StableKernel.Internal Metric.TreeAction.Internal

variable {G H F Γ ι : Type*} [Group G] [Group H] [Group F] [Group Γ]
  {P : Group.Generators Γ ι} {δ : ℝ} {K : Subgroup F} [K.Normal]

-- Having finitely many commutators implies virtual commutativity for every subgroup.
def SmallCommutators (G : Type*) [Group G] : Prop :=
  ∀ A : Subgroup G, Finite (commutatorSet A) → VirtAb A

private theorem finite_center_index [Finite (commutatorSet G)]
    (h : ∃ S : Finset G, ∀ g, (∀ s ∈ S, Commute s g) → ∀ s, Commute s g) :
    (Subgroup.center G).FiniteIndex := by
  obtain ⟨S, hs⟩ := h
  let r (x : G ⧸ Subgroup.center G) : G := Quotient.out x
  let f (x : G ⧸ Subgroup.center G) (s : S) : commutatorSet G :=
    ⟨⁅r x, s.val⁆, _, _, rfl⟩
  have hi : Function.Injective f := by
    intro x y he
    have hm : (r x)⁻¹ * r y ∈ Subgroup.center G := by
      rw [Subgroup.mem_center_iff]
      refine hs _ ?_
      intro s hmem
      apply Commute.symm
      apply commute_inv_mul_of_commutator_eq
      exact congrArg (fun z : commutatorSet G => z.val) (congrFun he ⟨s, hmem⟩)
    exact (Quotient.out_eq x).symm.trans ((QuotientGroup.eq.mpr hm).trans (Quotient.out_eq y))
  have : Finite (G ⧸ Subgroup.center G) := Finite.of_injective _ hi
  exact Subgroup.finiteIndex_of_finite_quotient

-- Stable quotients in a fixed hyperbolic target have virtually abelian subgroups whenever
-- the set of commutator values in that subgroup is finite.
theorem small_commutators_of_realized [Finite ι]
    (hP : @IsDeltaHyperbolic Γ P.normedGroup.toPseudoMetricSpace δ)
    (hr : Realized Γ K) : SmallCommutators (F ⧸ K) := by
  obtain ⟨ω, φ, rfl⟩ := hr
  have hi : Function.Injective (limitHom ω φ) := by
    intro x y he
    obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective x
    obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective y
    change germHom ω φ a = germHom ω φ b at he
    rw [QuotientGroup.eq, ← ker_germHom, MonoidHom.mem_ker, map_mul, map_inv, he, inv_mul_cancel]
  intro A hf
  let f := (limitHom ω φ).comp A.subtype
  have hinj : Function.Injective f := hi.comp A.subtype_injective
  obtain ⟨S, hS⟩ := finite_centralizer_test hP f
  refine ⟨Subgroup.center A, finite_center_index ⟨S, fun g hg a => ?_⟩, inferInstance⟩
  exact hinj (by rw [map_mul, map_mul]; exact hS _ (fun s hs => (hg s hs).map f) a)

-- Virtual commutativity passes from a subgroup of finite index to the ambient group.
theorem VirtAb.up {A : Subgroup G} [A.FiniteIndex] (h : VirtAb A) : VirtAb G := by
  obtain ⟨B, hf, hc⟩ := h
  refine ⟨B.map A.subtype, Subgroup.FiniteIndex.mk ?_, ?_⟩
  · rw [Subgroup.index_map_subtype]
    exact mul_ne_zero Subgroup.index_ne_zero Subgroup.index_ne_zero
  refine isMulCommutative_iff.mpr ?_
  rintro ⟨_, x, hx, rfl⟩ ⟨_, y, hy, rfl⟩
  have he : x * y = y * x := congrArg B.subtype (mul_comm (⟨x, hx⟩ : B) (⟨y, hy⟩ : B))
  exact Subtype.ext (congrArg A.subtype he)

-- A group with finitely many commutators which embeds in a group with small commutators is
-- virtually abelian.
private theorem SmallCommutators.embed (h : SmallCommutators G) (p : H →* G)
    (hi : Function.Injective p) [Finite (commutatorSet H)] : VirtAb H := by
  let e := MonoidHom.ofInjective hi
  have hf : Finite (commutatorSet p.range) := by
    have hs : commutatorSet p.range ⊆ e '' commutatorSet H := by
      rintro _ ⟨a, b, rfl⟩
      obtain ⟨x, rfl⟩ := e.surjective a
      obtain ⟨y, rfl⟩ := e.surjective b
      exact ⟨_, ⟨x, y, rfl⟩, map_commutatorElement e x y⟩
    exact (((Set.finite_coe_iff.mp inferInstance).image e).subset hs).to_subtype
  exact (h _ hf).pull e.toMonoidHom e.injective

variable {T : Type*} [MetricSpace T] [MulAction G T]

-- In a tame action of a group with small commutators, pointwise stabilizers of nondegenerate
-- segments are virtually abelian.
theorem Tame.virt_arc (ht : Tame G T) (hc : SmallCommutators G) {x y : T} (hne : x ≠ y) :
    VirtAb (arc G x y) := by
  obtain ⟨_, _, _, _, h⟩ := ht
  have hf := finite_of_encard_le_coe (h.commutators x y (dist_pos.mpr hne))
  let A := arc G x y
  apply hc
  refine (Set.Finite.of_finite_image ?_ A.subtype_injective.injOn).to_subtype
  refine hf.subset ?_
  rintro _ ⟨_, ⟨a, b, rfl⟩, rfl⟩
  exact ⟨a, a.2, b, b.2, rfl⟩

-- In a tame action of a group with small commutators, a subgroup satisfying `Axial` relative to
-- its elliptic subgroups is virtually abelian.
theorem Tame.virt_axial (ht : Tame G T) (hc : SmallCommutators G) {A : Subgroup G}
    (ha : Axial A T (Elliptic A T)) : VirtAb A := by
  obtain ⟨L, hL, D, l, hm, hl, -, -⟩ := ha
  obtain ⟨_, _, _, _, h⟩ := ht.subgroup A
  have := hm.finite_commutatorSet hl h
  have := D.positive_index
  exact VirtAb.up (A := D.positive) (hc.embed (A.subtype.comp D.positive.subtype)
    (A.subtype_injective.comp D.positive.subtype_injective))

end MathlibExt.GroupTheory.Shortening.Internal
