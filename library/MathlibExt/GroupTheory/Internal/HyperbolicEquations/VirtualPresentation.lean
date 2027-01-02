/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.FiniteAbelian.Basic
public import MathlibExt.GroupTheory.Internal.HyperbolicEquations.PresentedProfile

/-!
# Finite presentations in the virtually abelian case
-/

@[expose] public section

open MathlibExt.GroupTheory.TreeAction.Internal

open Set
open scoped commutatorElement IsMulCommutative

namespace MathlibExt.GroupTheory.Shortening.Internal

open StableKernel.Internal

variable {G F : Type*} [Group G] [Group F]

-- The group has an abelian subgroup of finite index.
def VirtAb (G : Type*) [Group G] : Prop := ∃ B : Subgroup G, B.FiniteIndex ∧ IsMulCommutative B

-- Virtual commutativity pulls back along an injective homomorphism.
theorem VirtAb.pull (h : VirtAb G) (f : F →* G) (hi : Function.Injective f) : VirtAb F := by
  obtain ⟨B, hB, hb⟩ := h
  refine ⟨B.comap f, inferInstance, isMulCommutative_iff.mpr fun x y => Subtype.ext (hi ?_)⟩
  rw [Subgroup.coe_mul, Subgroup.coe_mul, map_mul, map_mul]
  exact congrArg B.subtype (mul_comm (⟨_, x.2⟩ : B) (⟨_, y.2⟩ : B))

-- Subgroups of a finitely generated virtually abelian group are finitely generated.
theorem VirtAb.all_fg [Group.FG G] (h : VirtAb G) (B : Subgroup G) : B.FG := by
  obtain ⟨A, hA, ha⟩ := h
  exact all_fg_of_finiteIndex A fg_subgroup_of_comm B

private theorem finite_normal_kernel [Group.FG F] (p : F →* G)
    (ha : ∀ x y, Commute (p x) (p y)) : p.ker.IsFinitelyNormallyGenerated := by
  obtain ⟨S, hs, hf⟩ := Group.fg_iff.mp (inferInstance : Group.FG F)
  obtain ⟨D, hd, hfin, hle⟩ := exists_finite_subset_sup_commutator p.ker
  let R := D ∪ (fun z : F × F => ⁅z.1, z.2⁆) '' (S ×ˢ S)
  refine ⟨R, hfin.union ((hf.prod hf).image _), le_antisymm (Subgroup.normalClosure_le_normal ?_)
    (hle.trans (sup_le ?_ ?_))⟩
  · rintro x (hx | ⟨⟨a,b⟩, _, rfl⟩)
    · exact hd hx
    · exact MonoidHom.mem_ker.mpr (by rw [map_commutatorElement,
        commutatorElement_eq_one_iff_mul_comm]; exact ha _ _)
  · exact (Subgroup.closure_le _).mpr (subset_union_left.trans Subgroup.subset_normalClosure)
  · let q := QuotientGroup.mk' (Subgroup.normalClosure R)
    have hk : q.ker = Subgroup.normalClosure R := QuotientGroup.ker_mk' _
    apply le_trans _ hk.le
    refine commutator_le_ker_of_commuting hs q (fun x hx y hy => ?_)
    rw [← commutatorElement_eq_one_iff_mul_comm, ← map_commutatorElement, ← MonoidHom.mem_ker, hk]
    exact Subgroup.subset_normalClosure (Or.inr ⟨(x,y), ⟨hx,hy⟩, rfl⟩)

private theorem lift_normal_kernel {A : Subgroup F} (p : F →* G) (hle : p.ker ≤ A)
    (h : (p.comp A.subtype).ker.IsFinitelyNormallyGenerated) :
      p.ker.IsFinitelyNormallyGenerated := by
  obtain ⟨S, hf, hs⟩ := h
  let R := A.subtype '' S
  refine ⟨R, hf.image _, le_antisymm (Subgroup.normalClosure_le_normal ?_) ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact (show x ∈ (p.comp A.subtype).ker from hs.le (Subgroup.subset_normalClosure hx))
  · have hh : (p.comp A.subtype).ker ≤ (Subgroup.normalClosure R).comap A.subtype :=
      hs.ge.trans (Subgroup.normalClosure_le_normal fun x hx =>
        Subgroup.subset_normalClosure ⟨x, hx, rfl⟩)
    intro x hx
    exact hh (show (⟨x, hle hx⟩ : A) ∈ (p.comp A.subtype).ker from hx)

-- A finitely generated virtually abelian group admits a finite presentation.
theorem VirtAb.presented [Group.FG G] (h : VirtAb G) : Group.IsFinitelyPresented G := by
  obtain ⟨B, hB, hb⟩ := h
  obtain ⟨ι, hι, p, hp⟩ := Group.fg_iff_exists_freeGroup_hom_surjective_finite.mp
    (inferInstance : Group.FG G)
  let A := B.comap p
  have : A.FiniteIndex := inferInstanceAs (B.comap p).FiniteIndex
  have hk : p.ker ≤ A := by
    intro x hx
    change p x ∈ B
    rw [MonoidHom.mem_ker.mp hx]; exact B.one_mem
  refine Group.IsFinitelyPresented.of_surjective p hp (lift_normal_kernel p hk
    (finite_normal_kernel _ fun x y => ?_))
  exact congrArg B.subtype (mul_comm (⟨p x, x.2⟩ : B) (⟨p y, y.2⟩ : B))

-- Each subgroup of a finitely generated virtually abelian group admits a finite presentation.
theorem VirtAb.all_presented [Group.FG G] (h : VirtAb G) (E : Subgroup G) :
    Group.IsFinitelyPresented E := by
  have := (Group.fg_iff_subgroup_fg _).mpr (h.all_fg E)
  exact (h.pull E.subtype E.subtype_injective).presented

-- A finite-index subgroup and finitely many coset representatives generate the group.
private theorem finiteOver_index (A : Subgroup G) [A.FiniteIndex] : FiniteOver ⊤ A := by
  let r : (G ⧸ A) → G := Quotient.out
  refine ⟨range r, finite_range r, top_unique fun g _ => ?_⟩
  let x := r (QuotientGroup.mk (s := A) g)
  have hx : x⁻¹ * g ∈ A := QuotientGroup.eq.mp (Quotient.out_eq (QuotientGroup.mk (s := A) g))
  let B := Subgroup.closure (range r ∪ (A : Set G))
  have h₁ : x ∈ B := Subgroup.subset_closure (Or.inl (mem_range_self _))
  have h₂ : x⁻¹ * g ∈ B := Subgroup.subset_closure (Or.inr hx)
  simpa only [mul_inv_cancel_left] using B.mul_mem h₁ h₂

-- A virtually abelian subgroup is generated by finitely many elements and finitely many abelian
-- subgroups.
theorem VirtAb.relative {A : Subgroup G} (h : VirtAb A) : RelativeFG A := by
  obtain ⟨B, hB, hb⟩ := h
  have h₁ : Approx.IsAbelian B := fun x hx y hy => congrArg B.subtype
    (mul_comm (⟨x,hx⟩ : B) (⟨y,hy⟩ : B))
  have hm : Approx.IsAbelian (B.map A.subtype) := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    exact (h₁ _ hx _ hy).map A.subtype
  have h₂ := ((finiteOver_index B).images A.subtype).relative (RelativeFG.of_abelian hm)
  have he : (⊤ : Subgroup A).map A.subtype = A := by
    ext x
    exact ⟨fun ⟨y, _, h⟩ => h ▸ y.2, fun hx => ⟨⟨x, hx⟩, Subgroup.mem_top _, rfl⟩⟩
  rwa [he] at h₂

end MathlibExt.GroupTheory.Shortening.Internal
