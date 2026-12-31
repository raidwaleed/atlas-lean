/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.Internal.HyperbolicEquations.LimitVirtual

/-!
# The effective group of an action in line coordinates
-/

@[expose] public section

open Set

namespace MathlibExt.GroupTheory.Shortening.Internal.LineCoordinates

open StableKernel.Internal

variable {G : Type*} [Group G] {L : Submodule ℤ ℝ} (D : LineCoordinates G L)

-- The homomorphism recording the offsets of the translation subgroup.
def shifts : D.positive →* Multiplicative L :=
  MonoidHom.mk' (fun g => Multiplicative.ofAdd (D.offset g)) (by
    intro x y
    change Multiplicative.ofAdd (D.offset (x.val * y.val)) =
      Multiplicative.ofAdd (D.offset x.val + D.offset y.val)
    rw [D.offset_mul, show D.flip x.val = false from x.2]; rfl)

-- Translation offsets form a finitely generated group when the ambient lattice is finite rank.
theorem shifts_fg [Module.Finite ℤ L] : Group.FG D.shifts.range := by
  have : AddGroup.FG L := Module.Finite.iff_addGroup_fg.mp inferInstance
  have : Group.FG (Multiplicative L) := AddGroup.fg_iff_mul_fg.mp inferInstance
  exact (Group.fg_iff_subgroup_fg _).mpr (fg_subgroup_of_comm _)

-- The kernel of the line action consists of translations with zero offset.
def nullGroup : Subgroup G := D.shifts.ker.map D.positive.subtype

-- Membership in the kernel is equivalent to having trivial orientation and zero offset.
theorem mem_null (g : G) : g ∈ D.nullGroup ↔ D.flip g = false ∧ D.offset g = 0 := by
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x.2, congrArg Multiplicative.toAdd (MonoidHom.mem_ker.mp hx)⟩
  · rintro ⟨hf, ho⟩
    exact ⟨⟨g, hf⟩, MonoidHom.mem_ker.mpr (congrArg Multiplicative.ofAdd ho), rfl⟩

-- The kernel of the line action is normal.
instance null_normal : D.nullGroup.Normal where
  conj_mem x hx g := by
    obtain ⟨hf, ho⟩ := (D.mem_null x).mp hx
    rw [D.mem_null]
    simp [D.flip_mul, D.flip_inv, D.offset_mul, D.offset_inv, hf, ho]
    cases D.flip g <;> simp

-- The quotient by the kernel `D.nullGroup` of the line coordinates is virtually abelian.
theorem image_virtual : VirtAb (G ⧸ D.nullGroup) := by
  let q := QuotientGroup.mk' D.nullGroup
  have := D.positive_index
  refine ⟨D.positive.map q, Subgroup.FiniteIndex.map_of_surjective D.positive
    (QuotientGroup.mk'_surjective _), isMulCommutative_iff.mpr ?_⟩
  rintro ⟨_, x, hx, rfl⟩ ⟨_, y, hy, rfl⟩
  apply Subtype.ext
  change q x * q y = q y * q x
  rw [← map_mul, ← map_mul]
  refine QuotientGroup.eq.mpr ?_
  let a : D.positive := ⟨x,hx⟩
  let b : D.positive := ⟨y,hy⟩
  refine ⟨(a * b)⁻¹ * (b * a), MonoidHom.mem_ker.mpr ?_, rfl⟩
  rw [map_mul, map_inv, map_mul, map_mul, mul_comm (D.shifts b), inv_mul_cancel]

-- The effective image is finitely generated if the lattice of offsets is finitely generated.
theorem image_fg [Module.Finite ℤ L] : Group.FG (G ⧸ D.nullGroup) := by
  let q := QuotientGroup.mk' D.nullGroup
  have := D.positive_index
  have : (D.positive.map q).FiniteIndex :=
    Subgroup.FiniteIndex.map_of_surjective D.positive (QuotientGroup.mk'_surjective _)
  have hf := D.shifts_fg
  let f := q.comp D.positive.subtype
  have hk : D.shifts.rangeRestrict.ker ≤ f.ker := by
    rw [MonoidHom.ker_rangeRestrict]
    intro x hx
    exact (QuotientGroup.eq_one_iff _).mpr (Subgroup.mem_map_of_mem _ hx)
  let t := D.shifts.rangeRestrict.liftOfSurjective D.shifts.rangeRestrict_surjective ⟨f, hk⟩
  have ht (x : D.positive) : t (D.shifts.rangeRestrict x) = f x :=
    D.shifts.rangeRestrict.liftOfRightInverse_comp_apply _ _ _ _
  have he : t.range = D.positive.map q := by
    ext y
    constructor
    · rintro ⟨u, rfl⟩
      obtain ⟨x, rfl⟩ := D.shifts.rangeRestrict_surjective u
      exact ⟨x, x.2, (ht x).symm⟩
    · rintro ⟨x, hx, rfl⟩; exact ⟨_, ht ⟨x,hx⟩⟩
  have hfg : Group.FG t.range := Group.fg_of_surjective t.rangeRestrict_surjective
  rw [he] at hfg
  exact fg_of_finiteIndex (D.positive.map q)

end MathlibExt.GroupTheory.Shortening.Internal.LineCoordinates
