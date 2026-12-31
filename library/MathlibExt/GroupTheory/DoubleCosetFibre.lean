/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`Theorems/Thm_DoubleCoset_natCard_fibre_quotient_eq_natCard_quotient_inf_map_conj.lean`
and
`P2M/Sol/S_DoubleCoset_natCard_fibre_quotient_eq_natCard_quotient_inf_map_conj.lean`
(https://github.com/anthropics/fermats-last-theorem):
Compared with the source files at commit
`6e837e75355538c7f80bab5b956861e86c4eacc2`.
Copyright 2026 Anthropic, PBC
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
The upstream NOTICE also credits:
Mathlib — https://github.com/leanprover-community/mathlib4
Copyright (c) the respective Mathlib authors, as recorded in the headers of the
Mathlib source files.
Released under the Apache License, Version 2.0.
The source is machine-generated proof code built around a proof-extraction
framework; the statements and proofs are reused here with that machinery
removed and the names restated in Mathlib style.
-/

module

public import Mathlib.GroupTheory.DoubleCoset
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.Group

@[expose] public section

open scoped Pointwise

namespace DoubleCoset

/-- For subgroups `Γ ≤ U` and `V` of a group `G`, an element `β` of `G` and elements `ν`, `ν'` of
`U`, the double cosets `Γ ν β V` and `Γ ν' β V` agree if and only if `ν` and `ν'` have the same
double coset in `U` by `Γ` and `U ∩ β V β⁻¹`. -/
private theorem mk_mul_eq_iff {G : Type*} [Group G] {Γ U V : Subgroup G} (hΓU : Γ ≤ U) (β : G)
    (ν ν' : U) :
    DoubleCoset.mk Γ V ((ν : G) * β) = DoubleCoset.mk Γ V ((ν' : G) * β) ↔
      DoubleCoset.mk (Γ.subgroupOf U) ((U ⊓ V.map (MulAut.conj β).toMonoidHom).subgroupOf U) ν =
        DoubleCoset.mk _ _ ν' := by
  rw [DoubleCoset.eq, DoubleCoset.eq]
  constructor
  · rintro ⟨γ, hγ, μ, hμ, h⟩
    have hν : (ν' : G) = γ * ν * (β * μ * β⁻¹) := (eq_mul_inv_of_mul_eq h).trans (by group)
    have hU : β * μ * β⁻¹ ∈ U := by
      rw [eq_inv_mul_of_mul_eq hν.symm]
      exact U.mul_mem (U.inv_mem (U.mul_mem (hΓU hγ) ν.2)) ν'.2
    exact ⟨⟨γ, hΓU hγ⟩, hγ, ⟨_, hU⟩, ⟨hU, μ, hμ, rfl⟩, Subtype.ext hν⟩
  · rintro ⟨a, ha, b, ⟨_, μ, hμ, hb⟩, rfl⟩
    refine ⟨a, ha, μ, hμ, ?_⟩
    rw [U.coe_mul, U.coe_mul, ← show β * μ * β⁻¹ = b from hb]
    group

/-- The fibre of the natural map `Γ \ G / V → U \ G / V` over the double coset
of `β` has the cardinality of the double-coset quotient of `U` by
`Γ` (viewed in `U`) and by `U ∩ β V β⁻¹` (viewed in `U`). -/
public theorem natCard_fibre_quotient_eq_natCard_quotient_inf_map_conj
    {G : Type*} [Group G] {Γ U : Subgroup G} (V : Subgroup G) (hΓU : Γ ≤ U) (β : G) :
    Nat.card {q : DoubleCoset.Quotient (Γ : Set G) (V : Set G) //
        ∃ g : G, DoubleCoset.mk Γ V g = q ∧ DoubleCoset.mk U V g = DoubleCoset.mk U V β}
      = Nat.card (DoubleCoset.Quotient ((Γ.subgroupOf U : Subgroup U) : Set U)
          (((U ⊓ V.map (MulAut.conj β).toMonoidHom).subgroupOf U : Subgroup U) : Set U)) := by
  symm
  have hmem (ν : U) : DoubleCoset.mk U V ((ν : G) * β) = DoubleCoset.mk U V β :=
    DoubleCoset.eq.mpr ⟨(ν : G)⁻¹, U.inv_mem ν.2, 1, V.one_mem, by group⟩
  refine Nat.card_eq_of_bijective
    (Quotient.lift (fun ν : U => ⟨DoubleCoset.mk Γ V ((ν : G) * β), _, rfl, hmem ν⟩)
      fun ν ν' h => Subtype.ext ((mk_mul_eq_iff hΓU β ν ν').mpr (Quotient.sound h))) ⟨?_, ?_⟩
  · rintro ⟨ν⟩ ⟨ν'⟩ h
    exact (mk_mul_eq_iff hΓU β ν ν').mp (congrArg Subtype.val h)
  · rintro ⟨_, g, rfl, hg⟩
    obtain ⟨u, hu, v, hv, rfl⟩ := DoubleCoset.eq.mp hg
    exact ⟨DoubleCoset.mk _ _ ⟨u⁻¹, U.inv_mem hu⟩, Subtype.ext (DoubleCoset.eq.mpr
      ⟨1, Γ.one_mem, v⁻¹, V.inv_mem hv, by group⟩)⟩

end DoubleCoset
