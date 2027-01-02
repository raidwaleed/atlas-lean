/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.Finiteness
public import Mathlib.GroupTheory.ResiduallyFinite

import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Group.TypeTags.Finite
import Mathlib.Data.ZMod.Basic
import MathlibExt.GroupTheory.ResiduallyFinite.Hopfian

/-!
# Automorphism groups of residually finite groups

The automorphism group of a finitely generated residually finite group is residually finite
(Baumslag). Finite generation cannot be dropped: there is an abelian residually finite group whose
automorphism group is not residually finite.
-/

/-- **Automorphism groups of finitely generated residually finite groups are residually finite.**
Let $G$ be a finitely generated residually finite group, that is, a finitely generated group in
which the normal subgroups of finite index have trivial intersection. Then the group of all
automorphisms of $G$ is residually finite.

Finite generation cannot be dropped: there is an abelian residually finite group whose automorphism
group is not residually finite.

See also G. Baumslag, Automorphism groups of residually finite groups,
J. London Math. Soc. 38 (1963) (not read; unverified).
This formalization makes no claim of independence or priority. -/
public theorem MulAut.residuallyFinite {G : Type*} [Group G] [Group.FG G]
    [Group.ResiduallyFinite G] : Group.ResiduallyFinite (MulAut G) := by
  refine Group.residuallyFinite_of_forall_exists_finite_monoidHom fun α hα => ?_
  obtain ⟨g, hg⟩ : ∃ g, α g ≠ g := by
    by_contra! h
    exact hα (MulEquiv.ext h)
  obtain ⟨N, hN⟩ := Group.exists_finiteIndexNormalSubgroup_of_residuallyFinite (α g) g hg
  have : Finite (G →* G ⧸ N.toSubgroup) := MonoidHom.finite_of_fg
  let ρ : MulAut G →* Equiv.Perm (G →* G ⧸ N.toSubgroup) :=
    { toFun := MulEquiv.monoidHomCongrLeftEquiv
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  refine ⟨_, inferInstance, inferInstance, ρ, fun h => hN ?_⟩
  have hq : (α.symm (α g) : G ⧸ N.toSubgroup) = α g :=
    DFunLike.congr_fun (DFunLike.congr_fun h (QuotientGroup.mk' N.toSubgroup)) (α g)
  rw [← hq, α.symm_apply_apply]

open Multiplicative (ofAdd)

/-- **A residually finite group whose automorphism group is not residually finite.**
There is an abelian residually finite group whose group of all automorphisms is not residually
finite. The proof takes the group of all functions from $\mathbb{Q}$ to $\mathbb{Z}/2\mathbb{Z}$, on
which the divisible group $\mathbb{Q}$ acts by translations.

This formalization makes no claim of independence or priority. -/
public theorem Group.exists_residuallyFinite_not_residuallyFinite_mulAut :
    ∃ (G : Type) (_ : CommGroup G),
      Group.ResiduallyFinite G ∧ ¬ Group.ResiduallyFinite (MulAut G) := by
  refine ⟨Multiplicative ℚ → Multiplicative (ZMod 2), inferInstance, ?_, fun _ => ?_⟩
  · refine Group.residuallyFinite_of_forall_exists_finite_monoidHom.{0} fun f hf => ?_
    obtain ⟨x, hx⟩ := Function.ne_iff.mp hf
    exact ⟨_, inferInstance, inferInstance, Pi.evalMonoidHom _ x, hx⟩
  let T : Multiplicative ℚ →* MulAut (Multiplicative ℚ → Multiplicative (ZMod 2)) := mulAutArrow
  have hT : T (ofAdd 1) ≠ 1 := fun h => by
    let f : Multiplicative ℚ → Multiplicative (ZMod 2) := Pi.mulSingle 1 (ofAdd 1)
    have hf : f ((ofAdd 1)⁻¹ * ofAdd 1) = f (ofAdd 1) :=
      congrFun (DFunLike.congr_fun h f) (ofAdd 1)
    simp [f] at hf
  obtain ⟨N, hN⟩ := Group.exists_finiteIndexNormalSubgroup_notMem _ hT
  have hm : (N.toSubgroup.index : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Subgroup.index_ne_zero
  have hp : ofAdd (1 : ℚ) = ofAdd (N.toSubgroup.index : ℚ)⁻¹ ^ N.toSubgroup.index := by
    rw [← ofAdd_nsmul, nsmul_eq_mul, mul_inv_cancel₀ hm]
  apply hN
  rw [hp, map_pow]
  exact N.toSubgroup.pow_index_mem _
