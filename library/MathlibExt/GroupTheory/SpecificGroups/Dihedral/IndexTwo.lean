/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/


module

public import Mathlib.GroupTheory.SpecificGroups.Dihedral

/-!
# Dihedral groups from an index-two cyclic subgroup

Let $H$ be a cyclic subgroup of index two in a finite group $G$. If every element outside
$H$ squares to $1$, we identify $G$ with $D_{|H|}$ by mapping rotations onto $H$ and
reflections onto the other coset.

The criterion was first proved as a private argument in
`MathlibExt/GroupTheory/DicksonPGL2Tame.lean`.
-/
set_option autoImplicit false

namespace MetaMathlibExt
@[expose] public section

/-- **Dihedral groups from a cyclic subgroup of index two.** Let $G$ be a finite group and let
$H$ be a cyclic subgroup of $G$ of index $2$. If $g^2 = 1$ for every element $g$ of $G$ that is
not in $H$, then $G$ is isomorphic to the dihedral group $D_n$ of order $2n$, where $n = |H|$. -/
theorem nonempty_mulEquiv_dihedralGroup_of_index_eq_two {G : Type*} [Group G] [Finite G]
    (H : Subgroup G) (hHcyc : IsCyclic H) (hindex : H.index = 2)
    (houtside : ∀ g : G, g ∉ H → g ^ 2 = 1) :
    Nonempty (G ≃* DihedralGroup (Nat.card H)) := by
  let n := Nat.card H
  have : NeZero n := ⟨Nat.card_pos.ne'⟩
  obtain ⟨t, ht, hmem⟩ := Subgroup.index_eq_two_iff_exists_notMem_and'.mp hindex
  have htt : t * t = 1 := by rw [← sq, houtside t ht]
  let eH : Multiplicative (ZMod n) ≃* H := zmodCyclicMulEquiv hHcyc
  let rot (i : ZMod n) : G := (eH (Multiplicative.ofAdd i) : H)
  have hrot_add (i j : ZMod n) : rot (i + j) = rot i * rot j :=
    congrArg Subtype.val (map_mul eH (Multiplicative.ofAdd i) (Multiplicative.ofAdd j))
  have hrot_neg (i : ZMod n) : rot (-i) = (rot i)⁻¹ :=
    congrArg Subtype.val (map_inv eH (Multiplicative.ofAdd i))
  have hcross (i j : ZMod n) : rot i * (t * rot j) = t * rot (j - i) := by
    have htrot : t * rot i ∉ H := (H.mul_mem_cancel_right (eH _).2).not.mpr ht
    have hswap : rot i * t = t * rot (-i) := by
      rw [hrot_neg, eq_mul_inv_iff_mul_eq, ← mul_right_inj t]
      simpa only [sq, mul_assoc, htt] using houtside _ htrot
    rw [← mul_assoc, hswap, mul_assoc, ← hrot_add, neg_add_eq_sub]
  let φ : DihedralGroup n →* G := MonoidHom.mk'
    (fun d => match d with
      | .r i => rot i
      | .sr i => t * rot i) <| by
    rintro (i | i) (j | j)
    · exact hrot_add i j
    · exact (hcross i j).symm
    · change t * rot (i + j) = (t * rot i) * rot j
      rw [hrot_add, mul_assoc]
    · change rot (j - i) = (t * rot i) * (t * rot j)
      rw [mul_assoc, hcross, ← mul_assoc, htt, one_mul]
  have hφsurj : Function.Surjective φ := fun g => by
    rcases hmem g with hg | hg
    · obtain ⟨z, hz⟩ := eH.surjective ⟨_, hg⟩
      refine ⟨.sr z.toAdd, ?_⟩
      change t * rot z.toAdd = g
      rw [show rot z.toAdd = t * g from congrArg Subtype.val hz, ← mul_assoc, htt, one_mul]
    · obtain ⟨z, hz⟩ := eH.surjective ⟨g, hg⟩
      exact ⟨.r z.toAdd, congrArg Subtype.val hz⟩
  refine ⟨(MulEquiv.ofBijective φ (hφsurj.bijective_of_nat_card_le ?_)).symm⟩
  rw [DihedralGroup.nat_card, ← H.card_mul_index, hindex, mul_comm]

end

end MetaMathlibExt
