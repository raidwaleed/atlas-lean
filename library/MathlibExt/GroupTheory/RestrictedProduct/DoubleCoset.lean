/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.DoubleCoset
public import Mathlib.Topology.Algebra.RestrictedProduct.Basic

/-!
# Double coset equality in restricted products

`MathlibExt.restricted_doubleCoset_eq_iff` tests equality of two double cosets by comparing
the corresponding double cosets in each factor.
-/

open DoubleCoset Filter
open scoped RestrictedProduct

namespace MathlibExt

/-- **Coordinatewise equality of double cosets.** Let `H i` and `K i` be subgroups of groups
`G i` indexed by any type `ι`. The restricted product consists of tuples `x` for which `x i ∈ K i`
at all but finitely many indices. Let `U` consist of those tuples with `x i ∈ H i` for every `i`,
and let `V` be the full product of the `K i`. Two elements `g` and `h` of the restricted product
define the same `U`–`V` double coset exactly when `g i` and `h i` define the same `H i`–`K i`
double coset for every `i`. For an empty index type the condition is vacuous. -/
public theorem restricted_doubleCoset_eq_iff {ι : Type*} {G : ι → Type*} [∀ i, Group (G i)]
    (H K : ∀ i, Subgroup (G i)) (g h : Πʳ i, [G i, K i]) :
    let π : (Πʳ i, [G i, K i]) →* (∀ i, G i) := RestrictedProduct.coeMonoidHom
    let U := (Subgroup.pi Set.univ H).comap π
    let V := (Subgroup.pi Set.univ K).comap π
    doubleCoset g U V = doubleCoset h U V ↔
      ∀ i, doubleCoset (g i) (H i) (K i) = doubleCoset (h i) (H i) (K i) := by
  intro π U V
  change DoubleCoset.setoid U V g h ↔ ∀ i, DoubleCoset.setoid (H i) (K i) (g i) (h i)
  simp only [DoubleCoset.rel_iff]
  constructor
  · rintro ⟨a, ha, b, hb, rfl⟩ i
    exact ⟨a i, ha i (Set.mem_univ i), b i, hb i (Set.mem_univ i), rfl⟩
  · intro hloc
    choose a ha b hb heq using hloc
    -- Outside the union of the two exceptional sets, cancellation puts the left factor in K.
    have hres : ∀ᶠ i in cofinite, a i ∈ K i := by
      filter_upwards [g.eventually, h.eventually] with i hgi hhi
      change h i ∈ K i at hhi
      rwa [heq i, (K i).mul_mem_cancel_right (hb i), (K i).mul_mem_cancel_right hgi] at hhi
    refine ⟨⟨a, hres⟩, fun i _ ↦ ha i, ⟨b, .of_forall hb⟩, fun i _ ↦ hb i, ?_⟩
    exact RestrictedProduct.ext _ _ heq

end MathlibExt
