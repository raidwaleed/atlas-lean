/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GroupTheory.ThompsonSpreadOne.TreePairs
public import MathlibExt.GroupTheory.ThompsonSpreadOne.LocalCommutators

/-!
# Prescribed generators on two cones

If a permutation acts as the root rotation on one cone and as the right rotation on another,
a second permutation identifying the two cones lets the generated subgroup realize every
ordered tree pair on the first cone. This is a statement about restrictions: the realizing
permutations need not be supported on that cone.
-/

@[expose] public section

namespace ThompsonSpreadOne

open ThompsonV ThompsonV.Cantor Equiv

/-- Tail actions realized by elements of `H` preserving the cone of `u`. -/
def coneRestrictions (H : Subgroup (Perm Cantor)) (u : List Bool) : Subgroup (Perm Cantor) where
  carrier := {f | ∃ h ∈ H, ∀ q, h (pre u q) = pre u (f q)}
  one_mem' := ⟨1, H.one_mem, fun _ => rfl⟩
  mul_mem' := by
    rintro f g ⟨a, ha, ea⟩ ⟨b, hb, eb⟩
    exact ⟨a*b, H.mul_mem ha hb, fun q => by simp only [Perm.mul_apply, eb, ea]⟩
  inv_mem' := by
    rintro f ⟨a, ha, ea⟩
    refine ⟨a⁻¹, H.inv_mem ha, fun q => Perm.inv_eq_iff_eq.mpr ?_⟩
    rw [ea]; simp

/-- Transporting the second prescribed action onto the first cone provides both generators there. -/
theorem treeGroup_le_restrictions {H : Subgroup (Perm Cantor)} {u v : List Bool}
    {y z : Perm Cantor} (hy : y ∈ H) (hz : z ∈ H) (hbranch : Rule z u v)
    (hu : ∀ q, y (pre u q) = pre u (x0 q))
    (hv : ∀ q, y (pre v q) = pre v (iota [true] x0 q)) : treeGroup ≤ coneRestrictions H u := by
  rw [treeGroup_eq_closure, Subgroup.closure_le]
  refine Set.insert_subset ⟨y, hy, hu⟩ (Set.singleton_subset_iff.mpr ?_)
  refine ⟨z⁻¹ * y * z, H.mul_mem (H.mul_mem (H.inv_mem hz) hy) hz, ?_⟩
  intro q
  simp only [Perm.mul_apply, hbranch q, hv, hbranch.inv _]

/-- Once a displacer supported inside the cone is available, the restriction statement suffices
for the commutators of any subgroup supported in the displaced region and realized on the cone. -/
theorem local_derived_le {H K : Subgroup (Perm Cantor)} {v : List Bool} {I : Set Cantor}
    (hI : I ⊆ Set.range (pre v)) (hK : ∀ g ∈ K, ∀ p ∉ I, g p = p)
    (hrep : ∀ g ∈ K, ∃ k ∈ coneRestrictions H v, ∀ q, g (pre v q) = pre v (k q))
    {c : Perm Cantor} (hc : c ∈ H) (hs : ∀ p ∉ Set.range (pre v), c p = p)
    (hd : ∀ p ∈ I, c p ∉ I) : ⁅K, K⁆ ≤ H := by
  apply commutators_of_displaced_support H K hI hK _ hc hs hd
  intro g hg
  obtain ⟨k, ⟨a, ha, hak⟩, hkg⟩ := hrep g hg
  refine ⟨a, ha, ?_⟩
  rintro _ ⟨q, rfl⟩
  rw [hak, hkg]

end ThompsonSpreadOne
