/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Economics.Preference.BehavioralWelfare

/-!
# Choice with a Boolean ancillary condition

* On every nonempty Boolean menu, choose the condition itself when present and the whole menu
  otherwise. Neither alternative unambiguously dominates the other on the two-element menu.
-/

namespace DomainsTest.Economics.Preference

open MathlibExt.Economics.Preference

open Classical in
private noncomputable def pick (A : Set Bool) (d : Bool) : Set Bool :=
  if d ∈ A then {d} else A

example :
    let P := fun x y : Bool => ∀ A : Set Bool, ∀ d : Bool, A.Nonempty → x ∈ A → y ∈ A → y ∉ pick A d
    ¬P true false ∧ ¬P false true := by
  let G : Set (Set Bool × Bool) := {q | q.1.Nonempty}
  have valid (A : Set Bool) (d : Bool) (h : (A, d) ∈ G) :
      (pick A d).Nonempty ∧ pick A d ⊆ A := by
    unfold pick
    split
    · exact ⟨Set.singleton_nonempty _, Set.singleton_subset_iff.mpr ‹d ∈ A›⟩
    · exact ⟨h, Set.Subset.rfl⟩
  have safe := (bernheimRangel G pick (fun _ _ h => h)
    (fun _ _ h => ⟨true, h⟩) valid).2.1
  exact ⟨safe Set.univ false Set.univ_nonempty false (by simp [pick]) true (Set.mem_univ _),
    safe Set.univ true Set.univ_nonempty true (by simp [pick]) false (Set.mem_univ _)⟩

end DomainsTest.Economics.Preference
