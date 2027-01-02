/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.QuadraticForms.Internal.MixedPlansA
public import MathlibExt.NumberTheory.QuadraticForms.Internal.MixedPlansB
public import MathlibExt.NumberTheory.QuadraticForms.Internal.MixedPlansC
public import MathlibExt.NumberTheory.QuadraticForms.Internal.MixedPlansD

/-!
# Transfer without a dyadic slot

For the four plans supported entirely on odd primes the usual signed square
conditions already give all the required incidences. In the one-vertex case,
classification itself returns the point, so no slot condition is needed.
-/

@[expose] public section

namespace NumberTheory.QuadraticForms.Internal.Neighbour

variable {S : Stage} {A : Extension} {m : ℕ}

def oddSlots (S : Stage) : Bool := S.rules.all fun r => r.all fun p => p.natAbs != 2

theorem odd_represents (h : (Plan.mk false S.rules).solves S) (ho : oddSlots S = true)
    (ha : A.T = S.T) (ht : A.T.PosDef) (he : ∀ i, 2 ∣ A.T i i) (hc : Extension.covered S A m) :
    A.represents m := by
  rcases hc with hc | ⟨w, hn, hp, hu, l, hl, hcop, hd, hh⟩
  · exact hc
  apply Plan.represents h ha ht he hn hp hu
  rcases hh with hh | ⟨_, r, hr, hs⟩
  · rw [ha] at hcop
    exact Or.inl ⟨l, hh, hl, hcop, hd⟩
  refine Or.inr (Or.inr ⟨r, hr, ?_⟩)
  intro p hmem
  have hne : p.natAbs ≠ 2 := by
    simpa using List.all_eq_true.mp (List.all_eq_true.mp ho r hr) p hmem
  rw [TestCase.accepts, ite_eq_right hne]
  exact hs p hmem

theorem singleton_represents {e : Receiver.Entry} (hc : e.check = true) (ho : e.others = [])
    (ha : A.T = e.stage.T) (ht : A.T.PosDef) (he : ∀ i, 2 ∣ A.T i i)
    (h : Extension.covered e.stage A m) : A.represents m := by
  rcases h with h | ⟨w, hn, hp, hu, l, hl, hcop, hd, _⟩
  · exact h
  obtain ⟨B, hB, hb⟩ := classified_point hc ha ht he hn hp hl hcop hd
  rw [Receiver.Entry.family, ho, List.mem_singleton] at hB
  rw [hB, ← ha] at hb
  obtain ⟨y, hy, hval, _⟩ := hb.2.2.2
  have hv := marked_of_point ht.det_pos.ne' hu (m := m) ⟨y, hy, hval⟩
  obtain ⟨x, hx⟩ := A.value_of_marked ht.isHermitian.isSymm ht.det_pos.ne' m w hv
  exact ⟨x, w, hx⟩

end NumberTheory.QuadraticForms.Internal.Neighbour
