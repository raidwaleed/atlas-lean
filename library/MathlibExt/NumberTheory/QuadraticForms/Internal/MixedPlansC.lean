/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.QuadraticForms.Internal.PlanTransfer
public import MathlibExt.NumberTheory.QuadraticForms.Internal.ChannelsC

/-!
# Simultaneous tests and their elimination schedules

Each schedule lists the signed slots from last to first, with the number of
pruning steps at each addition. The last argument of the transfer lemma
checks the extra data at two precisely when the plan uses a dyadic move.
-/

@[expose] public section

namespace NumberTheory.QuadraticForms.Internal.Neighbour

def plan22 : Plan :=
  ⟨false, [
    [2, -17, 47],
    [2, -7, 17],
    [2, -5],
    [2, 3, 5],
    [2, 3, 7, 41],
    [2, 3, 11],
    [2, 3, 13, 41],
    [2, 3, 17],
    [2, 3, 23],
    [2, 5, 13, 43],
    [2, 5, 17],
    [2, 5, 19, 43],
    [2, 5, 31],
    [2, 5, 37, 43],
    [2, 13, 17],
    [2, 17, 23],
    [2, 17, 31],
    [2, 17, 37],
    [2, 23, 31],
    [2, 23, 43],
    [-2]]⟩

private theorem run22_0 : Schedule.verified ⟨diagram22, channels22⟩
    [[2, -17, 47],
     [2, -7, 17],
     [2, -5],
     [2, 3, 5],
     [2, 3, 7, 41],
     [2, 3, 11],
     [2, 3, 13, 41],
     [2, 3, 17],
     [2, 3, 23],
     [2, 5, 13, 43],
     [2, 5, 17],
     [2, 5, 19, 43],
     [2, 5, 31],
     [2, 5, 37, 43],
     [2, 13, 17],
     [2, 17, 23],
     [2, 17, 31],
     [2, 17, 37],
     [2, 23, 31]]
    [⟨16381, [(47,0), (-17,0), (2,0)]⟩,
     ⟨16381, [(17,0), (-7,0), (2,0)]⟩,
     ⟨16381, [(-5,0), (2,0)]⟩,
     ⟨16381, [(5,0), (3,0), (2,0)]⟩,
     ⟨16381, [(41,0), (7,0), (3,0), (2,0)]⟩,
     ⟨16381, [(11,0), (3,0), (2,0)]⟩,
     ⟨16381, [(41,0), (13,0), (3,0), (2,0)]⟩,
     ⟨16381, [(17,0), (3,0), (2,0)]⟩,
     ⟨16381, [(23,0), (3,0), (2,0)]⟩,
     ⟨16381, [(43,0), (13,0), (5,0), (2,0)]⟩,
     ⟨16381, [(17,0), (5,0), (2,0)]⟩,
     ⟨16381, [(43,0), (19,0), (5,0), (2,0)]⟩,
     ⟨16381, [(31,0), (5,0), (2,0)]⟩,
     ⟨16381, [(43,0), (37,0), (5,0), (2,0)]⟩,
     ⟨16381, [(17,0), (13,0), (2,0)]⟩,
     ⟨16381, [(23,0), (17,0), (2,0)]⟩,
     ⟨16381, [(31,0), (17,0), (2,0)]⟩,
     ⟨16381, [(37,0), (17,0), (2,0)]⟩,
     ⟨16381, [(31,0), (23,0), (2,0)]⟩] = true := by decide +kernel

private theorem run22_1 : Schedule.verified ⟨diagram22, channels22⟩
    [[2, 23, 43],
     [-2]]
    [⟨16381, [(43,0), (23,0), (2,0)]⟩,
     ⟨16381, [(-2,1)]⟩] = true := by decide +kernel

theorem solves22 : plan22.solves stage22 := by
  have h : plan22.verified ⟨diagram22, channels22⟩ := by
    refine ⟨checked22, aligned22, links22, by decide +kernel, ?_⟩
    exact (discharged.append (discharged_of_verified run22_0)
      (discharged_of_verified run22_1))
  apply Plan.solves_of_verified h
  · apply Receiver.entries_checked
    unfold Receiver.entries
    iterate 22 apply List.mem_cons_of_mem
    exact List.mem_cons_self
  · intro _
    refine ⟨two22, ?_, ⟨29, ?_, by decide +kernel⟩, ?_⟩
    · unfold Dyadic.stagesAtTwo
      iterate 5 apply List.mem_cons_of_mem
      exact List.mem_cons_self
    · rw [← Receiver.det_eq]; decide +kernel
    · intro h; contradiction

end NumberTheory.QuadraticForms.Internal.Neighbour
