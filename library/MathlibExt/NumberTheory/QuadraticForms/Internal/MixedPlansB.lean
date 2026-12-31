/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.QuadraticForms.Internal.PlanTransfer
public import MathlibExt.NumberTheory.QuadraticForms.Internal.ChannelsB

/-!
# Simultaneous tests and their elimination schedules

Each schedule lists the signed slots from last to first, with the number of
pruning steps at each addition. The last argument of the transfer lemma
checks the extra data at two precisely when the plan uses a dyadic move.
-/

@[expose] public section

namespace NumberTheory.QuadraticForms.Internal.Neighbour

def plan13 : Plan :=
  ⟨true, [
    [2, -19, 23, 43],
    [2, -13, 23],
    [2, -13, 43],
    [2, -11, 13],
    [2, -11, 19, 29],
    [2, -7, 11],
    [2, -7, 19],
    [2, -7, 29],
    [2, -5, 19],
    [2, -5, 43],
    [2, 3, -11],
    [2, 3, 7],
    [2, 3, 19, 43],
    [2, 3, 23],
    [2, 5, -19],
    [2, 5, 7],
    [2, 5, 11],
    [2, 5, 37, 47],
    [2, 5, 53, 59],
    [2, 7, 13],
    [2, 7, 17],
    [2, 11, -13],
    [2, 11, 17, 47],
    [-2, -7],
    [-2, 3],
    [-2, 5],
    [-2, 13],
    [-2, 17],
    [-2, 19],
    [-2, 59]]⟩

private theorem run13_0 : Schedule.verified ⟨diagram13, channels13⟩
    [[2, -19, 23, 43],
     [2, -13, 23],
     [2, -13, 43],
     [2, -11, 13],
     [2, -11, 19, 29],
     [2, -7, 11],
     [2, -7, 19],
     [2, -7, 29],
     [2, -5, 19],
     [2, -5, 43],
     [2, 3, -11],
     [2, 3, 7],
     [2, 3, 19, 43]]
    [⟨16381, [(43,0), (23,0), (-19,0), (2,0)]⟩,
     ⟨16381, [(23,0), (-13,0), (2,0)]⟩,
     ⟨16381, [(43,1), (-13,0), (2,0)]⟩,
     ⟨16381, [(13,0), (-11,0), (2,0)]⟩,
     ⟨16381, [(29,0), (19,0), (-11,0), (2,0)]⟩,
     ⟨16381, [(11,0), (-7,0), (2,0)]⟩,
     ⟨16381, [(19,0), (-7,0), (2,0)]⟩,
     ⟨16381, [(29,1), (-7,0), (2,0)]⟩,
     ⟨16381, [(19,0), (-5,0), (2,0)]⟩,
     ⟨16381, [(43,1), (-5,0), (2,0)]⟩,
     ⟨16381, [(-11,0), (3,0), (2,0)]⟩,
     ⟨16381, [(7,0), (3,0), (2,0)]⟩,
     ⟨16381, [(43,0), (19,0), (3,0), (2,0)]⟩] = true := by decide +kernel

private theorem run13_1 : Schedule.verified ⟨diagram13, channels13⟩
    [[2, 3, 23],
     [2, 5, -19],
     [2, 5, 7],
     [2, 5, 11],
     [2, 5, 37, 47],
     [2, 5, 53, 59],
     [2, 7, 13],
     [2, 7, 17],
     [2, 11, -13]]
    [⟨16381, [(23,0), (3,0), (2,0)]⟩,
     ⟨16381, [(-19,0), (5,0), (2,0)]⟩,
     ⟨16381, [(7,0), (5,0), (2,0)]⟩,
     ⟨16381, [(11,0), (5,0), (2,0)]⟩,
     ⟨16381, [(47,0), (37,0), (5,0), (2,0)]⟩,
     ⟨16381, [(59,0), (53,0), (5,0), (2,0)]⟩,
     ⟨16381, [(13,0), (7,0), (2,0)]⟩,
     ⟨16381, [(17,0), (7,0), (2,0)]⟩,
     ⟨16381, [(-13,0), (11,0), (2,0)]⟩] = true := by decide +kernel

private theorem run13_2 : Schedule.verified ⟨diagram13, channels13⟩
    [[2, 11, 17, 47],
     [-2, -7],
     [-2, 3],
     [-2, 5],
     [-2, 13],
     [-2, 17],
     [-2, 19],
     [-2, 59]]
    [⟨16381, [(47,0), (17,0), (11,0), (2,0)]⟩,
     ⟨16381, [(-7,0), (-2,0)]⟩,
     ⟨16381, [(3,0), (-2,0)]⟩,
     ⟨16381, [(5,1), (-2,0)]⟩,
     ⟨16381, [(13,0), (-2,0)]⟩,
     ⟨16381, [(17,1), (-2,0)]⟩,
     ⟨16381, [(19,1), (-2,0)]⟩,
     ⟨16381, [(59,1), (-2,0)]⟩] = true := by decide +kernel

theorem solves13 : plan13.solves stage13 := by
  have h : plan13.verified ⟨diagram13, channels13⟩ := by
    refine ⟨checked13, aligned13, links13, by decide +kernel, ?_⟩
    exact (discharged.append (discharged_of_verified run13_0)
      (discharged.append (discharged_of_verified run13_1)
      (discharged_of_verified run13_2)))
  apply Plan.solves_of_verified h
  · apply Receiver.entries_checked
    unfold Receiver.entries
    iterate 13 apply List.mem_cons_of_mem
    exact List.mem_cons_self
  · intro _
    refine ⟨two13, ?_, ⟨31, ?_, by decide +kernel⟩, ?_⟩
    · unfold Dyadic.stagesAtTwo
      iterate 2 apply List.mem_cons_of_mem
      exact List.mem_cons_self
    · rw [← Receiver.det_eq]; decide +kernel
    · intro _; decide +kernel

end NumberTheory.QuadraticForms.Internal.Neighbour
