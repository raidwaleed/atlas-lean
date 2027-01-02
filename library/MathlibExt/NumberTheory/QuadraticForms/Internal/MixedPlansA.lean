/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.QuadraticForms.Internal.PlanTransfer
public import MathlibExt.NumberTheory.QuadraticForms.Internal.ChannelsA

/-!
# Simultaneous tests and their elimination schedules

Each schedule lists the signed slots from last to first, with the number of
pruning steps at each addition. The last argument of the transfer lemma
checks the extra data at two precisely when the plan uses a dyadic move.
-/

@[expose] public section

namespace NumberTheory.QuadraticForms.Internal.Neighbour

def plan5 : Plan :=
  ⟨true, [
    [2],
    [-2]]⟩

private theorem run5_0 : Schedule.verified ⟨diagram5, channels5⟩
    [[2],
     [-2]]
    [⟨16381, [(2,0)]⟩,
     ⟨16381, [(-2,0)]⟩] = true := by decide +kernel

theorem solves5 : plan5.solves stage5 := by
  have h : plan5.verified ⟨diagram5, channels5⟩ := by
    refine ⟨checked5, aligned5, links5, by decide +kernel, ?_⟩
    exact (discharged_of_verified run5_0)
  apply Plan.solves_of_verified h
  · apply Receiver.entries_checked
    unfold Receiver.entries
    iterate 5 apply List.mem_cons_of_mem
    exact List.mem_cons_self
  · intro _
    refine ⟨two5, ?_, ⟨11, ?_, by decide +kernel⟩, ?_⟩
    · unfold Dyadic.stagesAtTwo
      exact List.mem_cons_self
    · rw [← Receiver.det_eq]; decide +kernel
    · intro _; decide +kernel

def plan12 : Plan :=
  ⟨true, [
    [2, 3],
    [2, 5, 31],
    [2, 5, 47],
    [2, 7],
    [2, 11],
    [2, 17, 43],
    [2, 19],
    [-2]]⟩

private theorem run12_0 : Schedule.verified ⟨diagram12, channels12⟩
    [[2, 3],
     [2, 5, 31],
     [2, 5, 47],
     [2, 7],
     [2, 11],
     [2, 17, 43],
     [2, 19],
     [-2]]
    [⟨16381, [(3,0), (2,0)]⟩,
     ⟨16381, [(31,0), (5,0), (2,0)]⟩,
     ⟨16381, [(47,0), (5,0), (2,0)]⟩,
     ⟨16381, [(7,0), (2,0)]⟩,
     ⟨16381, [(11,0), (2,0)]⟩,
     ⟨16381, [(43,0), (17,0), (2,0)]⟩,
     ⟨16381, [(19,0), (2,0)]⟩,
     ⟨16381, [(-2,0)]⟩] = true := by decide +kernel

theorem solves12 : plan12.solves stage12 := by
  have h : plan12.verified ⟨diagram12, channels12⟩ := by
    refine ⟨checked12, aligned12, links12, by decide +kernel, ?_⟩
    exact (discharged_of_verified run12_0)
  apply Plan.solves_of_verified h
  · apply Receiver.entries_checked
    unfold Receiver.entries
    iterate 12 apply List.mem_cons_of_mem
    exact List.mem_cons_self
  · intro _
    refine ⟨two12, ?_, ⟨23, ?_, by decide +kernel⟩, ?_⟩
    · unfold Dyadic.stagesAtTwo
      iterate 1 apply List.mem_cons_of_mem
      exact List.mem_cons_self
    · rw [← Receiver.det_eq]; decide +kernel
    · intro _; decide +kernel

def plan14 : Plan :=
  ⟨true, [
    [2, -29, 47],
    [2, -23, 29],
    [2, -19, 37, 47],
    [2, -19, 37, 53],
    [2, -17, 29],
    [2, -11, 19, 47],
    [2, -11, 19, 53],
    [2, -7],
    [2, -5, 17, 53],
    [2, -5, 19, 53],
    [2, 5, 17, 43],
    [2, 5, 23, 43],
    [2, 5, 29, 43],
    [2, 5, 31, 43],
    [2, 7, 17, 47],
    [2, 7, 17, 53],
    [2, 7, 29],
    [2, 7, 31, 47],
    [2, 7, 43],
    [2, 11, 29, 41],
    [2, 19, 23, 43],
    [2, 19, 31, 43],
    [2, 19, 43, 47],
    [-2, -5],
    [-2, 7],
    [-2, 11],
    [-2, 29],
    [-2, 37],
    [-2, 41]]⟩

private theorem run14_0 : Schedule.verified ⟨diagram14, channels14⟩
    [[2, -29, 47],
     [2, -23, 29],
     [2, -19, 37, 47]]
    [⟨16381, [(47,0), (-29,0), (2,0)]⟩,
     ⟨16381, [(29,0), (-23,0), (2,0)]⟩,
     ⟨16381, [(47,0), (37,0), (-19,0), (2,0)]⟩] = true := by decide +kernel

private theorem run14_1 : Schedule.verified ⟨diagram14, channels14⟩
    [[2, -19, 37, 53],
     [2, -17, 29],
     [2, -11, 19, 47],
     [2, -11, 19, 53]]
    [⟨16381, [(53,0), (37,0), (-19,0), (2,0)]⟩,
     ⟨16381, [(29,1), (-17,0), (2,0)]⟩,
     ⟨16381, [(47,0), (19,1), (-11,0), (2,0)]⟩,
     ⟨16381, [(53,0), (19,1), (-11,0), (2,0)]⟩] = true := by decide +kernel

private theorem run14_2 : Schedule.verified ⟨diagram14, channels14⟩
    [[2, -7],
     [2, -5, 17, 53],
     [2, -5, 19, 53],
     [2, 5, 17, 43],
     [2, 5, 23, 43],
     [2, 5, 29, 43],
     [2, 5, 31, 43],
     [2, 7, 17, 47],
     [2, 7, 17, 53],
     [2, 7, 29],
     [2, 7, 31, 47],
     [2, 7, 43]]
    [⟨16381, [(-7,0), (2,0)]⟩,
     ⟨16381, [(53,0), (17,0), (-5,0), (2,0)]⟩,
     ⟨16381, [(53,0), (19,1), (-5,0), (2,0)]⟩,
     ⟨16381, [(43,0), (17,0), (5,0), (2,0)]⟩,
     ⟨16381, [(43,0), (23,0), (5,0), (2,0)]⟩,
     ⟨16381, [(43,0), (29,0), (5,0), (2,0)]⟩,
     ⟨16381, [(43,0), (31,0), (5,0), (2,0)]⟩,
     ⟨16381, [(47,0), (17,0), (7,0), (2,0)]⟩,
     ⟨16381, [(53,0), (17,0), (7,0), (2,0)]⟩,
     ⟨16381, [(29,0), (7,0), (2,0)]⟩,
     ⟨16381, [(47,0), (31,0), (7,0), (2,0)]⟩,
     ⟨16381, [(43,0), (7,0), (2,0)]⟩] = true := by decide +kernel

private theorem run14_3 : Schedule.verified ⟨diagram14, channels14⟩
    [[2, 11, 29, 41],
     [2, 19, 23, 43],
     [2, 19, 31, 43],
     [2, 19, 43, 47],
     [-2, -5],
     [-2, 7],
     [-2, 11],
     [-2, 29],
     [-2, 37],
     [-2, 41]]
    [⟨16381, [(41,0), (29,0), (11,0), (2,0)]⟩,
     ⟨16381, [(43,0), (23,0), (19,0), (2,0)]⟩,
     ⟨16381, [(43,1), (31,0), (19,0), (2,0)]⟩,
     ⟨16381, [(47,0), (43,0), (19,0), (2,0)]⟩,
     ⟨16381, [(-5,1), (-2,0)]⟩,
     ⟨16381, [(7,0), (-2,0)]⟩,
     ⟨16381, [(11,2), (-2,0)]⟩,
     ⟨16381, [(29,1), (-2,0)]⟩,
     ⟨16381, [(37,1), (-2,0)]⟩,
     ⟨16381, [(41,3), (-2,0)]⟩] = true := by decide +kernel

theorem solves14 : plan14.solves stage14 := by
  have h : plan14.verified ⟨diagram14, channels14⟩ := by
    refine ⟨checked14, aligned14, links14, by decide +kernel, ?_⟩
    exact (discharged.append (discharged_of_verified run14_0)
      (discharged.append (discharged_of_verified run14_1)
      (discharged.append (discharged_of_verified run14_2)
      (discharged_of_verified run14_3))))
  apply Plan.solves_of_verified h
  · apply Receiver.entries_checked
    unfold Receiver.entries
    iterate 14 apply List.mem_cons_of_mem
    exact List.mem_cons_self
  · intro _
    refine ⟨two14, ?_, ⟨39, ?_, by decide +kernel⟩, ?_⟩
    · unfold Dyadic.stagesAtTwo
      iterate 3 apply List.mem_cons_of_mem
      exact List.mem_cons_self
    · rw [← Receiver.det_eq]; decide +kernel
    · intro _; decide +kernel

def plan15 : Plan :=
  ⟨true, [
    [2],
    [-2]]⟩

private theorem run15_0 : Schedule.verified ⟨diagram15, channels15⟩
    [[2],
     [-2]]
    [⟨16381, [(2,0)]⟩,
     ⟨16381, [(-2,0)]⟩] = true := by decide +kernel

theorem solves15 : plan15.solves stage15 := by
  have h : plan15.verified ⟨diagram15, channels15⟩ := by
    refine ⟨checked15, aligned15, links15, by decide +kernel, ?_⟩
    exact (discharged_of_verified run15_0)
  apply Plan.solves_of_verified h
  · apply Receiver.entries_checked
    unfold Receiver.entries
    iterate 15 apply List.mem_cons_of_mem
    exact List.mem_cons_self
  · intro _
    refine ⟨two15, ?_, ⟨15, ?_, by decide +kernel⟩, ?_⟩
    · unfold Dyadic.stagesAtTwo
      iterate 4 apply List.mem_cons_of_mem
      exact List.mem_cons_self
    · rw [← Receiver.det_eq]; decide +kernel
    · intro _; decide +kernel

def plan16 : Plan :=
  ⟨false, stage16.rules⟩

private theorem run16_0 : Schedule.verified ⟨diagram16, channels16⟩
    [[3],
     [5, 11],
     [-5, 19],
     [5, 23],
     [11, 13],
     [13, 19]]
    [⟨16381, [(3,0)]⟩,
     ⟨16381, [(11,0), (5,0)]⟩,
     ⟨16381, [(19,0), (-5,0)]⟩,
     ⟨16381, [(23,0), (5,0)]⟩,
     ⟨16381, [(11,0), (13,0)]⟩,
     ⟨16381, [(19,0), (13,0)]⟩] = true := by decide +kernel

theorem solves16 : plan16.solves stage16 := by
  have h : plan16.verified ⟨diagram16, channels16⟩ := by
    refine ⟨checked16, aligned16, links16, by decide +kernel, ?_⟩
    exact (discharged_of_verified run16_0)
  apply Plan.solves_of_verified h
  · apply Receiver.entries_checked
    unfold Receiver.entries
    iterate 16 apply List.mem_cons_of_mem
    exact List.mem_cons_self
  · intro hh
    rw [show plan16.needsTwo = false by decide +kernel] at hh
    contradiction

def plan20 : Plan :=
  ⟨false, stage20.rules⟩

private theorem run20_0 : Schedule.verified ⟨diagram20, channels20⟩
    [[5],
     [3, 11],
     [3, 17],
     [-13, -17],
     [-23, -31],
     [-23, -41],
     [7, 11, -13],
     [-29, 41],
     [29, -41],
     [7, 13, 23],
     [11, -13, 17],
     [7, 23, 29],
     [13, 17, 23],
     [11, -23, 29]]
    [⟨16381, [(5,0)]⟩,
     ⟨16381, [(11,0), (3,0)]⟩,
     ⟨16381, [(17,0), (3,0)]⟩,
     ⟨16381, [(-17,0), (-13,0)]⟩,
     ⟨16381, [(-23,0), (-31,0)]⟩,
     ⟨16381, [(-41,0), (-23,0)]⟩,
     ⟨16381, [(11,0), (-13,0), (7,0)]⟩,
     ⟨16381, [(-29,0), (41,0)]⟩,
     ⟨16381, [(-41,0), (29,0)]⟩,
     ⟨16381, [(23,0), (13,0), (7,0)]⟩,
     ⟨16381, [(17,0), (-13,0), (11,0)]⟩,
     ⟨16381, [(23,0), (29,0), (7,0)]⟩,
     ⟨16381, [(23,0), (17,0), (13,0)]⟩,
     ⟨16381, [(-23,0), (29,0), (11,0)]⟩] = true := by decide +kernel

theorem solves20 : plan20.solves stage20 := by
  have h : plan20.verified ⟨diagram20, channels20⟩ := by
    refine ⟨checked20, aligned20, links20, by decide +kernel, ?_⟩
    exact (discharged_of_verified run20_0)
  apply Plan.solves_of_verified h
  · apply Receiver.entries_checked
    unfold Receiver.entries
    iterate 20 apply List.mem_cons_of_mem
    exact List.mem_cons_self
  · intro hh
    rw [show plan20.needsTwo = false by decide +kernel] at hh
    contradiction

end NumberTheory.QuadraticForms.Internal.Neighbour
