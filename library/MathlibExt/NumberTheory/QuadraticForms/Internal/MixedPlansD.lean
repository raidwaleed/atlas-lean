/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.QuadraticForms.Internal.PlanTransfer
public import MathlibExt.NumberTheory.QuadraticForms.Internal.ChannelsD

/-!
# Simultaneous tests and their elimination schedules

Each schedule lists the signed slots from last to first, with the number of
pruning steps at each addition. The last argument of the transfer lemma
checks the extra data at two precisely when the plan uses a dyadic move.
-/

@[expose] public section

namespace NumberTheory.QuadraticForms.Internal.Neighbour

def plan24 : Plan :=
  ⟨true, [
    [2, -13, 17, 29],
    [2, -13, 41],
    [2, -7, -13],
    [2, -7, 11, 23],
    [2, -7, 11, 41],
    [2, -7, 11, 43],
    [2, -7, 13, 23],
    [2, -7, 17, 23],
    [2, -7, 17, 41],
    [2, -7, 17, 43],
    [2, -7, 19, 41],
    [2, -7, 19, 43],
    [2, -7, 23, 31],
    [2, -7, 31, 43],
    [2, -5, 7, 23],
    [2, -5, 7, 47],
    [2, -5, 11, 19],
    [2, -5, 13],
    [2, -5, 41],
    [2, 3, -13, 19],
    [2, 3, -13, 29],
    [2, 3, -11, 31, 43],
    [2, 3, -7, 17],
    [2, 3, -7, 19],
    [2, 3, -5, 17],
    [2, 3, -5, 19],
    [2, 3, -5, 23],
    [2, 3, 5, 11, 23],
    [2, 3, 5, 13],
    [2, 3, 5, 17, 41],
    [2, 3, 7, -19],
    [2, 3, 7, 11, 17],
    [2, 3, 7, 11, 23],
    [2, 3, 7, 13],
    [2, 3, 7, 17, 29],
    [2, 3, 11, -13],
    [2, 3, 13, -19, 41],
    [2, 3, 13, 31],
    [2, 3, 19, 29, 31],
    [2, 5, -19, 29],
    [2, 5, -17, 29],
    [2, 5, -13],
    [2, 5, -11, 17],
    [2, 5, -11, 23],
    [2, 5, -11, 41],
    [2, 5, -11, 43],
    [2, 5, -7, 17],
    [2, 5, -7, 19],
    [2, 5, 7, 13],
    [2, 5, 7, 31, 47],
    [2, 5, 13, 17],
    [2, 5, 13, 19],
    [2, 5, 13, 43],
    [2, 7, -13, 29],
    [2, 7, -11, 41],
    [2, 7, 11, 23, 29],
    [2, 7, 31, 41],
    [2, 13, 31, 41],
    [-2, -5],
    [-2, 7],
    [-2, 11],
    [-2, 13],
    [-2, 29],
    [-2, 41]]⟩

private theorem run24_0 : Schedule.verified ⟨diagram24, channels24⟩
    [[2, -13, 17, 29],
     [2, -13, 41],
     [2, -7, -13],
     [2, -7, 11, 23],
     [2, -7, 11, 41],
     [2, -7, 11, 43],
     [2, -7, 13, 23],
     [2, -7, 17, 23],
     [2, -7, 17, 41]]
    [⟨16381, [(29,0), (17,0), (-13,0), (2,0)]⟩,
     ⟨16381, [(41,1), (-13,0), (2,0)]⟩,
     ⟨16381, [(-13,0), (-7,0), (2,0)]⟩,
     ⟨16381, [(23,0), (11,0), (-7,0), (2,0)]⟩,
     ⟨16381, [(41,0), (11,0), (-7,0), (2,0)]⟩,
     ⟨16381, [(43,1), (11,0), (-7,0), (2,0)]⟩,
     ⟨16381, [(23,0), (13,1), (-7,0), (2,0)]⟩,
     ⟨16381, [(23,0), (17,1), (-7,0), (2,0)]⟩,
     ⟨16381, [(41,0), (17,1), (-7,0), (2,0)]⟩] = true := by decide +kernel

private theorem run24_1 : Schedule.verified ⟨diagram24, channels24⟩
    [[2, -7, 17, 43],
     [2, -7, 19, 41],
     [2, -7, 19, 43],
     [2, -7, 23, 31],
     [2, -7, 31, 43],
     [2, -5, 7, 23],
     [2, -5, 7, 47],
     [2, -5, 11, 19],
     [2, -5, 13],
     [2, -5, 41],
     [2, 3, -13, 19],
     [2, 3, -13, 29]]
    [⟨16381, [(43,0), (17,1), (-7,0), (2,0)]⟩,
     ⟨16381, [(41,0), (19,0), (-7,0), (2,0)]⟩,
     ⟨16381, [(43,1), (19,0), (-7,0), (2,0)]⟩,
     ⟨16381, [(31,0), (23,2), (-7,0), (2,0)]⟩,
     ⟨16381, [(43,0), (31,1), (-7,0), (2,0)]⟩,
     ⟨16381, [(23,0), (7,0), (-5,0), (2,0)]⟩,
     ⟨16381, [(47,0), (7,0), (-5,0), (2,0)]⟩,
     ⟨16381, [(19,0), (11,1), (-5,0), (2,0)]⟩,
     ⟨16381, [(13,0), (-5,0), (2,0)]⟩,
     ⟨16381, [(41,1), (-5,0), (2,0)]⟩,
     ⟨16381, [(19,0), (-13,0), (3,0), (2,0)]⟩,
     ⟨16381, [(29,0), (-13,0), (3,0), (2,0)]⟩] = true := by decide +kernel

private theorem run24_2 : Schedule.verified ⟨diagram24, channels24⟩
    [[2, 3, -11, 31, 43],
     [2, 3, -7, 17],
     [2, 3, -7, 19],
     [2, 3, -5, 17],
     [2, 3, -5, 19],
     [2, 3, -5, 23],
     [2, 3, 5, 11, 23],
     [2, 3, 5, 13],
     [2, 3, 5, 17, 41],
     [2, 3, 7, -19],
     [2, 3, 7, 11, 17],
     [2, 3, 7, 11, 23],
     [2, 3, 7, 13]]
    [⟨16381, [(43,0), (31,1), (-11,0), (3,0), (2,0)]⟩,
     ⟨16381, [(17,0), (-7,0), (3,0), (2,0)]⟩,
     ⟨16381, [(19,0), (-7,0), (3,0), (2,0)]⟩,
     ⟨16381, [(17,0), (-5,0), (3,0), (2,0)]⟩,
     ⟨16381, [(19,0), (-5,0), (3,0), (2,0)]⟩,
     ⟨16381, [(23,0), (-5,0), (3,0), (2,0)]⟩,
     ⟨16381, [(23,0), (11,0), (5,0), (3,0), (2,0)]⟩,
     ⟨16381, [(13,0), (5,0), (3,0), (2,0)]⟩,
     ⟨16381, [(41,0), (17,0), (5,0), (3,0), (2,0)]⟩,
     ⟨16381, [(-19,0), (7,0), (3,0), (2,0)]⟩,
     ⟨16381, [(17,0), (11,0), (7,0), (3,0), (2,0)]⟩,
     ⟨16381, [(23,0), (11,0), (7,0), (3,0), (2,0)]⟩,
     ⟨16381, [(13,0), (7,0), (3,0), (2,0)]⟩] = true := by decide +kernel

private theorem run24_3 : Schedule.verified ⟨diagram24, channels24⟩
    [[2, 3, 7, 17, 29],
     [2, 3, 11, -13],
     [2, 3, 13, -19, 41],
     [2, 3, 13, 31],
     [2, 3, 19, 29, 31]]
    [⟨16381, [(29,0), (17,0), (7,0), (3,0), (2,0)]⟩,
     ⟨16381, [(-13,0), (11,0), (3,0), (2,0)]⟩,
     ⟨16381, [(41,0), (-19,0), (13,0), (3,0), (2,0)]⟩,
     ⟨16381, [(31,0), (13,0), (3,0), (2,0)]⟩,
     ⟨16381, [(31,0), (29,0), (19,0), (3,0), (2,0)]⟩] = true := by decide +kernel

private theorem run24_4 : Schedule.verified ⟨diagram24, channels24⟩
    [[2, 5, -19, 29],
     [2, 5, -17, 29],
     [2, 5, -13],
     [2, 5, -11, 17]]
    [⟨16381, [(29,1), (-19,0), (5,0), (2,0)]⟩,
     ⟨16381, [(29,1), (-17,0), (5,0), (2,0)]⟩,
     ⟨16381, [(-13,0), (5,0), (2,0)]⟩,
     ⟨16381, [(17,1), (-11,0), (5,0), (2,0)]⟩] = true := by decide +kernel

private theorem run24_5 : Schedule.verified ⟨diagram24, channels24⟩
    [[2, 5, -11, 23],
     [2, 5, -11, 41],
     [2, 5, -11, 43],
     [2, 5, -7, 17],
     [2, 5, -7, 19],
     [2, 5, 7, 13],
     [2, 5, 7, 31, 47],
     [2, 5, 13, 17],
     [2, 5, 13, 19],
     [2, 5, 13, 43],
     [2, 7, -13, 29]]
    [⟨16381, [(23,1), (-11,0), (5,0), (2,0)]⟩,
     ⟨16381, [(41,0), (-11,0), (5,0), (2,0)]⟩,
     ⟨16381, [(43,0), (-11,0), (5,0), (2,0)]⟩,
     ⟨16381, [(17,1), (-7,0), (5,0), (2,0)]⟩,
     ⟨16381, [(19,0), (-7,0), (5,0), (2,0)]⟩,
     ⟨16381, [(13,0), (7,0), (5,0), (2,0)]⟩,
     ⟨16381, [(47,0), (31,0), (7,0), (5,0), (2,0)]⟩,
     ⟨16381, [(17,0), (13,0), (5,0), (2,0)]⟩,
     ⟨16381, [(19,0), (13,0), (5,0), (2,0)]⟩,
     ⟨16381, [(43,0), (13,0), (5,0), (2,0)]⟩,
     ⟨16381, [(29,0), (-13,0), (7,0), (2,0)]⟩] = true := by decide +kernel

private theorem run24_6 : Schedule.verified ⟨diagram24, channels24⟩
    [[2, 7, -11, 41],
     [2, 7, 11, 23, 29],
     [2, 7, 31, 41]]
    [⟨16381, [(41,0), (-11,0), (7,0), (2,0)]⟩,
     ⟨16381, [(29,0), (23,0), (11,0), (7,0), (2,0)]⟩,
     ⟨16381, [(41,0), (31,0), (7,0), (2,0)]⟩] = true := by decide +kernel

private theorem run24_7 : Schedule.verified ⟨diagram24, channels24⟩
    [[2, 13, 31, 41],
     [-2, -5],
     [-2, 7],
     [-2, 11],
     [-2, 13],
     [-2, 29],
     [-2, 41]]
    [⟨16381, [(41,0), (31,0), (13,0), (2,0)]⟩,
     ⟨16381, [(-5,0), (-2,0)]⟩,
     ⟨16381, [(7,1), (-2,0)]⟩,
     ⟨16381, [(11,3), (-2,0)]⟩,
     ⟨16381, [(13,1), (-2,0)]⟩,
     ⟨16381, [(29,1), (-2,0)]⟩,
     ⟨16381, [(41,2), (-2,0)]⟩] = true := by decide +kernel

theorem solves24 : plan24.solves stage24 := by
  have h : plan24.verified ⟨diagram24, channels24⟩ := by
    refine ⟨checked24, aligned24, links24, by decide +kernel, ?_⟩
    exact (discharged.append (discharged_of_verified run24_0)
      (discharged.append (discharged_of_verified run24_1)
      (discharged.append (discharged_of_verified run24_2)
      (discharged.append (discharged_of_verified run24_3)
      (discharged.append (discharged_of_verified run24_4)
      (discharged.append (discharged_of_verified run24_5)
      (discharged.append (discharged_of_verified run24_6)
      (discharged_of_verified run24_7))))))))
  apply Plan.solves_of_verified h
  · apply Receiver.entries_checked
    unfold Receiver.entries
    iterate 24 apply List.mem_cons_of_mem
    exact List.mem_cons_self
  · intro _
    refine ⟨two24, ?_, ⟨37, ?_, by decide +kernel⟩, ?_⟩
    · unfold Dyadic.stagesAtTwo
      iterate 6 apply List.mem_cons_of_mem
      exact List.mem_cons_self
    · rw [← Receiver.det_eq]; decide +kernel
    · intro _; decide +kernel

def plan26 : Plan :=
  ⟨false, stage26.rules⟩

private theorem run26_0 : Schedule.verified ⟨diagram26, channels26⟩
    [[3],
     [7],
     [-5, 11],
     [5, 19],
     [13, 19],
     [5, 11, 13]]
    [⟨16381, [(3,0)]⟩,
     ⟨16381, [(7,0)]⟩,
     ⟨16381, [(11,0), (-5,0)]⟩,
     ⟨16381, [(19,0), (5,0)]⟩,
     ⟨16381, [(13,0), (19,0)]⟩,
     ⟨16381, [(11,0), (13,0), (5,0)]⟩] = true := by decide +kernel

theorem solves26 : plan26.solves stage26 := by
  have h : plan26.verified ⟨diagram26, channels26⟩ := by
    refine ⟨checked26, aligned26, links26, by decide +kernel, ?_⟩
    exact (discharged_of_verified run26_0)
  apply Plan.solves_of_verified h
  · apply Receiver.entries_checked
    unfold Receiver.entries
    iterate 26 apply List.mem_cons_of_mem
    exact List.mem_cons_self
  · intro hh
    rw [show plan26.needsTwo = false by decide +kernel] at hh
    contradiction

def plan27 : Plan :=
  ⟨false, stage27.rules⟩

private theorem run27_0 : Schedule.verified ⟨diagram27, channels27⟩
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

theorem solves27 : plan27.solves stage27 := by
  have h : plan27.verified ⟨diagram27, channels27⟩ := by
    refine ⟨checked27, aligned27, links27, by decide +kernel, ?_⟩
    exact (discharged_of_verified run27_0)
  apply Plan.solves_of_verified h
  · apply Receiver.entries_checked
    unfold Receiver.entries
    iterate 27 apply List.mem_cons_of_mem
    exact List.mem_cons_self
  · intro hh
    rw [show plan27.needsTwo = false by decide +kernel] at hh
    contradiction

def plan28 : Plan :=
  ⟨true, [
    [2],
    [-2]]⟩

private theorem run28_0 : Schedule.verified ⟨diagram28, channels28⟩
    [[2],
     [-2]]
    [⟨16381, [(2,0)]⟩,
     ⟨16381, [(-2,0)]⟩] = true := by decide +kernel

theorem solves28 : plan28.solves stage28 := by
  have h : plan28.verified ⟨diagram28, channels28⟩ := by
    refine ⟨checked28, aligned28, links28, by decide +kernel, ?_⟩
    exact (discharged_of_verified run28_0)
  apply Plan.solves_of_verified h
  · apply Receiver.entries_checked
    unfold Receiver.entries
    iterate 28 apply List.mem_cons_of_mem
    exact List.mem_cons_self
  · intro _
    refine ⟨two28, ?_, ⟨21, ?_, by decide +kernel⟩, ?_⟩
    · unfold Dyadic.stagesAtTwo
      iterate 7 apply List.mem_cons_of_mem
      exact List.mem_cons_self
    · rw [← Receiver.det_eq]; decide +kernel
    · intro _; decide +kernel

def plan30 : Plan :=
  ⟨true, [
    [2],
    [-2]]⟩

private theorem run30_0 : Schedule.verified ⟨diagram30, channels30⟩
    [[2],
     [-2]]
    [⟨16381, [(2,0)]⟩,
     ⟨16381, [(-2,0)]⟩] = true := by decide +kernel

theorem solves30 : plan30.solves stage30 := by
  have h : plan30.verified ⟨diagram30, channels30⟩ := by
    refine ⟨checked30, aligned30, links30, by decide +kernel, ?_⟩
    exact (discharged_of_verified run30_0)
  apply Plan.solves_of_verified h
  · apply Receiver.entries_checked
    unfold Receiver.entries
    iterate 30 apply List.mem_cons_of_mem
    exact List.mem_cons_self
  · intro _
    refine ⟨two30, ?_, ⟨17, ?_, by decide +kernel⟩, ?_⟩
    · unfold Dyadic.stagesAtTwo
      iterate 8 apply List.mem_cons_of_mem
      exact List.mem_cons_self
    · rw [← Receiver.det_eq]; decide +kernel
    · intro _; decide +kernel

def plan33 : Plan :=
  ⟨true, [
    [2, 3],
    [2, 5, 47],
    [2, 7],
    [2, 11],
    [2, 13, 23],
    [2, 17, 43],
    [2, 31],
    [-2]]⟩

private theorem run33_0 : Schedule.verified ⟨diagram33, channels33⟩
    [[2, 3],
     [2, 5, 47],
     [2, 7],
     [2, 11],
     [2, 13, 23],
     [2, 17, 43],
     [2, 31],
     [-2]]
    [⟨16381, [(3,0), (2,0)]⟩,
     ⟨16381, [(47,0), (5,0), (2,0)]⟩,
     ⟨16381, [(7,0), (2,0)]⟩,
     ⟨16381, [(11,0), (2,0)]⟩,
     ⟨16381, [(23,0), (13,0), (2,0)]⟩,
     ⟨16381, [(43,0), (17,0), (2,0)]⟩,
     ⟨16381, [(31,0), (2,0)]⟩,
     ⟨16381, [(-2,0)]⟩] = true := by decide +kernel

theorem solves33 : plan33.solves stage33 := by
  have h : plan33.verified ⟨diagram33, channels33⟩ := by
    refine ⟨checked33, aligned33, links33, by decide +kernel, ?_⟩
    exact (discharged_of_verified run33_0)
  apply Plan.solves_of_verified h
  · apply Receiver.entries_checked
    unfold Receiver.entries
    iterate 33 apply List.mem_cons_of_mem
    exact List.mem_cons_self
  · intro _
    refine ⟨two33, ?_, ⟨19, ?_, by decide +kernel⟩, ?_⟩
    · unfold Dyadic.stagesAtTwo
      iterate 9 apply List.mem_cons_of_mem
      exact List.mem_cons_self
    · rw [← Receiver.det_eq]; decide +kernel
    · intro _; decide +kernel

end NumberTheory.QuadraticForms.Internal.Neighbour
