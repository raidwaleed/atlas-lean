/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.QuadraticForms.Internal.AllKeys
public import MathlibExt.NumberTheory.QuadraticForms.Internal.LocalBlock
public import MathlibExt.NumberTheory.QuadraticForms.Internal.OrbitTable
public import MathlibExt.NumberTheory.QuadraticForms.Internal.ProfilesA
public import MathlibExt.NumberTheory.QuadraticForms.Internal.ProfilesB

/-!
# Matching the local data to the canonical extensions

The projections of the block list agree with the lists of canonical forms, orbit
grids and local residue tables respectively. Each block declares all prime divisors
of its ternary determinant.
-/

@[expose] public section

namespace NumberTheory.QuadraticForms.Internal.LocalBlock

def block0 : LocalBlock :=
  ⟨Keys.keys0, MarkGrid.grid0, LocalTable.list0, Profile.rows0, [2]⟩

def block1 : LocalBlock :=
  ⟨Keys.keys1, MarkGrid.grid1, LocalTable.list1, Profile.rows1, [2]⟩

def block2 : LocalBlock :=
  ⟨Keys.keys2, MarkGrid.grid2, LocalTable.list2, Profile.rows2, [2, 3]⟩

def block3 : LocalBlock :=
  ⟨Keys.keys3, MarkGrid.grid3, LocalTable.list3, Profile.rows3, [2, 3]⟩

def block4 : LocalBlock :=
  ⟨Keys.keys4, MarkGrid.grid4, LocalTable.list4, Profile.rows4, [2, 7]⟩

def block5 : LocalBlock :=
  ⟨Keys.keys5, MarkGrid.grid5, LocalTable.list5, Profile.rows5, [2, 11]⟩

def block6 : LocalBlock :=
  ⟨Keys.keys6, MarkGrid.grid6, LocalTable.list6, Profile.rows6, [2]⟩

def block7 : LocalBlock :=
  ⟨Keys.keys7, MarkGrid.grid7, LocalTable.list7, Profile.rows7, [2, 5]⟩

def block8 : LocalBlock :=
  ⟨Keys.keys8, MarkGrid.grid8, LocalTable.list8, Profile.rows8, [2]⟩

def block9 : LocalBlock :=
  ⟨Keys.keys9, MarkGrid.grid9, LocalTable.list9, Profile.rows9, [2, 3]⟩

def block10 : LocalBlock :=
  ⟨Keys.keys10, MarkGrid.grid10, LocalTable.list10, Profile.rows10, [2]⟩

def block11 : LocalBlock :=
  ⟨Keys.keys11, MarkGrid.grid11, LocalTable.list11, Profile.rows11, [2, 5]⟩

def block12 : LocalBlock :=
  ⟨Keys.keys12, MarkGrid.grid12, LocalTable.list12, Profile.rows12, [2, 23]⟩

def block13 : LocalBlock :=
  ⟨Keys.keys13, MarkGrid.grid13, LocalTable.list13, Profile.rows13, [2, 31]⟩

def block14 : LocalBlock :=
  ⟨Keys.keys14, MarkGrid.grid14, LocalTable.list14, Profile.rows14, [2, 3, 13]⟩

def block15 : LocalBlock :=
  ⟨Keys.keys15, MarkGrid.grid15, LocalTable.list15, Profile.rows15, [2, 3, 5]⟩

def block16 : LocalBlock :=
  ⟨Keys.keys16, MarkGrid.grid16, LocalTable.list16, Profile.rows16, [2, 7]⟩

def block17 : LocalBlock :=
  ⟨Keys.keys17, MarkGrid.grid17, LocalTable.list17, Profile.rows17, [2, 3]⟩

def block18 : LocalBlock :=
  ⟨Keys.keys18, MarkGrid.grid18, LocalTable.list18, Profile.rows18, [2, 3]⟩

def block19 : LocalBlock :=
  ⟨Keys.keys19, MarkGrid.grid19, LocalTable.list19, Profile.rows19, [2, 11]⟩

def block20 : LocalBlock :=
  ⟨Keys.keys20, MarkGrid.grid20, LocalTable.list20, Profile.rows20, [2, 19]⟩

def block21 : LocalBlock :=
  ⟨Keys.keys21, MarkGrid.grid21, LocalTable.list21, Profile.rows21, [2, 13]⟩

def block22 : LocalBlock :=
  ⟨Keys.keys22, MarkGrid.grid22, LocalTable.list22, Profile.rows22, [2, 29]⟩

def block23 : LocalBlock :=
  ⟨Keys.keys23, MarkGrid.grid23, LocalTable.list23, Profile.rows23, [2, 3, 7]⟩

def block24 : LocalBlock :=
  ⟨Keys.keys24, MarkGrid.grid24, LocalTable.list24, Profile.rows24, [2, 37]⟩

def block25 : LocalBlock :=
  ⟨Keys.keys25, MarkGrid.grid25, LocalTable.list25, Profile.rows25, [2, 3]⟩

def block26 : LocalBlock :=
  ⟨Keys.keys26, MarkGrid.grid26, LocalTable.list26, Profile.rows26, [2, 17]⟩

def block27 : LocalBlock :=
  ⟨Keys.keys27, MarkGrid.grid27, LocalTable.list27, Profile.rows27, [2, 7]⟩

def block28 : LocalBlock :=
  ⟨Keys.keys28, MarkGrid.grid28, LocalTable.list28, Profile.rows28, [2, 3, 7]⟩

def block29 : LocalBlock :=
  ⟨Keys.keys29, MarkGrid.grid29, LocalTable.list29, Profile.rows29, [2, 5]⟩

def block30 : LocalBlock :=
  ⟨Keys.keys30, MarkGrid.grid30, LocalTable.list30, Profile.rows30, [2, 17]⟩

def block31 : LocalBlock :=
  ⟨Keys.keys31, MarkGrid.grid31, LocalTable.list31, Profile.rows31, [2, 5]⟩

def block32 : LocalBlock :=
  ⟨Keys.keys32, MarkGrid.grid32, LocalTable.list32, Profile.rows32, [2, 5]⟩

def block33 : LocalBlock :=
  ⟨Keys.keys33, MarkGrid.grid33, LocalTable.list33, Profile.rows33, [2, 19]⟩

def block34 : LocalBlock :=
  ⟨Keys.keys34, MarkGrid.grid34, LocalTable.list34, Profile.rows34, [2, 3]⟩

def blocks : List LocalBlock :=
  [block0, block1, block2, block3, block4, block5, block6,
   block7, block8, block9, block10, block11, block12, block13,
   block14, block15, block16, block17, block18, block19, block20,
   block21, block22, block23, block24, block25, block26, block27,
   block28, block29, block30, block31, block32, block33, block34]

theorem blocks_keys : blocks.map keys = Keys.tables := rfl

private theorem blocks_grid : blocks.map (fun B => (B.keys.stage, B.grid)) = MarkGrid.items := rfl

private theorem blocks_tables : blocks.map (fun B => (B.keys.stage, B.tables)) =
    LocalTable.items := rfl

private theorem basic_all : blocks.all basic = true := by decide +kernel

private theorem translations {B : LocalBlock} (hB : B ∈ blocks) :
    B.profiles.all (fun P => P.check B.keys.stage.T B.tables) = true := by
  simp only [blocks, List.mem_cons, List.not_mem_nil, or_false] at hB
  rcases hB with rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl
  · exact Profile.correct0
  · exact Profile.correct1
  · exact Profile.correct2
  · exact Profile.correct3
  · exact Profile.correct4
  · exact Profile.correct5
  · exact Profile.correct6
  · exact Profile.correct7
  · exact Profile.correct8
  · exact Profile.correct9
  · exact Profile.correct10
  · exact Profile.correct11
  · exact Profile.correct12
  · exact Profile.correct13
  · exact Profile.correct14
  · exact Profile.correct15
  · exact Profile.correct16
  · exact Profile.correct17
  · exact Profile.correct18
  · exact Profile.correct19
  · exact Profile.correct20
  · exact Profile.correct21
  · exact Profile.correct22
  · exact Profile.correct23
  · exact Profile.correct24
  · exact Profile.correct25
  · exact Profile.correct26
  · exact Profile.correct27
  · exact Profile.correct28
  · exact Profile.correct29
  · exact Profile.correct30
  · exact Profile.correct31
  · exact Profile.correct32
  · exact Profile.correct33
  · exact Profile.correct34

theorem valid_of_mem {B : LocalBlock} (hB : B ∈ blocks) : B.valid := by
  have hg : (B.keys.stage, B.grid) ∈ MarkGrid.items := by
    rw [← blocks_grid]
    exact List.mem_map.mpr ⟨B, hB, rfl⟩
  have ht : (B.keys.stage, B.tables) ∈ LocalTable.items := by
    rw [← blocks_tables]
    exact List.mem_map.mpr ⟨B, hB, rfl⟩
  exact ⟨List.all_eq_true.mp basic_all B hB, MarkGrid.items_checked hg,
    LocalTable.items_checked ht, translations hB⟩

end NumberTheory.QuadraticForms.Internal.LocalBlock
