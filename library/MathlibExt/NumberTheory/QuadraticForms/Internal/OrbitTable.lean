/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.QuadraticForms.Internal.MarkOrbits

/-!
# Discriminant orbit comparisons for the ternary stages

The columns give generators and their periods. A set bit of the mask certifies that the
point of the box has a unique orbit with its prescribed norm and order. An unset bit says
nothing about its point. The final lists give isometries and order probes; completeness
of either list is unnecessary.
-/

open Matrix

@[expose] public section

namespace NumberTheory.QuadraticForms.Internal.MarkGrid

/- The discriminant grid for step 0. -/
def grid0 : MarkGrid :=
  ⟨!![0,0,4; 0,4,0; 4,0,0],
   !![0,0,1; 0,1,0; 1,0,0],
   ![2, 2, 2], 0xff,
   [!![-1,0,0; 0,-1,0; 0,0,-1],
    !![0,-1,0; -1,0,0; 0,0,-1],
    !![0,0,-1; -1,0,0; 0,-1,0],
    !![-1,0,0; 0,0,-1; 0,-1,0],
    !![0,-1,0; 0,0,-1; -1,0,0]], []⟩

private theorem check0 : grid0.check stage0.T = true := by decide +kernel

/- The discriminant grid for step 1. -/
def grid1 : MarkGrid :=
  ⟨!![0,0,8; 0,8,0; 4,0,0],
   !![0,0,1; 0,1,0; 1,0,0],
   ![4, 2, 2], 0xe07,
   [!![-1,0,0; 0,-1,0; 0,0,-1],
    !![0,-1,0; -1,0,0; 0,0,-1]], [1]⟩

private theorem check1 : grid1.check stage1.T = true := by decide +kernel

/- The discriminant grid for step 2. -/
def grid2 : MarkGrid :=
  ⟨!![0,0,12; 0,12,0; 4,0,0],
   !![0,0,1; 0,1,0; 1,0,0],
   ![6, 2, 2], 0x797979,
   [!![-1,0,0; 0,-1,0; 0,0,-1],
    !![-1,0,0; 0,-1,0; 0,0,1],
    !![0,-1,0; -1,0,0; 0,0,1],
    !![0,-1,0; -1,0,0; 0,0,-1]], [1, 3]⟩

private theorem check2 : grid2.check stage2.T = true := by decide +kernel

/- The discriminant grid for step 3. -/
def grid3 : MarkGrid :=
  ⟨!![3,0,0; 2,0,0; 2,0,0],
   !![3,2,2; 0,0,0; 0,0,0],
   ![6, 1, 1], 0x3f,
   [!![-1,0,0; 0,-1,-1; 0,0,1],
    !![-1,0,0; 0,-1,0; 0,0,-1]], []⟩

private theorem check3 : grid3.check stage3.T = true := by decide +kernel

/- The discriminant grid for step 4. -/
def grid4 : MarkGrid :=
  ⟨!![7,0,0; 2,0,0; 4,0,0],
   !![7,4,8; 0,0,0; 0,0,0],
   ![14, 1, 1], 0x3fff,
   [!![-1,0,0; 0,-1,0; 0,0,-1],
    !![-1,0,0; 0,-1,1; 0,0,1]], []⟩

private theorem check4 : grid4.check stage4.T = true := by decide +kernel

/- The discriminant grid for step 5. -/
def grid5 : MarkGrid :=
  ⟨!![11,0,0; 2,0,0; 4,0,0],
   !![11,6,12; 0,0,0; 0,0,0],
   ![22, 1, 1], 0x3fffff,
   [!![-1,0,0; 0,-1,0; 0,0,-1],
    !![-1,0,0; 0,-1,1; 0,0,1]], []⟩

private theorem check5 : grid5.check stage5.T = true := by decide +kernel

/- The discriminant grid for step 6. -/
def grid6 : MarkGrid :=
  ⟨!![1,0,0; 1,0,0; 2,0,0],
   !![3,3,2; 0,0,0; 0,0,0],
   ![4, 1, 1], 0xf,
   [!![-1,0,0; 0,-1,0; -1,1,1],
    !![-1,0,1; 0,-1,-1; -1,1,1]], []⟩

private theorem check6 : grid6.check stage6.T = true := by decide +kernel

/- The discriminant grid for step 7. -/
def grid7 : MarkGrid :=
  ⟨!![1,0,0; 11,0,0; 2,0,0],
   !![11,1,2; 0,0,0; 0,0,0],
   ![20, 1, 1], 0xfffff,
   [!![-1,0,0; 0,-1,0; 0,0,-1],
    !![-1,0,1; 0,-1,1; 0,0,1],
    !![0,-1,0; -1,0,0; 0,0,-1],
    !![0,-1,1; -1,0,1; 0,0,1]], []⟩

private theorem check7 : grid7.check stage7.T = true := by decide +kernel

/- The discriminant grid for step 8. -/
def grid8 : MarkGrid :=
  ⟨!![0,0,16; 0,8,0; 8,0,0],
   !![0,0,1; 0,1,0; 1,0,0],
   ![4, 4, 2], 0xffdffffd,
   [!![-1,0,0; 0,-1,0; 0,0,-1],
    !![-1,0,0; 0,1,0; 0,0,-1],
    !![-1,0,0; 0,0,1; 0,-1,0],
    !![-1,0,0; 0,0,-1; 0,-1,0],
    !![-1,0,0; 0,0,-1; 0,1,0],
    !![-1,0,0; 0,-1,0; 0,0,1],
    !![-1,0,0; 0,0,1; 0,1,0]], [1, 2]⟩

private theorem check8 : grid8.check stage8.T = true := by decide +kernel

/- The discriminant grid for step 9. -/
def grid9 : MarkGrid :=
  ⟨!![0,0,24; 12,0,0; 8,24,0],
   !![0,9,4; 0,1,1; 1,0,0],
   ![12, 2, 2], 0x900090009,
   [!![-1,0,0; 0,-1,0; 0,0,-1],
    !![-1,0,0; 0,-1,0; 0,0,1]], [1, 3]⟩

private theorem check9 : grid9.check stage9.T = true := by decide +kernel

/- The discriminant grid for step 10. -/
def grid10 : MarkGrid :=
  ⟨!![0,0,32; 0,16,0; 8,0,0],
   !![0,0,1; 0,1,0; 1,0,0],
   ![8, 4, 2], 0xcc33cc01cc33cc01,
   [!![-1,0,0; 0,-1,0; 0,0,-1],
    !![-1,0,0; 0,1,0; 0,0,1],
    !![-1,0,0; 0,-1,0; 0,0,1],
    !![-1,0,0; 0,1,0; 0,0,-1]], [1, 2]⟩

private theorem check10 : grid10.check stage10.T = true := by decide +kernel

/- The discriminant grid for step 11. -/
def grid11 : MarkGrid :=
  ⟨!![0,0,40; 20,0,0; 8,40,0],
   !![0,5,16; 0,1,1; 1,0,0],
   ![20, 2, 2], 0x8010801080108010801,
   [!![-1,0,0; 0,-1,0; 0,0,-1],
    !![-1,0,0; 0,-1,0; 0,0,1]], [1, 5]⟩

private theorem check11 : grid11.check stage11.T = true := by decide +kernel

/- The discriminant grid for step 12. -/
def grid12 : MarkGrid :=
  ⟨!![23,0,0; 2,0,0; 38,0,0],
   !![23,6,22; 0,0,0; 0,0,0],
   ![46, 1, 1], 0x3fffffffffff,
   [!![-1,0,0; 0,-1,0; 0,0,-1],
    !![-1,0,0; 0,1,0; 0,0,1]], []⟩

private theorem check12 : grid12.check stage12.T = true := by decide +kernel

/- The discriminant grid for step 13. -/
def grid13 : MarkGrid :=
  ⟨!![31,0,0; 2,0,0; 54,0,0],
   !![31,8,30; 0,0,0; 0,0,0],
   ![62, 1, 1], 0x3fffffffffffffff,
   [!![-1,0,0; 0,-1,0; 0,0,-1],
    !![-1,0,0; 0,1,0; 0,0,1]], []⟩

private theorem check13 : grid13.check stage13.T = true := by decide +kernel

/- The discriminant grid for step 14. -/
def grid14 : MarkGrid :=
  ⟨!![39,0,0; 2,0,0; 70,0,0],
   !![39,10,38; 0,0,0; 0,0,0],
   ![78, 1, 1], 0x926925924924d24b249,
   [!![-1,0,0; 0,-1,0; 0,0,-1],
    !![-1,0,0; 0,1,0; 0,0,1]], []⟩

private theorem check14 : grid14.check stage14.T = true := by decide +kernel

/- The discriminant grid for step 15. -/
def grid15 : MarkGrid :=
  ⟨!![15,0,0; 2,0,0; 22,0,0],
   !![15,4,14; 0,0,0; 0,0,0],
   ![30, 1, 1], 0x3fffffff,
   [!![-1,0,0; 0,-1,0; 0,0,-1],
    !![-1,0,0; 0,1,0; 0,0,1],
    !![-1,0,0; 0,0,1; 0,1,0],
    !![-1,0,0; 0,0,-1; 0,-1,0]], []⟩

private theorem check15 : grid15.check stage15.T = true := by decide +kernel

/- The discriminant grid for step 16. -/
def grid16 : MarkGrid :=
  ⟨!![0,0,28; 4,0,0; 8,28,0],
   !![0,4,1; 0,1,0; 1,0,0],
   ![14, 2, 2], 0x75757575757575,
   [!![-1,0,0; 0,-1,0; 0,0,-1],
    !![-1,0,0; 0,-1,1; 0,0,1],
    !![-1,0,0; 0,1,0; 0,0,1],
    !![-1,0,0; 0,1,-1; 0,0,-1]], [1, 7]⟩

private theorem check16 : grid16.check stage16.T = true := by decide +kernel

/- The discriminant grid for step 17. -/
def grid17 : MarkGrid :=
  ⟨!![0,0,36; 4,0,0; 8,36,0],
   !![0,5,1; 0,1,0; 1,0,0],
   ![18, 2, 2], 0x212121212121212121,
   [!![-1,0,0; 0,-1,0; 0,0,-1],
    !![-1,0,0; 0,-1,1; 0,0,1]], [1, 2]⟩

private theorem check17 : grid17.check stage17.T = true := by decide +kernel

/- The discriminant grid for step 18. -/
def grid18 : MarkGrid :=
  ⟨!![4,0,0; 4,0,0; 3,0,0],
   !![8,8,9; 0,0,0; 0,0,0],
   ![12, 1, 1], 0xfff,
   [!![-1,-1,0; 0,1,0; 0,0,-1],
    !![-1,-1,0; 0,1,0; 0,0,1],
    !![-1,0,0; 0,-1,0; 0,0,1],
    !![-1,0,0; 0,-1,0; 0,0,-1]], []⟩

private theorem check18 : grid18.check stage18.T = true := by decide +kernel

/- The discriminant grid for step 19. -/
def grid19 : MarkGrid :=
  ⟨!![4,0,0; 11,0,0; 8,0,0],
   !![28,33,12; 0,0,0; 0,0,0],
   ![44, 1, 1], 0xfffffffffff,
   [!![-1,0,0; 0,-1,0; 0,0,-1],
    !![-1,0,1; 0,1,0; 0,0,1],
    !![-1,0,0; 0,1,0; 0,0,-1],
    !![-1,0,1; 0,-1,0; 0,0,1]], []⟩

private theorem check19 : grid19.check stage19.T = true := by decide +kernel

/- The discriminant grid for step 20. -/
def grid20 : MarkGrid :=
  ⟨!![4,0,0; 19,0,0; 8,0,0],
   !![48,57,20; 0,0,0; 0,0,0],
   ![76, 1, 1], 0x55557555555555d5555,
   [!![-1,0,0; 0,-1,0; 0,0,-1],
    !![-1,0,1; 0,-1,0; 0,0,1],
    !![-1,0,0; 0,1,0; 0,0,-1]], []⟩

private theorem check20 : grid20.check stage20.T = true := by decide +kernel

/- The discriminant grid for step 21. -/
def grid21 : MarkGrid :=
  ⟨!![1,0,0; 7,0,0; 24,0,0],
   !![15,1,22; 0,0,0; 0,0,0],
   ![26, 1, 1], 0x3ffffff,
   [!![-1,0,0; 0,-1,0; 0,0,-1],
    !![-1,0,-1; 0,1,0; 0,0,1]], []⟩

private theorem check21 : grid21.check stage21.T = true := by decide +kernel

/- The discriminant grid for step 22. -/
def grid22 : MarkGrid :=
  ⟨!![1,0,0; 43,0,0; 2,0,0],
   !![31,57,4; 0,0,0; 0,0,0],
   ![58, 1, 1], 0x3ffffffffffffff,
   [!![-1,0,0; 0,-1,0; 0,0,-1],
    !![-1,0,1; 0,1,0; 0,0,1]], []⟩

private theorem check22 : grid22.check stage22.T = true := by decide +kernel

/- The discriminant grid for step 23. -/
def grid23 : MarkGrid :=
  ⟨!![1,0,0; 11,0,0; 40,0,0],
   !![23,1,38; 0,0,0; 0,0,0],
   ![42, 1, 1], 0x9a5924d2c9,
   [!![-1,0,0; 0,-1,0; 0,0,-1],
    !![-1,0,-1; 0,1,0; 0,0,1]], []⟩

private theorem check23 : grid23.check stage23.T = true := by decide +kernel

/- The discriminant grid for step 24. -/
def grid24 : MarkGrid :=
  ⟨!![1,0,0; 55,0,0; 2,0,0],
   !![39,73,4; 0,0,0; 0,0,0],
   ![74, 1, 1], 0x3ffffffffffffffffff,
   [!![-1,0,0; 0,-1,0; 0,0,-1],
    !![-1,0,1; 0,1,0; 0,0,1]], []⟩

private theorem check24 : grid24.check stage24.T = true := by decide +kernel

/- The discriminant grid for step 25. -/
def grid25 : MarkGrid :=
  ⟨!![2,0,0; 7,0,0; 32,0,0],
   !![10,17,16; 0,0,0; 0,0,0],
   ![36, 1, 1], 0xfffffffff,
   [!![-1,0,-1; 0,-1,1; 0,0,1],
    !![-1,0,-1; 0,1,0; 0,0,1],
    !![-1,0,0; 0,1,-1; 0,0,-1],
    !![-1,0,0; 0,-1,0; 0,0,-1]], [1, 4]⟩

private theorem check25 : grid25.check stage25.T = true := by decide +kernel

/- The discriminant grid for step 26. -/
def grid26 : MarkGrid :=
  ⟨!![2,0,0; 53,0,0; 4,0,0],
   !![18,35,36; 0,0,0; 0,0,0],
   ![68, 1, 1], 0xfffffffffffffffff,
   [!![-1,0,0; 0,-1,0; 0,0,-1],
    !![-1,0,1; 0,1,0; 0,0,1],
    !![-1,0,0; 0,1,-1; 0,0,-1],
    !![-1,0,1; 0,-1,1; 0,0,1]], []⟩

private theorem check26 : grid26.check stage26.T = true := by decide +kernel

/- The discriminant grid for step 27. -/
def grid27 : MarkGrid :=
  ⟨!![4,0,0; 8,0,0; 7,0,0],
   !![4,8,21; 0,0,0; 0,0,0],
   ![28, 1, 1], 0xfffffff,
   [!![-1,0,0; 0,-1,0; 0,0,-1],
    !![-1,1,0; 0,1,0; 0,0,1],
    !![-1,0,0; 0,-1,0; 0,0,1],
    !![-1,1,0; 0,1,0; 0,0,-1]], []⟩

private theorem check27 : grid27.check stage27.T = true := by decide +kernel

/- The discriminant grid for step 28. -/
def grid28 : MarkGrid :=
  ⟨!![6,0,0; 12,0,0; 7,0,0],
   !![18,36,7; 0,0,0; 0,0,0],
   ![42, 1, 1], 0x3ffffffffff,
   [!![-1,0,0; 0,-1,0; 0,0,-1],
    !![-1,1,0; 0,1,0; 0,0,1],
    !![-1,0,0; 0,-1,0; 0,0,1],
    !![-1,1,0; 0,1,0; 0,0,-1]], []⟩

private theorem check28 : grid28.check stage28.T = true := by decide +kernel

/- The discriminant grid for step 29. -/
def grid29 : MarkGrid :=
  ⟨!![1,0,0; 2,0,0; 33,0,0],
   !![23,6,39; 0,0,0; 0,0,0],
   ![40, 1, 1], 0x1953119531,
   [!![-1,0,0; 0,-1,0; 0,0,-1],
    !![-1,1,0; 0,1,0; 0,0,1]], [1, 5]⟩

private theorem check29 : grid29.check stage29.T = true := by decide +kernel

/- The discriminant grid for step 30. -/
def grid30 : MarkGrid :=
  ⟨!![5,0,0; 3,0,0; 7,0,0],
   !![25,15,1; 0,0,0; 0,0,0],
   ![34, 1, 1], 0x3ffffffff,
   [!![-1,0,0; 0,-1,0; 0,0,-1],
    !![-1,1,1; 0,1,0; 0,0,1]], []⟩

private theorem check30 : grid30.check stage30.T = true := by decide +kernel

/- The discriminant grid for step 31. -/
def grid31 : MarkGrid :=
  ⟨!![5,0,0; 3,0,0; 7,0,0],
   !![15,9,1; 0,0,0; 0,0,0],
   ![20, 1, 1], 0xfffff,
   [!![-1,0,0; 0,-1,0; 0,0,-1],
    !![-1,1,1; 0,1,0; 0,0,1],
    !![-1,1,1; 0,0,1; 0,1,0],
    !![-1,0,0; 0,0,-1; 0,-1,0]], []⟩

private theorem check31 : grid31.check stage31.T = true := by decide +kernel

/- The discriminant grid for step 32. -/
def grid32 : MarkGrid :=
  ⟨!![2,0,0; 1,0,0; 3,0,0],
   !![4,7,1; 0,0,0; 0,0,0],
   ![10, 1, 1], 0x3ff,
   [!![-1,0,0; -1,1,0; 0,0,-1],
    !![-1,1,1; -1,0,1; 0,0,1]], []⟩

private theorem check32 : grid32.check stage32.T = true := by decide +kernel

/- The discriminant grid for step 33. -/
def grid33 : MarkGrid :=
  ⟨!![4,0,0; 1,0,0; 7,0,0],
   !![6,11,1; 0,0,0; 0,0,0],
   ![38, 1, 1], 0x3fffffffff,
   [!![-1,0,0; 0,-1,0; 0,0,-1],
    !![-1,1,1; 0,1,0; 0,0,1]], []⟩

private theorem check33 : grid33.check stage33.T = true := by decide +kernel

/- The discriminant grid for step 34. -/
def grid34 : MarkGrid :=
  ⟨!![3,0,0; 7,0,0; 1,0,0],
   !![21,1,7; 0,0,0; 0,0,0],
   ![24, 1, 1], 0xffffff,
   [!![-1,0,0; 0,-1,0; 0,0,-1],
    !![-1,1,-1; 0,1,0; 0,0,1],
    !![-1,0,0; 0,0,1; 0,1,0],
    !![-1,1,-1; 0,0,-1; 0,-1,0]], [1, 3]⟩

private theorem check34 : grid34.check stage34.T = true := by decide +kernel

/- Grids paired with their ternary stages. -/
def items : List (Stage × MarkGrid) :=
  [(stage0,grid0), (stage1,grid1), (stage2,grid2), (stage3,grid3),
   (stage4,grid4), (stage5,grid5), (stage6,grid6), (stage7,grid7),
   (stage8,grid8), (stage9,grid9), (stage10,grid10), (stage11,grid11),
   (stage12,grid12), (stage13,grid13), (stage14,grid14), (stage15,grid15),
   (stage16,grid16), (stage17,grid17), (stage18,grid18), (stage19,grid19),
   (stage20,grid20), (stage21,grid21), (stage22,grid22), (stage23,grid23),
   (stage24,grid24), (stage25,grid25), (stage26,grid26), (stage27,grid27),
   (stage28,grid28), (stage29,grid29), (stage30,grid30), (stage31,grid31),
   (stage32,grid32), (stage33,grid33), (stage34,grid34)]

/- Forgetting the grid recovers all the stages. -/
theorem items_stages : items.map Prod.fst = stages := rfl

/- Every grid in the list passes the check that the orbit lemma requires. -/
theorem items_checked {S : Stage} {G : MarkGrid} (h : (S, G) ∈ items) : G.check S.T = true := by
  simp only [items, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ |
    ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ |
    ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ |
    ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ |
    ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ |
    ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ |
    ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact check0
  · exact check1
  · exact check2
  · exact check3
  · exact check4
  · exact check5
  · exact check6
  · exact check7
  · exact check8
  · exact check9
  · exact check10
  · exact check11
  · exact check12
  · exact check13
  · exact check14
  · exact check15
  · exact check16
  · exact check17
  · exact check18
  · exact check19
  · exact check20
  · exact check21
  · exact check22
  · exact check23
  · exact check24
  · exact check25
  · exact check26
  · exact check27
  · exact check28
  · exact check29
  · exact check30
  · exact check31
  · exact check32
  · exact check33
  · exact check34

end NumberTheory.QuadraticForms.Internal.MarkGrid
