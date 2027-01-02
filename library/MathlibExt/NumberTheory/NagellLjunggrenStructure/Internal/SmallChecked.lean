/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.NagellLjunggrenStructure.Internal.SmallCertificate
import MathlibExt.NumberTheory.NagellLjunggrenStructure.Internal.SmallCheck7Part1
import MathlibExt.NumberTheory.NagellLjunggrenStructure.Internal.SmallCheck11Part1
import MathlibExt.NumberTheory.NagellLjunggrenStructure.Internal.SmallCheck13Part1
import MathlibExt.NumberTheory.NagellLjunggrenStructure.Internal.SmallCheck17Part1
import MathlibExt.NumberTheory.NagellLjunggrenStructure.Internal.SmallCheck17Part2
import MathlibExt.NumberTheory.NagellLjunggrenStructure.Internal.SmallCheck19Part1
import MathlibExt.NumberTheory.NagellLjunggrenStructure.Internal.SmallCheck19Part2
import MathlibExt.NumberTheory.NagellLjunggrenStructure.Internal.SmallCheck19Part3
import MathlibExt.NumberTheory.NagellLjunggrenStructure.Internal.SmallCheck23Part1
import MathlibExt.NumberTheory.NagellLjunggrenStructure.Internal.SmallCheck23Part2
import MathlibExt.NumberTheory.NagellLjunggrenStructure.Internal.SmallCheck23Part3
import MathlibExt.NumberTheory.NagellLjunggrenStructure.Internal.SmallCheck23Part4
import MathlibExt.NumberTheory.NagellLjunggrenStructure.Internal.SmallCheck23Part5

namespace MetaMathlibExt.NagellLjunggrenStructure.Internal.Small

private theorem cases_7 {l : ℕ} (hl : l.Prime) (hl5 : 5 ≤ l) (hne : l ≠ 7)
    (hd : ¬l ∣ 6) (hb : l < 18) : certified 7 l := by
  let S : List ℕ :=
    [5, 11, 13, 17]
  have table : ∀ i : Fin 18, i.val.Prime → 5 ≤ i.val → i.val ≠ 7 → ¬i.val ∣ 6 →
      i.val ∈ S := by decide +kernel
  have hm := table ⟨l, hb⟩ hl hl5 hne hd
  change l ∈ S at hm
  simp only [S, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | hm
  · exact check_7_5
  rcases hm with rfl | hm
  · exact check_7_11
  rcases hm with rfl | hm
  · exact check_7_13
  subst l
  exact check_7_17

private theorem cases_11 {l : ℕ} (hl : l.Prime) (hl5 : 5 ≤ l) (hne : l ≠ 11)
    (hd : ¬l ∣ 10) (hb : l < 40) : certified 11 l := by
  let S : List ℕ :=
    [7, 13, 17, 19, 23, 29, 31, 37]
  have table : ∀ i : Fin 40, i.val.Prime → 5 ≤ i.val → i.val ≠ 11 → ¬i.val ∣ 10 →
      i.val ∈ S := by decide +kernel
  have hm := table ⟨l, hb⟩ hl hl5 hne hd
  change l ∈ S at hm
  simp only [S, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | hm
  · exact check_11_7
  rcases hm with rfl | hm
  · exact check_11_13
  rcases hm with rfl | hm
  · exact check_11_17
  rcases hm with rfl | hm
  · exact check_11_19
  rcases hm with rfl | hm
  · exact check_11_23
  rcases hm with rfl | hm
  · exact check_11_29
  rcases hm with rfl | hm
  · exact check_11_31
  subst l
  exact check_11_37

private theorem cases_13 {l : ℕ} (hl : l.Prime) (hl5 : 5 ≤ l) (hne : l ≠ 13)
    (hd : ¬l ∣ 12) (hb : l < 48) : certified 13 l := by
  let S : List ℕ :=
    [5, 7, 11, 17, 19, 23, 29, 31, 37, 41, 43, 47]
  have table : ∀ i : Fin 48, i.val.Prime → 5 ≤ i.val → i.val ≠ 13 → ¬i.val ∣ 12 →
      i.val ∈ S := by decide +kernel
  have hm := table ⟨l, hb⟩ hl hl5 hne hd
  change l ∈ S at hm
  simp only [S, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | hm
  · exact check_13_5
  rcases hm with rfl | hm
  · exact check_13_7
  rcases hm with rfl | hm
  · exact check_13_11
  rcases hm with rfl | hm
  · exact check_13_17
  rcases hm with rfl | hm
  · exact check_13_19
  rcases hm with rfl | hm
  · exact check_13_23
  rcases hm with rfl | hm
  · exact check_13_29
  rcases hm with rfl | hm
  · exact check_13_31
  rcases hm with rfl | hm
  · exact check_13_37
  rcases hm with rfl | hm
  · exact check_13_41
  rcases hm with rfl | hm
  · exact check_13_43
  subst l
  exact check_13_47

private theorem cases_17 {l : ℕ} (hl : l.Prime) (hl5 : 5 ≤ l) (hne : l ≠ 17)
    (hd : ¬l ∣ 16) (hb : l < 64) : certified 17 l := by
  let S : List ℕ :=
    [5, 7, 11, 13, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61]
  have table : ∀ i : Fin 64, i.val.Prime → 5 ≤ i.val → i.val ≠ 17 → ¬i.val ∣ 16 →
      i.val ∈ S := by decide +kernel
  have hm := table ⟨l, hb⟩ hl hl5 hne hd
  change l ∈ S at hm
  simp only [S, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | hm
  · exact check_17_5
  rcases hm with rfl | hm
  · exact check_17_7
  rcases hm with rfl | hm
  · exact check_17_11
  rcases hm with rfl | hm
  · exact check_17_13
  rcases hm with rfl | hm
  · exact check_17_19
  rcases hm with rfl | hm
  · exact check_17_23
  rcases hm with rfl | hm
  · exact check_17_29
  rcases hm with rfl | hm
  · exact check_17_31
  rcases hm with rfl | hm
  · exact check_17_37
  rcases hm with rfl | hm
  · exact check_17_41
  rcases hm with rfl | hm
  · exact check_17_43
  rcases hm with rfl | hm
  · exact check_17_47
  rcases hm with rfl | hm
  · exact check_17_53
  rcases hm with rfl | hm
  · exact check_17_59
  subst l
  exact check_17_61

private theorem cases_19 {l : ℕ} (hl : l.Prime) (hl5 : 5 ≤ l) (hne : l ≠ 19)
    (hd : ¬l ∣ 18) (hb : l < 90) : certified 19 l := by
  let S : List ℕ :=
    [5, 7, 11, 13, 17, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89]
  have table : ∀ i : Fin 90, i.val.Prime → 5 ≤ i.val → i.val ≠ 19 → ¬i.val ∣ 18 →
      i.val ∈ S := by decide +kernel
  have hm := table ⟨l, hb⟩ hl hl5 hne hd
  change l ∈ S at hm
  simp only [S, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | hm
  · exact check_19_5
  rcases hm with rfl | hm
  · exact check_19_7
  rcases hm with rfl | hm
  · exact check_19_11
  rcases hm with rfl | hm
  · exact check_19_13
  rcases hm with rfl | hm
  · exact check_19_17
  rcases hm with rfl | hm
  · exact check_19_23
  rcases hm with rfl | hm
  · exact check_19_29
  rcases hm with rfl | hm
  · exact check_19_31
  rcases hm with rfl | hm
  · exact check_19_37
  rcases hm with rfl | hm
  · exact check_19_41
  rcases hm with rfl | hm
  · exact check_19_43
  rcases hm with rfl | hm
  · exact check_19_47
  rcases hm with rfl | hm
  · exact check_19_53
  rcases hm with rfl | hm
  · exact check_19_59
  rcases hm with rfl | hm
  · exact check_19_61
  rcases hm with rfl | hm
  · exact check_19_67
  rcases hm with rfl | hm
  · exact check_19_71
  rcases hm with rfl | hm
  · exact check_19_73
  rcases hm with rfl | hm
  · exact check_19_79
  rcases hm with rfl | hm
  · exact check_19_83
  subst l
  exact check_19_89

private theorem cases_23 {l : ℕ} (hl : l.Prime) (hl5 : 5 ≤ l) (hne : l ≠ 23)
    (hd : ¬l ∣ 22) (hb : l < 110) : certified 23 l := by
  let S : List ℕ :=
    [5, 7, 13, 17, 19, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89,
     97, 101, 103, 107, 109]
  have table : ∀ i : Fin 110, i.val.Prime → 5 ≤ i.val → i.val ≠ 23 → ¬i.val ∣ 22 →
      i.val ∈ S := by decide +kernel
  have hm := table ⟨l, hb⟩ hl hl5 hne hd
  change l ∈ S at hm
  simp only [S, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | hm
  · exact check_23_5
  rcases hm with rfl | hm
  · exact check_23_7
  rcases hm with rfl | hm
  · exact check_23_13
  rcases hm with rfl | hm
  · exact check_23_17
  rcases hm with rfl | hm
  · exact check_23_19
  rcases hm with rfl | hm
  · exact check_23_29
  rcases hm with rfl | hm
  · exact check_23_31
  rcases hm with rfl | hm
  · exact check_23_37
  rcases hm with rfl | hm
  · exact check_23_41
  rcases hm with rfl | hm
  · exact check_23_43
  rcases hm with rfl | hm
  · exact check_23_47
  rcases hm with rfl | hm
  · exact check_23_53
  rcases hm with rfl | hm
  · exact check_23_59
  rcases hm with rfl | hm
  · exact check_23_61
  rcases hm with rfl | hm
  · exact check_23_67
  rcases hm with rfl | hm
  · exact check_23_71
  rcases hm with rfl | hm
  · exact check_23_73
  rcases hm with rfl | hm
  · exact check_23_79
  rcases hm with rfl | hm
  · exact check_23_83
  rcases hm with rfl | hm
  · exact check_23_89
  rcases hm with rfl | hm
  · exact check_23_97
  rcases hm with rfl | hm
  · exact check_23_101
  rcases hm with rfl | hm
  · exact check_23_103
  rcases hm with rfl | hm
  · exact check_23_107
  subst l
  exact check_23_109

public theorem certificates {r l : ℕ} (hr : r ∈ [7, 11, 13, 17, 19, 23])
    (hl : l.Prime) (hl5 : 5 ≤ l) (hne : l ≠ r) (hd : ¬l ∣ r - 1)
    (hb : l < (r - 1) * ((r - 1 + 7) / 8 + 2)) : certified r l := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
  · exact cases_7 hl hl5 hne hd hb
  · exact cases_11 hl hl5 hne hd hb
  · exact cases_13 hl hl5 hne hd hb
  · exact cases_17 hl hl5 hne hd hb
  · exact cases_19 hl hl5 hne hd hb
  · exact cases_23 hl hl5 hne hd hb

end MetaMathlibExt.NagellLjunggrenStructure.Internal.Small
