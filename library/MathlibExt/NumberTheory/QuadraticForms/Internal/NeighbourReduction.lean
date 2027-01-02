/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.QuadraticForms.Internal.ShortRowsLocal
public import MathlibExt.NumberTheory.QuadraticForms.Internal.DischargeRules

/-!
# Separating the stages with a nontrivial neighbour test

On a stage with just one receiving form, there is no change of lattice to verify after
local lifting. These are the stages with the empty test among their rules. The other
fourteen need a square factor from the direct list, a nonempty signed-prime test or a
move at two.
-/

@[expose] public section

namespace NumberTheory.QuadraticForms.Internal.Sieve

open LocalBlock ShortData

def withNeighbours : List LocalBlock :=
  [block5, block12, block13, block14, block15, block16, block20,
   block22, block24, block26, block27, block28, block30, block33]

private theorem alternative {B : LocalBlock} (hb : B ∈ blocks) :
    (∃ D : ShortData, D.check B 0 B.keys.count = true) ∨ B ∈ withNeighbours := by
  simp only [blocks, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl
  · exact Or.inl ⟨data0, checked0⟩
  · exact Or.inl ⟨data1, checked1⟩
  · exact Or.inl ⟨data2, checked2⟩
  · exact Or.inl ⟨data3, checked3⟩
  · exact Or.inl ⟨data4, checked4⟩
  · right
    unfold withNeighbours
    exact List.mem_cons_self
  · exact Or.inl ⟨data6, checked6⟩
  · exact Or.inl ⟨data7, checked7⟩
  · exact Or.inl ⟨data8, checked8⟩
  · exact Or.inl ⟨data9, checked9⟩
  · exact Or.inl ⟨data10, checked10⟩
  · exact Or.inl ⟨data11, checked11⟩
  · right
    unfold withNeighbours
    iterate 1 apply List.mem_cons_of_mem
    exact List.mem_cons_self
  · right
    unfold withNeighbours
    iterate 2 apply List.mem_cons_of_mem
    exact List.mem_cons_self
  · right
    unfold withNeighbours
    iterate 3 apply List.mem_cons_of_mem
    exact List.mem_cons_self
  · right
    unfold withNeighbours
    iterate 4 apply List.mem_cons_of_mem
    exact List.mem_cons_self
  · right
    unfold withNeighbours
    iterate 5 apply List.mem_cons_of_mem
    exact List.mem_cons_self
  · exact Or.inl ⟨data17, checked17⟩
  · exact Or.inl ⟨data18, checked18⟩
  · exact Or.inl ⟨data19, checked19⟩
  · right
    unfold withNeighbours
    iterate 6 apply List.mem_cons_of_mem
    exact List.mem_cons_self
  · exact Or.inl ⟨data21, checked21⟩
  · right
    unfold withNeighbours
    iterate 7 apply List.mem_cons_of_mem
    exact List.mem_cons_self
  · exact Or.inl ⟨data23, checked23⟩
  · right
    unfold withNeighbours
    iterate 8 apply List.mem_cons_of_mem
    exact List.mem_cons_self
  · exact Or.inl ⟨data25, checked25⟩
  · right
    unfold withNeighbours
    iterate 9 apply List.mem_cons_of_mem
    exact List.mem_cons_self
  · right
    unfold withNeighbours
    iterate 10 apply List.mem_cons_of_mem
    exact List.mem_cons_self
  · right
    unfold withNeighbours
    iterate 11 apply List.mem_cons_of_mem
    exact List.mem_cons_self
  · exact Or.inl ⟨data29, checked29⟩
  · right
    unfold withNeighbours
    iterate 12 apply List.mem_cons_of_mem
    exact List.mem_cons_self
  · exact Or.inl ⟨data31, checked31⟩
  · exact Or.inl ⟨data32, checked32⟩
  · right
    unfold withNeighbours
    iterate 13 apply List.mem_cons_of_mem
    exact List.mem_cons_self
  · exact Or.inl ⟨data34, checked34⟩

private theorem singleton {B : LocalBlock} (hb : B ∈ blocks) (ho : B ∉ withNeighbours) :
    ∃ e ∈ Receiver.entries, e.stage = B.keys.stage ∧ e.others = [] := by
  have hf : blocks.filter (fun b => !(b.keys.stage.rules.contains [])) = withNeighbours := rfl
  have hempty : B.keys.stage.rules.contains [] = true := by
    cases h : B.keys.stage.rules.contains [] with
    | true => rfl
    | false =>
      exfalso
      apply ho
      rw [← hf]
      refine List.mem_filter.mpr ⟨hb, ?_⟩
      simp only [h, Bool.not_false]
  have hstage : B.keys.stage ∈ stages := by
    rw [← Keys.tables_stages, ← blocks_keys, List.map_map]
    exact List.mem_map.mpr ⟨B, hb, rfl⟩
  rw [← Receiver.entries_stages] at hstage
  obtain ⟨e, he, hs⟩ := List.mem_map.mp hstage
  have hall : Receiver.entries.all (fun E =>
      !(E.stage.rules.contains []) || E.others.isEmpty) = true := by decide +kernel
  have h := List.all_eq_true.mp hall e he
  rw [hs, hempty, Bool.not_true, Bool.false_or, List.isEmpty_iff] at h
  exact ⟨e, he, hs, h⟩

theorem reduce_to_neighbours
    (other : ∀ B ∈ withNeighbours, B.keys.stage.T.PosDef → ∀ i < B.keys.count, ∀ m : ℕ,
      Squarefree m → m ∉ exceptions → (B.keys.row i).represents m)
    {K : Keys} (hk : K ∈ Keys.tables) (ht : K.stage.T.PosDef) {i : ℕ} (hi : i < K.count)
    {m : ℕ} (hf : Squarefree m) (hc : m ∉ exceptions) : (K.row i).represents m := by
  rw [← blocks_keys] at hk
  obtain ⟨B, hb, rfl⟩ := List.mem_map.mp hk
  by_cases ho : B ∈ withNeighbours
  · exact other B ho ht i hi m hf hc
  obtain ⟨D, hd⟩ := (alternative hb).resolve_right ho
  have h := ShortData.sound hb hd (Nat.zero_le i) (by simpa only [zero_add] using hi) hf hc
  obtain ⟨e, he, hs, hnil⟩ := singleton hb ho
  have hev := (LocalBlock.basic_sound (LocalBlock.valid_of_mem hb).1
    (A := B.keys.row i) rfl).2.2.1
  rw [← hs] at h
  exact Neighbour.singleton_represents (Receiver.entries_checked he) hnil
    (congrArg Stage.T hs.symm) ht hev h

end NumberTheory.QuadraticForms.Internal.Sieve
