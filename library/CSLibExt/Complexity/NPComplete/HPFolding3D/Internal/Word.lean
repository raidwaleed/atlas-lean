/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.HPFolding.Strips
public import CSLibExt.Complexity.NPComplete.HPFolding3D.Internal.Contacts
import Mathlib.Tactic

/-!
# The string of a packing problem

A bead is a hydrophobic residue between two polar ones. The string consists of blocks of beads with
polar stretches between the blocks, and it ends with a long stretch of hydrophobic residues. It has
`m ^ 3` hydrophobic residues in all, and the bound on the contacts is chosen so that a folding
reaches it exactly when these residues fill a cube of side `m`.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.HPFolding3D.Internal

open HPFolding StatMech.Lattice Finset
open HPFolding.Strips (bonds)

/- `n` beads. -/
def beads : ℕ → List Bool
  | 0 => []
  | n + 1 => false :: true :: false :: beads n

/- A packing problem, given as for the square lattice: the numbers `items` are to be divided among
`p` bins with the sum `target` each. -/
abbrev Data := HPFolding.Strips.Data

/- The conditions under which the string answers the packing problem. -/
structure Valid (d : Data) : Prop where
  bins : 0 < d.p
  pos : ∀ a ∈ d.items, 0 < a
  target_pos : 0 < d.target
  total : d.items.sum = d.p * d.target

namespace Data

variable (d : Data)

/- A number larger than the distance to the cube of every plane that a polar loop uses. -/
def depth := d.p + d.items.length + 8

/- The number of beads for one unit of an item. -/
def scale := 2 * d.depth + 4

/- The number of sites between the corners of an edge of the cube. -/
def inner := 2 * (d.p + 1) + d.scale * d.items.sum

/- The side of the cube. -/
def side := d.inner + 2

/- The length of the polar stretch after an item. -/
def far := 2 * d.depth + 4 * d.side

/- The length of the polar stretches before the first and after the last separator. -/
def entry := 2 * d.depth + d.inner

/- The length of the polar stretch between two separators. -/
def gap := 2 * d.depth + d.scale * d.target - 2

/- The length of the last stretch of hydrophobic residues. -/
def solid := (d.side + 4) * d.inner ^ 2

/- The blocks: the items, a first long run, `p + 1` separators and two more long runs. Each block is
given by its number of beads and by the length of the polar stretch after it. -/
def blocks : List (ℕ × ℕ) :=
  d.items.map (fun a => (d.scale * a, d.far)) ++ (3 * d.inner + 2, d.entry) ::
    (List.replicate d.p (2, d.gap) ++
      [(2, d.entry), (3 * d.inner + 2, d.inner), (5 * d.inner + 4, 1)])

/- The word of a list of blocks. -/
def word (l : List (ℕ × ℕ)) : List Bool :=
  l.flatMap fun b => beads b.1 ++ List.replicate b.2 false

/- The string. -/
def chain : List Bool := word d.blocks ++ List.replicate d.solid true

/- The string with the number of contacts of its foldings whose hydrophobic residues fill a cube. -/
def problem : HPFoldingInstance :=
  (d.chain, 2 * d.inner ^ 3 + 9 * d.inner ^ 2 + 24 * d.inner + 13)

end Data

/- The sites `F 0, F 1, …` are a folding of `w`, and its sites in the cube of side `m` at the origin
are those of the hydrophobic residues. -/
structure Traces (m : ℕ) (w : List Bool) (F : ℕ → Site 3) : Prop where
  step : ∀ i, i + 1 < w.length → (hypercubicLattice 3).Adj (F i) (F (i + 1))
  inj : ∀ i j, i < w.length → j < w.length → F i = F j → i = j
  colour : ∀ i, i < w.length → (w.getD i false = true ↔ InCube 0 m (F i))

theorem length_beads (n : ℕ) : (beads n).length = 3 * n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [beads, List.length_cons, ih]; omega

private theorem count_beads (n : ℕ) : (beads n).count true = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [beads, ih]

private theorem count_word (l : List (ℕ × ℕ)) :
    (Data.word l).count true = (l.map Prod.fst).sum := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    rw [Data.word, List.flatMap_cons, List.count_append, List.count_append, count_beads,
      List.count_replicate, ← Data.word, ih]
    simp

private theorem bonds_cons (a : Bool) (l : List Bool) :
    bonds (a :: l) = (if a = true ∧ l.getD 0 false = true then 1 else 0) + bonds l := by
  rw [bonds, bonds, card_filter, card_filter, List.length_cons, sum_range_succ', add_comm]
  simp only [List.getD_cons_zero, List.getD_cons_succ]

private theorem bonds_polar (l : List Bool) : bonds (false :: l) = bonds l := by
  simp [bonds_cons]

private theorem bonds_beads (n : ℕ) (l : List Bool) : bonds (beads n ++ l) = bonds l := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [beads, List.cons_append, List.cons_append, List.cons_append, bonds_polar, bonds_cons,
      bonds_polar, ih]
    simp

private theorem bonds_stretch (n : ℕ) (l : List Bool) :
    bonds (List.replicate n false ++ l) = bonds l := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ, List.cons_append, bonds_polar, ih]

private theorem bonds_word (l : List (ℕ × ℕ)) (r : List Bool) :
    bonds (Data.word l ++ r) = bonds r := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    rw [Data.word, List.flatMap_cons, List.append_assoc, List.append_assoc, bonds_beads,
      bonds_stretch, ← Data.word, ih]

private theorem bonds_solid (n : ℕ) : bonds (List.replicate (n + 1) true) = n := by
  induction n with
  | zero => simp [bonds]
  | succ n ih => rw [List.replicate_succ, bonds_cons, ih]; simp [add_comm]

theorem inner_pos (d : Data) : 2 ≤ d.inner := by unfold Data.inner; omega

/- There is a folding with the required number of contacts exactly when there is one whose
hydrophobic residues fill a cube. The cube can be moved to the origin. -/
theorem feasible_iff_traces (d : Data) :
    HPFoldingFeasible 3 d.problem ↔ ∃ F, Traces d.side d.chain F := by
  have hn := inner_pos d
  have hs : 1 ≤ d.solid := by
    unfold Data.solid
    have : 1 ≤ d.inner ^ 2 := Nat.one_le_pow _ _ (by omega)
    nlinarith
  have hcount : (univ.filter fun i => d.chain.get i = true).card = d.side ^ 3 := by
    have h (l : List Bool) : (univ.filter fun i => l.get i = true).card = l.count true := by
      rw [card_filter]
      induction l with
      | nil => simp
      | cons a l ih =>
        have ht (i : Fin l.length) : (a :: l).get i.succ = l.get i := rfl
        change (∑ i : Fin (l.length + 1), if (a :: l).get i = true then 1 else 0) = _
        rw [Fin.sum_univ_succ]
        simp only [ht, ih, List.get_cons_zero]
        cases a <;> simp [add_comm]
    rw [h, Data.chain, List.count_append, count_word, Data.blocks]
    have e : (d.items.map fun a => d.scale * a).sum = d.scale * d.items.sum := by
      simpa using List.sum_map_mul_left (l := d.items) (f := id) (r := d.scale)
    simp only [List.map_append, List.map_map, List.map_cons, List.map_nil, List.map_replicate,
      List.sum_append, List.sum_cons, List.sum_nil, List.sum_replicate, List.count_replicate,
      Function.comp_def, e, smul_eq_mul, beq_self_eq_true, ite_true]
    unfold Data.solid Data.side
    nlinarith [show d.inner = 2 * (d.p + 1) + d.scale * d.items.sum from rfl]
  have hbonds : bonds d.chain = d.solid - 1 := by
    rw [Data.chain, bonds_word, ← bonds_solid (d.solid - 1), Nat.sub_add_cancel hs]
  have hk : d.problem.2 + bonds d.chain + 3 * d.side ^ 2 = 3 * d.side ^ 3 := by
    rw [hbonds]
    have : d.solid + 12 * d.inner + 8 = d.side ^ 3 := by unfold Data.solid Data.side; ring
    have h2 : d.problem.2 + 3 * d.side ^ 2 + d.solid = 3 * d.side ^ 3 + 1 := by
      unfold Data.problem Data.solid Data.side
      ring
    omega
  constructor
  · intro h
    obtain ⟨f, hf, hc⟩ : ∃ f : Fin d.chain.length → Site 3, IsFolding 3 d.chain f ∧
      d.problem.2 ≤ (contacts 3 d.chain f).card := h
    obtain ⟨o, ho⟩ := (le_contacts_iff hf hcount hk).mp hc
    let F (i : ℕ) : Site 3 := if h : i < d.chain.length then f ⟨i, h⟩ - o else 0
    have hF (i) (hi : i < d.chain.length) : F i = f ⟨i, hi⟩ - o := by simp [F, hi]
    refine ⟨F, fun i hi => ?_, fun i j hi hj h => ?_, fun i hi => ?_⟩
    · rw [hF _ hi, hF i (by omega), hypercubicLattice_adj]
      have := hf.2 ⟨i, by omega⟩ ⟨i + 1, hi⟩ rfl
      rw [hypercubicLattice_adj] at this
      simpa using this
    · rw [hF _ hi, hF _ hj] at h
      exact congrArg Fin.val (hf.1 (sub_left_injective h))
    · rw [hF _ hi, List.getD_eq_getElem _ _ hi]
      refine (ho ⟨i, hi⟩).trans (forall_congr' fun a => ?_)
      simp only [Pi.sub_apply, Pi.zero_apply]
      omega
  · rintro ⟨F, hF⟩
    have hf : IsFolding 3 d.chain fun i => F i := by
      refine ⟨fun i j h => Fin.ext (hF.inj _ _ i.2 j.2 h), fun i j h => ?_⟩
      dsimp only
      rw [h]
      exact hF.step _ (h ▸ j.2)
    refine ⟨fun i : Fin d.chain.length => F i, hf,
      (le_contacts_iff hf hcount hk).mpr ⟨0, fun i => ?_⟩⟩
    rw [← hF.colour _ i.2, List.getD_eq_getElem _ _ i.2]
    rfl

end MetaMathlibExt.Complexity.NPComplete.HPFolding3D.Internal
