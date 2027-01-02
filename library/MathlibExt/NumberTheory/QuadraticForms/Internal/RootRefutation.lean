/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.QuadraticForms.Internal.TileCheck

/-!
# Finite refutations by successive root selections

A schedule may use any subset of the slots of the proposed rule, in any order.
It also gives the size of the first bit index, which fixes that of the second, and
a number of passes for each slot. No assumption about convergence or
exhaustiveness of the pruning strategy is needed.
-/

@[expose] public section

namespace NumberTheory.QuadraticForms.Internal.Neighbour

/- The filter modulus, and a list of signed slots with their deletion pass counts.
The head of the list is the last slot to be added. -/
structure Schedule where
  /- Number of bits for the first index. -/
  size : ℕ
  /- Signed primes paired with pass counts. -/
  slots : List (ℤ × ℕ)

namespace Schedule

/- Recursively add slots, eliminating impossible tuples after each addition. -/
def run (L : NetData) (n : ℕ) : List (ℤ × ℕ) → List Tile
  | [] => Tile.start L.diagram
  | (s,fuel) :: rest =>
    let old := run L n rest
    let next := Tile.grow L.diagram L.channels n old s
    Tile.prune L.diagram L.channels n fuel next

/- A schedule refutes a missed return if it uses only permitted slots and ends empty. -/
def check (L : NetData) (r : List ℤ) (S : Schedule) : Bool :=
  S.slots.all (fun v => r.contains v.1) && (run L S.size S.slots).isEmpty

private theorem run_contains {X : TestCase} (hx : X.stuck) {L : NetData}
    (hd : X.D = L.diagram) (hc : X.transitions L.channels) (n : ℕ)
    (ss : List (ℤ × ℕ)) (hr : X.valid (ss.map Prod.fst)) :
    X.contains (ss.map Prod.fst) (run L n ss) := by
  induction ss with
  | nil => rw [run, ← hd]; exact TestCase.initial hx
  | cons a ss ih =>
    obtain ⟨s, fuel⟩ := a
    rw [List.map_cons] at hr ⊢
    have htail : X.valid (ss.map Prod.fst) := fun q hq => hr q (List.mem_cons_of_mem _ hq)
    have hg := (ih htail).grow hx hc htail (hr s List.mem_cons_self) n
    rw [run, ← hd]
    exact hg.prune hx hc hr n fuel

/- Suppose that the diagram is that of `A.T`, that all its channels are checked, that the mark is
unique and that the slots of a rule are available and pass. Then a verified schedule turns a point
in transit at any vertex into a marked point on the target. -/
theorem returns {L : NetData} {A : Extension} (ha : A.T = L.diagram.entry.stage.T)
    {m : ℕ} {w : ℤ} {r : List ℤ} (hu : A.uniqueMark w)
    (hav : ∀ s ∈ r, L.diagram.available s.natAbs)
    (hq : ∀ s ∈ r, TestCase.accepts s (A.residual m w))
    (hc : L.channels.all (fun H => H.check L.diagram) = true)
    {S : Schedule} (hs : S.check L r = true) {i : ℕ} {z : Fin 3 → ℤ}
    (hz : Transit A m w (L.diagram.form i) z) : A.marked m w := by
  by_contra hno
  let X : TestCase := ⟨L.diagram, A, m, w⟩
  have hx : X.stuck := ⟨ha, hu, hno⟩
  simp only [check, Bool.and_eq_true, List.isEmpty_iff] at hs
  have hv : X.valid (S.slots.map Prod.fst) := by
    intro s h
    obtain ⟨v, hm, rfl⟩ := List.mem_map.mp h
    have hs' := List.contains_iff_mem.mp (List.all_eq_true.mp hs.1 v hm)
    exact ⟨hav _ hs', hq _ hs'⟩
  have ht : X.transitions L.channels := List.all_eq_true.mp hc
  have hb := run_contains hx (L := L) rfl ht S.size S.slots hv
  obtain ⟨vs, hvs⟩ := TestCase.choose hx (i := i) (z := z) hz hv
  have hmem := hb i z hz vs hvs
  rw [hs.2] at hmem
  exact (List.not_mem_nil hmem).elim

/- Match a list of refutations to the signed-prime rules, in their declared order. -/
def verified (L : NetData) : List (List ℤ) → List Schedule → Bool
  | [], _ => true
  | _, [] => false
  | r :: rs, s :: ss => s.check L r && verified L rs ss

/- Membership in a verified list comes with a passing refutation. -/
theorem of_verified {L : NetData} {rs : List (List ℤ)} {ss : List Schedule}
    (h : verified L rs ss = true) {r : List ℤ} (hr : r ∈ rs) :
    ∃ s : Schedule, s.check L r = true := by
  induction rs generalizing ss with
  | nil => exact (List.not_mem_nil hr).elim
  | cons a rs ih =>
    cases ss with
    | nil => simp [verified] at h
    | cons s ss =>
      rw [verified, Bool.and_eq_true] at h
      rcases List.mem_cons.mp hr with rfl | hh
      · exact ⟨s, h.1⟩
      · exact ih h.2 hh

end Schedule

end NumberTheory.QuadraticForms.Internal.Neighbour
