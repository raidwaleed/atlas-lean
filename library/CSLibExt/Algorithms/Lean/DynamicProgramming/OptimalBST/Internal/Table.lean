/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module
import all CSLibExt.Algorithms.Lean.DynamicProgramming.OptimalBST.Internal.Construction

/-!
# Private optimal-BST interval-table invariant

Source: CLRS, fourth edition, Section 14.5, pages 400-407 and Figure 14.10.
The induction follows the actual ascending interval starts and lengths. Previously
saved shorter intervals justify each executed candidate and all meaningful saved
cost, weight, and root cells, including the empty intervals.
-/

set_option autoImplicit false
universe u
open Cslib.Algorithms.Lean
open Cslib.Algorithms.Lean.BinarySearchTree
open scoped BigOperators
namespace Cslib.Algorithms.Lean.OptimalBST
variable {R : Type u}

universe v

/-- Loop invariant for a fold over $0, 1, \dots, m - 1$ in increasing order. If $P_0$ holds of the
initial state, and for every $a < m$ each step at $a$ takes a state satisfying $P_a$ to one
satisfying $P_{a+1}$, then $P_m$ holds of the final state. -/
private theorem foldl_range'_invariant {β : Type v} {m : Nat}
    (step : β → {a : Nat // a ∈ List.range' 0 m} → β) (P : Nat → β → Prop)
    (hStep : ∀ state item, P item.val state → P (item.val + 1) (step state item))
    (initial : β) (hInitial : P 0 initial) :
    P m ((List.range' 0 m).attach.foldl step initial) := by
  simpa using Array.foldl_induction (as := (List.range' 0 m).attach.toArray) P hInitial
    (f := step) fun i state h => by simpa using hStep state ⟨i, by simpa using i.isLt⟩ h

private theorem settled_write [AddCommMonoid R] [LinearOrder R]
    {n : Nat} (p : Vector R n) (q : Vector R (n + 1))
    (e w : Vector (Vector R (n + 1)) (n + 1))
    (root : Vector (Vector (Option (Fin n)) n) n)
    (a length : Nat) (hLength : 0 < length) (hEnd : a + length ≤ n)
    (hSettled : Settled p q e w root length a) :
    let b := a + length
    let savedWeight := w[a][b - 1] + p[b - 1] + q[b]
    let cost (r : Fin n) :=
      e[a][r.val] + e[r.val + 1][b] + savedWeight
    let firstRoot : Fin n := ⟨a, by omega⟩
    let chosen := scanPrefix cost firstRoot (length - 1)
      (by dsimp [firstRoot]; omega)
    Settled p q
      (e.set a (e[a].set b (cost chosen)))
      (w.set a (w[a].set b savedWeight))
      (root.set a (root[a].set (b - 1) (some chosen)))
      length (a + 1) := by
  dsimp only
  let b := a + length
  let savedWeight := w[a][b - 1] + p[b - 1] + q[b]
  let cost (r : Fin n) :=
    e[a][r.val] + e[r.val + 1][b] + savedWeight
  let firstRoot : Fin n := ⟨a, by omega⟩
  let chosen := scanPrefix cost firstRoot (length - 1)
    (by dsimp [firstRoot]; omega)
  let aFin : Fin n := ⟨a, by omega⟩
  let bFin : Fin (n + 1) := ⟨b, by omega⟩
  have hOldWeight :
      w[a][b - 1] = intervalMass p q a (b - 1) := by
    exact hSettled.2.1 aFin.castSucc
      (⟨b - 1, by omega⟩ : Fin (n + 1))
      (by dsimp [aFin, b]; omega)
      (Or.inl (by dsimp [aFin, b]; omega))
  have hWeight : savedWeight = intervalMass p q a b := by
    dsimp [savedWeight]
    rw [hOldWeight]
    exact (intervalMass_step p q a b (by dsimp [b]; omega)
      (by dsimp [b]; omega)).symm
  have hCurrent :
      CellSpec p q
        (e.set a (e[a].set b (cost chosen)))
        (root.set a (root[a].set (b - 1) (some chosen)))
        aFin bFin (by dsimp [aFin, bFin, b]; omega) := by
    simpa [cost, chosen, firstRoot, aFin, bFin, b, hWeight] using
      (cell_selected_spec p q e root aFin bFin
        (by dsimp [aFin, bFin, b]; omega))
  refine ⟨?_, ?_, ?_⟩
  · intro i
    exact (cell_frame_shorter e aFin.castSucc bFin i i (cost chosen)
      (by dsimp [aFin, bFin, b]; omega)).trans (hSettled.1 i)
  · intro i j hij hProcessed
    by_cases hCell : i.val = a ∧ j.val = b
    · rcases hCell with ⟨hi, hj⟩
      have hi' : i = aFin.castSucc := Fin.ext hi
      have hj' : j = bFin := Fin.ext hj
      subst i
      subst j
      simpa [aFin, bFin, b] using hWeight
    · have hOld :
          j.val - i.val < length ∨
            j.val - i.val = length ∧ i.val < a := by
        rcases hProcessed with hShort | ⟨hWidth, hStart⟩
        · exact Or.inl hShort
        · refine Or.inr ⟨hWidth, ?_⟩
          by_contra hNot
          have hi : i.val = a := by omega
          have hj : j.val = b := by dsimp [b]; omega
          exact hCell ⟨hi, hj⟩
      have hFrame :
          (w.set a (w[a].set b savedWeight))[i.val][j.val] =
            w[i.val][j.val] := by
        rcases hOld with hShort | hEarlier
        · exact cell_frame_shorter w aFin.castSucc bFin i j savedWeight
            (by simpa [aFin, bFin, b] using hShort)
        · exact cell_frame_other_start w aFin.castSucc bFin i j savedWeight
            (by
              intro hi
              have hiVal := congrArg Fin.val hi
              dsimp [aFin] at hiVal
              omega)
      rw [hFrame]
      exact hSettled.2.1 i j hij hOld
  · intro i j hij hProcessed
    by_cases hCell : i.val = a ∧ j.val = b
    · rcases hCell with ⟨hi, hj⟩
      have hi' : i = aFin := Fin.ext hi
      have hj' : j = bFin := Fin.ext hj
      subst i
      subst j
      exact hCurrent
    · have hOld :
          j.val - i.val < length ∨
            j.val - i.val = length ∧ i.val < a := by
        rcases hProcessed with hShort | ⟨hWidth, hStart⟩
        · exact Or.inl hShort
        · refine Or.inr ⟨hWidth, ?_⟩
          by_contra hNot
          have hi : i.val = a := by omega
          have hj : j.val = b := by dsimp [b]; omega
          exact hCell ⟨hi, hj⟩
      have hPrior :
          j.val - i.val < bFin.val - aFin.val ∨ i ≠ aFin := by
        rcases hOld with hShort | hEarlier
        · exact Or.inl (by simpa [aFin, bFin, b] using hShort)
        · exact Or.inr (by
            intro hi
            have hiVal := congrArg Fin.val hi
            dsimp [aFin] at hiVal
            omega)
      exact cellSpec_prior p q e root aFin i bFin j
        (by dsimp [aFin, bFin, b]; omega) hij (cost chosen) chosen
        (by
          rcases hProcessed with hShort | hSame
          · dsimp [aFin, bFin, b]
            omega
          · dsimp [aFin, bFin, b]
            omega)
        hPrior (hSettled.2.2 i j hij hOld)

private theorem execute_settled [AddCommMonoid R] [LinearOrder R]
    [IsOrderedAddMonoid R] {n : Nat} (p : Vector R n)
    (q : Vector R (n + 1)) :
    let actual := execute p q
    Settled p q actual.1 actual.2.1 actual.2.2.1 (n + 1) 0 := by
  have hDiagonals := diagonal_prefix q
    (Vector.replicate (n + 1) (Vector.replicate (n + 1) (0 : R)))
    (Vector.replicate (n + 1) (Vector.replicate (n + 1) (0 : R))) (n + 1) le_rfl
  simp only [execute, Std.Legacy.Range.forIn'_eq_forIn'_range', Std.Legacy.Range.size,
    Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one, yield_if,
    List.forIn'_pure_yield_eq_foldl, pure_bind, Id.run_pure] at hDiagonals ⊢
  -- Outer loop: before the pass at offset `d`, all intervals of length at most `d` are settled.
  refine foldl_range'_invariant (β := _ × _ × _ × Nat) _
    (fun lengthOffset state =>
      Settled p q state.1 state.2.1 state.2.2.1 (lengthOffset + 1) 0) ?_ _
    (settled_of_diagonals p q _ _ _ (fun i => by simpa using hDiagonals.1 i i)
      (fun i => by simpa using hDiagonals.2 i i))
  intro state lengthOffset hState
  have hLength := List.mem_range'.mp lengthOffset.property
  -- Inner loop: before start `a`, the shorter intervals and the intervals of this length that
  -- start before `a` are settled.
  refine settled_next_length p q _ _ _ (lengthOffset.val + 1)
    (foldl_range'_invariant (β := _ × _ × _ × Nat) _
      (fun a state => Settled p q state.1 state.2.1 state.2.2.1 (lengthOffset.val + 1) a)
      ?_ _ hState)
  intro state a hState
  have hStart := List.mem_range'.mp a.property
  have hWrite := interval_write p q state.1 state.2.1 state.2.2.1
    a.val (lengthOffset.val + 1) (by omega) (by omega) state.2.2.2
  have hPreserved := settled_write p q state.1 state.2.1 state.2.2.1
    a.val (lengthOffset.val + 1) (by omega) (by omega) hState
  simp only [Std.Legacy.Range.forIn'_eq_forIn'_range', Std.Legacy.Range.size,
    Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one, yield_if,
    List.forIn'_pure_yield_eq_foldl, pure_bind, Id.run_pure] at hWrite
  rw [hWrite]
  exact hPreserved

private theorem execute_table_complete [AddCommMonoid R] [LinearOrder R]
    [IsOrderedAddMonoid R] {n : Nat} (p : Vector R n)
    (q : Vector R (n + 1)) :
  let actual := execute p q
  (∀ i : Fin (n + 1), actual.1[i.val][i.val] = q[i.val]) ∧
    (∀ a b : Fin (n + 1), a.val ≤ b.val →
      actual.2.1[a.val][b.val] = intervalMass p q a.val b.val) ∧
    (∀ (a : Fin n) (b : Fin (n + 1)) (hab : a.val < b.val),
      CellSpec p q actual.1 actual.2.2.1 a b hab) := by
  let actual := execute p q
  have hSettled :
      Settled p q actual.1 actual.2.1 actual.2.2.1 (n + 1) 0 := by
    simpa [actual] using execute_settled p q
  refine ⟨hSettled.1, ?_, ?_⟩
  · intro a b hab
    exact hSettled.2.1 a b hab (Or.inl (by omega))
  · intro a b hab
    exact hSettled.2.2 a b hab (Or.inl (by omega))

end Cslib.Algorithms.Lean.OptimalBST
