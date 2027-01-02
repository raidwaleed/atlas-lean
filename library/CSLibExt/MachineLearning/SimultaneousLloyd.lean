/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.KMeans

/-!
# A simultaneous two-label Lloyd update

The points are real and the labels are `Fin 2`. Unlike `KMeans.centers`, this update keeps
the old center of an empty cluster. The two centers may coincide.
-/

@[expose] public section

open Cslib.MachineLearning.KMeans

namespace SimultaneousLloyd

variable {I : Type*} [Fintype I]

/-- One round for real points $x_i$ indexed by a finite set $I$, an assignment $a$ to
labels $0,1$, and centers $c$. Return the new assignment and centers, in that order.
For each label take the mean of its old members' points, retaining its old center if
there are no members. Using these two updated centers, assign each point to the closer
one in absolute distance, choosing $1-a(i)$ when the distances agree. All decisions use
the assignment at the start of the round. If $I$ is empty the state is unchanged. -/
noncomputable def step (x : I → ℝ) (a : I → Fin 2) (c : Fin 2 → ℝ) :
    (I → Fin 2) × (Fin 2 → ℝ) :=
  let c' := fun j =>
    let s := Finset.univ.filter (fun i => a i = j)
    if s.Nonempty then centroid x s else c j
  let d := fun i j => |x i - c' j|
  (fun i => if d i 0 < d i 1 then 0 else if d i 1 < d i 0 then 1 else 1 - a i, c')

/-- For any finite family of real points with two labels, `step` assigns every point to a
nearest updated center. At equal distances its new label is the opposite of its old one,
even for coincident centers. Each occupied label gets the arithmetic mean of its old points;
each unoccupied label keeps its own center. With no points the entire state is unchanged. -/
theorem step_nearest_and_ties (x : I → ℝ) (a : I → Fin 2) (c : Fin 2 → ℝ) :
    let r := step x a c
    let d := fun i j => |x i - r.2 j|
    Nearest x r.2 r.1 ∧
      (∀ i, d i 0 = d i 1 → r.1 i = 1 - a i) ∧
      (∀ j, let s := Finset.univ.filter (fun i => a i = j)
        s.Nonempty → r.2 j = (∑ i ∈ s, x i) / s.card) ∧
      (∀ j, (∀ i, a i ≠ j) → r.2 j = c j) ∧
      (IsEmpty I → r = (a, c)) := by
  intro r d
  have rule (i : I) : r.1 i =
      if d i 0 < d i 1 then 0 else if d i 1 < d i 0 then 1 else 1 - a i := rfl
  have keep (j : Fin 2) (hj : ∀ i, a i ≠ j) : r.2 j = c j := by
    have he : (Finset.univ.filter fun i => a i = j) = ∅ :=
      Finset.filter_false_of_mem fun i _ => hj i
    simp [r, step, he]
  refine ⟨?_, ?_, ?_, keep, ?_⟩
  · intro i
    simp only [Real.norm_eq_abs]
    change ∀ j, d i (r.1 i) ≤ d i j
    rw [Fin.forall_fin_two, rule i]
    split_ifs with h₀ h₁
    · exact ⟨le_rfl, h₀.le⟩
    · exact ⟨h₁.le, le_rfl⟩
    · have he : ∀ j, d i j = d i 0 := Fin.forall_fin_two.mpr
        ⟨rfl, le_antisymm (le_of_not_gt h₀) (le_of_not_gt h₁)⟩
      exact ⟨(he _).le, (he _).le.trans (he 1).ge⟩
  · intro i h
    rw [rule i, ite_eq_right h.not_lt, ite_eq_right h.symm.not_lt]
  · intro j s hs
    change (if s.Nonempty then centroid x s else c j) = _
    rw [ite_eq_left hs, centroid, smul_eq_mul, div_eq_mul_inv, mul_comm]
  · intro hI
    exact Prod.ext (Subsingleton.elim _ _) (funext fun j => keep j fun i => isEmptyElim i)

end SimultaneousLloyd
