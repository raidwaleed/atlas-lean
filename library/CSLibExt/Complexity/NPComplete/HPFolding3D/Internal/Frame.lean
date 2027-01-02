/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.HPFolding3D.Internal.Beads
import Mathlib.Tactic

/-!
# The three long runs

They cover the corners and all edges of the cube but one, the free edge from the origin in the
direction of the third coordinate. The first run ends and the second one starts with a polar residue
in the plane `y = -1`, next to a face of the cube that contains the free edge.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.HPFolding3D.Internal

/- The sites of the first run, for a cube of side `u + 2`: three edges of the bottom. -/
def First (u : ℕ) (p : Point) : Prop :=
  p.2.2 = 0 ∧ 0 ≤ p.1 ∧ 0 ≤ p.2.1 ∧ p.2.1 ≤ u + 1 ∧
    ((p.2.1 = u + 1 ∧ p.1 ≤ u) ∨ p.1 = 0 ∨ (p.2.1 = 0 ∧ p.1 ≤ u))

/- The sites of the second run: two edges of the top and an upright one. -/
def Second (u : ℕ) (p : Point) : Prop :=
  0 ≤ p.1 ∧ 0 ≤ p.2.1 ∧ p.2.1 ≤ u + 1 ∧ 0 ≤ p.2.2 ∧
    ((p.2.2 = u + 1 ∧ p.2.1 = 0 ∧ p.1 ≤ u) ∨ (p.2.2 = u + 1 ∧ p.1 = 0) ∨
      (p.1 = 0 ∧ p.2.1 = u + 1 ∧ 1 ≤ p.2.2 ∧ p.2.2 ≤ u + 1))

/- The sites of the third run: the other five edges besides the free one. -/
def Third (u : ℕ) (p : Point) : Prop :=
  1 ≤ p.1 ∧ 0 ≤ p.2.1 ∧ p.2.1 ≤ u + 1 ∧ 0 ≤ p.2.2 ∧ p.2.2 ≤ u + 1 ∧
    ((p.2.1 = u + 1 ∧ p.2.2 = u + 1 ∧ p.1 ≤ u + 1) ∨ (p.1 = u + 1 ∧ (p.2.1 = 0 ∨ p.2.1 = u + 1 ∨
      p.2.2 = 0 ∨ p.2.2 = u + 1)))

variable {u : ℕ}

/- Decide a claim about sites that are given by cases. -/
local macro "sites" : tactic => `(tactic| (
  split_ifs <;> simp only [Prod.fst_add, Prod.snd_add, Prod.mk_add_mk, Prod.mk.injEq, ne_eq,
    Prod.fst_zero, Prod.snd_zero, true_and, and_true, true_or, or_true] <;> omega))

theorem first_run (hu : 2 ≤ u) (he : u % 2 = 0) :
    Route (u + 2) (beads (3 * u + 2)) (u, u + 1, -1) (u, -1, 0) (Shell (u + 2) (First u)) := by
  let s (i : ℕ) : Point := if i ≤ u then (u - i, u + 1, 0)
    else if i ≤ 2 * u + 1 then (0, 2 * u + 1 - i, 0) else (i - 2 * u - 1, 0, 0)
  let ν (i : ℕ) : Point := if i % 2 = 0 then (if i ≤ 2 * u + 1 then (0, 0, -1) else (0, -1, 0))
    else if i ≤ u then (0, 1, 0) else if i ≤ 2 * u + 1 then (-1, 0, 0) else (0, 0, -1)
  have h := run (m := u + 2) (s := s) (ν := ν) (k := 3 * u + 2) (by omega)
    (fun i hi => by simp only [s, inside, decide_eq_true_eq]; sites)
    (fun i hi => by simp only [ν, Near]; sites)
    (fun i hi => by simp only [s, ν, inside, decide_eq_false_iff_not]; sites)
    (fun i hi => by simp only [s, ν, inside, decide_eq_false_iff_not]; sites)
    (fun i hi => by simp only [ν]; sites) (fun i hi => by simp only [s, Near]; sites)
    (fun i j hi hj => by simp only [s]; sites)
  rw [show s 0 + ν 0 = ((u, u + 1, -1) : Point) by simp only [s, ν]; sites,
    show s (3 * u + 2 - 1) + ν (3 * u + 2) = ((u, -1, 0) : Point) by simp only [s, ν]; sites] at h
  refine h.mono fun p hp => hp.mono ?_
  rintro _ ⟨i, hi, rfl⟩
  simp only [s, First]
  sites

theorem second_run (hu : 2 ≤ u) (he : u % 2 = 0) :
    Route (u + 2) (beads (3 * u + 2)) (u, -1, u + 1) (0, u + 2, 1)
      (Shell (u + 2) (Second u)) := by
  let s (i : ℕ) : Point := if i ≤ u then (u - i, 0, u + 1)
    else if i ≤ 2 * u + 1 then (0, i - u, u + 1) else (0, u + 1, 3 * u + 2 - i)
  let ν (i : ℕ) : Point := if i % 2 = 0 then
      (if i ≤ u then (0, -1, 0) else if i ≤ 2 * u + 1 then (0, 0, 1) else (0, 1, 0))
    else if i ≤ u then (0, 0, 1) else (-1, 0, 0)
  have h := run (m := u + 2) (s := s) (ν := ν) (k := 3 * u + 2) (by omega)
    (fun i hi => by simp only [s, inside, decide_eq_true_eq]; sites)
    (fun i hi => by simp only [ν, Near]; sites)
    (fun i hi => by simp only [s, ν, inside, decide_eq_false_iff_not]; sites)
    (fun i hi => by simp only [s, ν, inside, decide_eq_false_iff_not]; sites)
    (fun i hi => by simp only [ν]; sites) (fun i hi => by simp only [s, Near]; sites)
    (fun i j hi hj => by simp only [s]; sites)
  rw [show s 0 + ν 0 = ((u, -1, u + 1) : Point) by simp only [s, ν]; sites,
    show s (3 * u + 2 - 1) + ν (3 * u + 2) = ((0, u + 2, 1) : Point) by
      simp only [s, ν]; sites] at h
  refine h.mono fun p hp => hp.mono ?_
  rintro _ ⟨i, hi, rfl⟩
  simp only [s, Second]
  sites

theorem third_run (hu : 2 ≤ u) (he : u % 2 = 0) :
    Route (u + 2) (beads (5 * u + 4)) (1, u + 2, u + 1) (u + 2, u + 1, u)
      (Shell (u + 2) (Third u)) := by
  let s (i : ℕ) : Point := if i ≤ u then (i + 1, u + 1, u + 1)
    else if i ≤ 2 * u + 1 then (u + 1, 2 * u + 1 - i, u + 1)
    else if i ≤ 3 * u + 2 then (u + 1, 0, 3 * u + 2 - i)
    else if i ≤ 4 * u + 3 then (u + 1, i - 3 * u - 2, 0) else (u + 1, u + 1, i - 4 * u - 3)
  let ν (i : ℕ) : Point := if i % 2 = 0 then
      (if i ≤ u then (0, 1, 0) else if i ≤ 2 * u + 1 then (0, 0, 1)
        else if i ≤ 3 * u + 2 then (0, -1, 0) else (1, 0, 0))
    else if i ≤ u then (0, 0, 1) else if i ≤ 3 * u + 2 then (1, 0, 0)
      else if i ≤ 4 * u + 3 then (0, 0, -1) else (0, 1, 0)
  have h := run (m := u + 2) (s := s) (ν := ν) (k := 5 * u + 4) (by omega)
    (fun i hi => by simp only [s, inside, decide_eq_true_eq]; sites)
    (fun i hi => by simp only [ν, Near]; sites)
    (fun i hi => by simp only [s, ν, inside, decide_eq_false_iff_not]; sites)
    (fun i hi => by simp only [s, ν, inside, decide_eq_false_iff_not]; sites)
    (fun i hi => by simp only [ν]; sites) (fun i hi => by simp only [s, Near]; sites)
    (fun i j hi hj => by simp only [s]; sites)
  rw [show s 0 + ν 0 = ((1, u + 2, u + 1) : Point) by simp only [s, ν]; sites,
    show s (5 * u + 4 - 1) + ν (5 * u + 4) = ((u + 2, u + 1, u) : Point) by
      simp only [s, ν]; sites] at h
  refine h.mono fun p hp => hp.mono ?_
  rintro _ ⟨i, hi, rfl⟩
  simp only [s, Third]
  sites

/- A run of an even number of beads on the free edge starts and ends in the plane `y = -1`. -/
theorem free_run {k : ℕ} (hk : 0 < k) (he : k % 2 = 0) {z : ℤ} (hz : 1 ≤ z) (hzk : z + k ≤ u + 1) :
    Route (u + 2) (beads k) (0, -1, z) (0, -1, z + k - 1)
      (Shell (u + 2) fun p => p.1 = 0 ∧ p.2.1 = 0 ∧ z ≤ p.2.2 ∧ p.2.2 < z + k) := by
  let s (i : ℕ) : Point := (0, 0, z + i)
  let ν (i : ℕ) : Point := if i % 2 = 0 then (0, -1, 0) else (-1, 0, 0)
  have h := run (m := u + 2) (s := s) (ν := ν) (k := k) hk
    (fun i hi => by simp only [s, inside, decide_eq_true_eq]; omega)
    (fun i hi => by simp only [ν, Near]; sites)
    (fun i hi => by simp only [s, ν, inside, decide_eq_false_iff_not]; sites)
    (fun i hi => by simp only [s, ν, inside, decide_eq_false_iff_not]; sites)
    (fun i hi => by simp only [ν]; sites) (fun i hi => by simp only [s, Near]; omega)
    (fun i j hi hj => by simp only [s, Prod.mk.injEq]; omega)
  rw [show s 0 + ν 0 = (0, -1, z) by simp only [s, ν]; sites,
    show s (k - 1) + ν k = (0, -1, z + k - 1) by simp only [s, ν]; sites] at h
  refine h.mono fun p hp => hp.mono ?_
  rintro _ ⟨i, hi, rfl⟩
  exact ⟨rfl, rfl, by dsimp only [s]; omega, by dsimp only [s]; omega⟩

end MetaMathlibExt.Complexity.NPComplete.HPFolding3D.Internal
