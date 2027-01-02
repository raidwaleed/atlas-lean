/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.HPFolding3D.Internal.Route
import Mathlib.Tactic

/-!
# Polar loops

The polar stretches between two blocks of the free edge leave the cube on the side of negative
second coordinates. Each goes straight to a plane `y = -h` of its own, moves in this plane without
crossing the straight ways of the others, and comes back straight. How far a loop goes in its plane
makes up for the distance of its ends, so its length can be fixed in advance.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.HPFolding3D.Internal

/- The region of a loop that uses the plane `y = -h`, next to a cube of side `u + 2`. The ends `a`
and `b` are given by their first and third coordinates. -/
def Loop (u h : ℕ) (a b : ℤ × ℤ) (p : Point) : Prop :=
  (p.2.1 = -h ∧ -1 ≤ p.2.2 ∧ (p.1 ≤ -1 ∨ p.2.2 = -1 ∨ p.2.2 = u + 2)) ∨
    (-h ≤ p.2.1 ∧ p.2.1 ≤ -2 ∧ ((p.1 = a.1 ∧ p.2.2 = a.2) ∨ (p.1 = b.1 ∧ p.2.2 = b.2)))

/- The region of the loop that passes below the cube. -/
def Detour (h : ℕ) (z : ℤ) (p : Point) : Prop :=
  (p.2.1 = -h ∧ (p.1 ≤ -1 ∨ p.2.2 ≤ -1)) ∨ (-h ≤ p.2.1 ∧ p.2.1 ≤ -2 ∧ p.1 = 0 ∧ p.2.2 = z) ∨
    (-h ≤ p.2.1 ∧ p.2.2 = -2)

variable {u h x : ℕ} {z z' : ℤ}

/- Decide that the next leg of a loop is outside the cube and meets no earlier one. -/
local macro "leg" : tactic => `(tactic| (
  intro t ht
  simp only [Between, inside, decide_eq_false_iff_not, Prod.mk.injEq] at *
  omega))

/- Decide that a word is polar and has the given length. -/
local macro "polar" : tactic => `(tactic| (
  refine (List.eq_replicate_iff.mpr ⟨?_, ?_⟩).symm
  · simp only [List.length_append, List.length_replicate, List.length_singleton]; omega
  · simp only [List.mem_append, List.mem_replicate, List.mem_singleton]
    tauto))

/- A loop between two blocks. -/
theorem loop (hh : 3 ≤ h) (hx : 1 ≤ x) (hz : 1 ≤ z) (hzu : z ≤ u) (hz' : 1 ≤ z') (hzu' : z' ≤ u)
    (hne : z ≠ z') {n : ℕ} (hn : n + 3 = 2 * h + 2 * x + (z' - z).natAbs) :
    Route (u + 2) (List.replicate n false) (0, -2, z) (0, -2, z') (Loop u h (0, z) (0, z')) := by
  have r₀ := Route.single (u + 2) (0, -2, z) false (by simp [inside])
  have r₁ := r₀.goY false (-h) (n := h - 2) (by omega) (by leg)
  have r₂ := r₁.goX false (-x) (n := x) (by omega) (by leg)
  have r₃ := r₂.goZ false z' rfl (by leg)
  have r₄ := r₃.goX false 0 (n := x) (by omega) (by leg)
  have r₅ := r₄.goY false (-2) (n := h - 2) (by omega) (by leg)
  convert r₅.mono (S := Loop u h (0, z) (0, z')) ?_ using 1
  · polar
  · rintro ⟨p₁, p₂, p₃⟩ hp
    simp only [Between, Loop, Prod.mk.injEq] at *
    omega

/- The loop from the end of the first long run to the first separator. -/
theorem loop_in (hh : 3 ≤ h) (hx : 1 ≤ x) (hu : 2 ≤ u) {n : ℕ} (hn : n = 2 * h + 2 * x + u) :
    Route (u + 2) (List.replicate n false) (u, -2, 0) (0, -2, 1) (Loop u h (u, 0) (0, 1)) := by
  have r₀ := Route.single (u + 2) (u, -2, 0) false (by simp [inside])
  have r₁ := r₀.goY false (-h) (n := h - 2) (by omega) (by leg)
  have r₂ := r₁.goZ false (-1) (n := 1) (by omega) (by leg)
  have r₃ := r₂.goX false (-x) (n := u + x) (by omega) (by leg)
  have r₄ := r₃.goZ false 1 (n := 2) (by omega) (by leg)
  have r₅ := r₄.goX false 0 (n := x) (by omega) (by leg)
  have r₆ := r₅.goY false (-2) (n := h - 2) (by omega) (by leg)
  convert r₆.mono (S := Loop u h (u, 0) (0, 1)) ?_ using 1
  · polar
  · rintro ⟨p₁, p₂, p₃⟩ hp
    simp only [Between, Loop, Prod.mk.injEq] at *
    omega

/- The loop from the last separator to the second long run. -/
theorem loop_out (hh : 3 ≤ h) (hx : 1 ≤ x) (hu : 2 ≤ u) {n : ℕ} (hn : n = 2 * h + 2 * x + u) :
    Route (u + 2) (List.replicate n false) (0, -2, u) (u, -2, u + 1)
      (Loop u h (0, u) (u, u + 1)) := by
  have r₀ := Route.single (u + 2) (0, -2, u) false (by simp [inside])
  have r₁ := r₀.goY false (-h) (n := h - 2) (by omega) (by leg)
  have r₂ := r₁.goX false (-x) (n := x) (by omega) (by leg)
  have r₃ := r₂.goZ false (u + 2) (n := 2) (by omega) (by leg)
  have r₄ := r₃.goX false u (n := u + x) (by omega) (by leg)
  have r₅ := r₄.goZ false (u + 1) (n := 1) (by omega) (by leg)
  have r₆ := r₅.goY false (-2) (n := h - 2) (by omega) (by leg)
  convert r₆.mono (S := Loop u h (0, u) (u, u + 1)) ?_ using 1
  · polar
  · rintro ⟨p₁, p₂, p₃⟩ hp
    simp only [Between, Loop, Prod.mk.injEq] at *
    omega

/- The loop from the last item to the first long run, which starts at the back of the cube. -/
theorem detour (hh : 3 ≤ h) (hx : 1 ≤ x) (hu : 2 ≤ u) (hz : 1 ≤ z) {n : ℕ}
    (hn : (n : ℤ) = 2 * h + 2 * x + z + 2 * u + 2) :
    Route (u + 2) (List.replicate n false) (0, -2, z) (u, u + 1, -2) (Detour h z) := by
  have r₀ := Route.single (u + 2) (0, -2, z) false (by simp [inside])
  have r₁ := r₀.goY false (-h) (n := h - 2) (by omega) (by leg)
  have r₂ := r₁.goX false (-x) (n := x) (by omega) (by leg)
  have r₃ := r₂.goZ false (-2) rfl (by leg)
  have r₄ := r₃.goX false u (n := u + x) (by omega) (by leg)
  have r₅ := r₄.goY false (u + 1) (n := h + u + 1) (by omega) (by leg)
  convert r₅.mono (S := Detour h z) ?_ using 1
  · polar
  · rintro ⟨p₁, p₂, p₃⟩ hp
    simp only [Between, Detour, Prod.mk.injEq] at *
    omega

end MetaMathlibExt.Complexity.NPComplete.HPFolding3D.Internal
