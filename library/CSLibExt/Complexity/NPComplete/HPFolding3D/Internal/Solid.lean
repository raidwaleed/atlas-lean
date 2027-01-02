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
# The last stretch of hydrophobic residues

It fills the cube except for the edges. It goes along rows in the direction of the first coordinate,
one row for each pair of inner second and third coordinates. These rows cover the inside of the cube
and two of its sides. Each of the four rows closest to an edge makes detours over one of the four
other sides.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.HPFolding3D.Internal

/- The sites of the cube of side `u + 2` that are not on an edge. -/
def Core (u : ℕ) (p : Point) : Prop :=
  0 ≤ p.1 ∧ p.1 ≤ u + 1 ∧ 0 ≤ p.2.1 ∧ p.2.1 ≤ u + 1 ∧ 0 ≤ p.2.2 ∧ p.2.2 ≤ u + 1 ∧
    ((1 ≤ p.2.1 ∧ p.2.1 ≤ u ∧ 1 ≤ p.2.2 ∧ p.2.2 ≤ u) ∨
      (1 ≤ p.1 ∧ p.1 ≤ u ∧ ((1 ≤ p.2.1 ∧ p.2.1 ≤ u) ∨ (1 ≤ p.2.2 ∧ p.2.2 ≤ u))))

/- The row that covers the site `p`. -/
private def owner (u : ℕ) (p : Point) : ℤ × ℤ :=
  if 1 ≤ p.2.1 ∧ p.2.1 ≤ u ∧ 1 ≤ p.2.2 ∧ p.2.2 ≤ u then p.2 else if p.2.2 = 0 then (1, 1)
    else if p.2.1 = 0 then (1, u) else if p.2.2 = u + 1 then (u, u) else (u, 1)

variable {u : ℕ}

private theorem inside_of_core {p : Point} (h : Core u p) : inside (u + 2) p = true := by
  unfold Core at h
  simp only [inside, decide_eq_true_eq]
  omega

/- Decide that the next leg is in the cube and meets no earlier one. -/
local macro "leg" : tactic => `(tactic| (
  intro t ht
  simp only [Between, inside, decide_eq_true_eq, Prod.mk.injEq] at *
  omega))

/- Decide that a map is a motion of the lattice. -/
local macro "motion" : tactic => `(tactic| (
  rintro ⟨p₁, p₂, p₃⟩ ⟨q₁, q₂, q₃⟩ h
  simp only [Near, Prod.mk.injEq] at *
  omega))

/- Decide that a row with detours stays in its part of the cube. -/
local macro "cover" : tactic => `(tactic| (
  rintro ⟨p₁, p₂, p₃⟩ hp
  simp only [Core, owner] at *
  refine ⟨by omega, ?_⟩
  split_ifs <;> simp only [Prod.mk.injEq] <;> omega))

/- A row with detours, in coordinates of its own. -/
private theorem comb (hu : 2 ≤ u) (he : u % 2 = 0) :
    Route (u + 2) (List.replicate (u + 2 + u * u) true) (0, 0, 0) (u + 1, 0, 0)
      (fun p => 0 ≤ p.1 ∧ p.1 ≤ u + 1 ∧ ((p.2.1 = 0 ∧ p.2.2 = 0) ∨
        (1 ≤ p.1 ∧ p.1 ≤ u ∧ p.2.1 = 1 ∧ 0 ≤ p.2.2 ∧ p.2.2 < u))) := by
  have key (j : ℕ) (hj : 2 * j ≤ u) :
      Route (u + 2) (List.replicate (1 + j * (2 * u + 2)) true) (0, 0, 0) ((2 * j : ℕ), 0, 0)
        (fun p => 0 ≤ p.1 ∧ p.1 ≤ 2 * j ∧ ((p.2.1 = 0 ∧ p.2.2 = 0) ∨
          (1 ≤ p.1 ∧ p.2.1 = 1 ∧ 0 ≤ p.2.2 ∧ p.2.2 < u))) := by
    induction j with
    | zero =>
      simpa using (Route.single (u + 2) (0, 0, 0) true (by simp [inside]; omega)).mono
        (S := fun p : Point => 0 ≤ p.1 ∧ p.1 ≤ 2 * (0 : ℕ) ∧ ((p.2.1 = 0 ∧ p.2.2 = 0) ∨
          (1 ≤ p.1 ∧ p.2.1 = 1 ∧ 0 ≤ p.2.2 ∧ p.2.2 < u))) (by rintro _ rfl; simp)
    | succ j ih =>
      have r₀ := ih (by omega)
      have r₁ := r₀.goX true (2 * j + 1 : ℕ) (n := 1) (by omega) (by leg)
      have r₂ := r₁.goY true 1 (n := 1) (by omega) (by leg)
      have r₃ := r₂.goZ true (u - 1) (n := u - 1) (by omega) (by leg)
      have r₄ := r₃.goX true (2 * (j + 1) : ℕ) (n := 1) (by omega) (by leg)
      have r₅ := r₄.goZ true 0 (n := u - 1) (by omega) (by leg)
      have r₆ := r₅.goY true 0 (n := 1) (by omega) (by leg)
      simp only [← List.replicate_add] at r₆
      rw [show 1 + j * (2 * u + 2) + 1 + 1 + (u - 1) + 1 + (u - 1) + 1 =
        1 + (j + 1) * (2 * u + 2) by rw [add_mul, one_mul]; omega] at r₆
      refine r₆.mono ?_
      rintro ⟨p₁, p₂, p₃⟩ hp
      simp only [Between] at *
      omega
  have r₀ := key (u / 2) (by omega)
  have r₁ := r₀.goX true (u + 1) (n := 1) (by omega) (by leg)
  rw [← List.replicate_add] at r₁
  have hc : 1 + u / 2 * (2 * u + 2) + 1 = u + 2 + u * u := by
    obtain ⟨k, rfl⟩ : 2 ∣ u := Nat.dvd_of_mod_eq_zero he
    rw [Nat.mul_div_cancel_left _ (by omega)]
    ring
  rw [hc] at r₁
  refine r₁.mono ?_
  rintro ⟨p₁, p₂, p₃⟩ hp
  simp only [Between] at *
  omega

/- The number of sites of a row. -/
private def size (u : ℕ) (y z : ℤ) : ℕ :=
  u + 2 + if (y = 1 ∨ y = u) ∧ (z = 1 ∨ z = u) then u * u else 0

private theorem row (hu : 2 ≤ u) (he : u % 2 = 0) {y z : ℤ} (hy : 1 ≤ y) (hyu : y ≤ u) (hz : 1 ≤ z)
    (hzu : z ≤ u) : Route (u + 2) (List.replicate (size u y z) true) (0, y, z) (u + 1, y, z)
      (fun p => Core u p ∧ owner u p = (y, z)) := by
  -- A row with detours, for a motion `g` of the lattice.
  have turn (g : Point → Point) (hg : Function.Injective g)
      (hn : ∀ p q, Near p q → Near (g p) (g q)) (h₀ : g (0, 0, 0) = (0, y, z))
      (h₁ : g ((u : ℤ) + 1, 0, 0) = ((u : ℤ) + 1, y, z))
      (hs : size u y z = u + 2 + u * u)
      (hR : ∀ p : Point, 0 ≤ p.1 ∧ p.1 ≤ u + 1 ∧ ((p.2.1 = 0 ∧ p.2.2 = 0) ∨
        (1 ≤ p.1 ∧ p.1 ≤ u ∧ p.2.1 = 1 ∧ 0 ≤ p.2.2 ∧ p.2.2 < u)) →
          Core u (g p) ∧ owner u (g p) = (y, z)) :
      Route (u + 2) (List.replicate (size u y z) true) (0, y, z) (u + 1, y, z)
        (fun p => Core u p ∧ owner u p = (y, z)) := by
    rw [← h₀, ← h₁, hs]
    refine (comb hu he).map g hg hn (fun p hp => ?_) hR
    rw [inside_of_core (hR p hp).1, eq_comm]
    simp only [inside, decide_eq_true_eq]
    omega
  by_cases hyz : (y = 1 ∨ y = u) ∧ (z = 1 ∨ z = u)
  · have hs : size u y z = u + 2 + u * u := by simp [size, hyz]
    rcases hyz with ⟨rfl | rfl, rfl | rfl⟩
    · exact turn (fun p => (p.1, 1 + p.2.2, 1 - p.2.1)) (by motion) (by motion) (by simp) (by simp)
        hs (by cover)
    · exact turn (fun p => (p.1, 1 - p.2.1, u - p.2.2)) (by motion) (by motion) (by simp) (by simp)
        hs (by cover)
    · exact turn (fun p => (p.1, u + p.2.1, 1 + p.2.2)) (by motion) (by motion) (by simp) (by simp)
        hs (by cover)
    · exact turn (fun p => (p.1, u - p.2.2, u + p.2.1)) (by motion) (by motion) (by simp) (by simp)
        hs (by cover)
  · have r₀ := Route.single (u + 2) (0, y, z) true (by
      simp only [inside, decide_eq_true_eq]; omega)
    have r₁ := r₀.goX true (u + 1) (n := u + 1) (by omega) (by leg)
    convert r₁.mono ?_ using 1
    · simp [size, hyz, List.replicate_succ]
    · rintro ⟨p₁, p₂, p₃⟩ hp
      simp only [Between, Prod.mk.injEq] at hp
      simp only [Core, owner]
      rw [ite_eq_left (by omega)]
      simp only [Prod.mk.injEq]
      omega

/- The rows with second coordinate `y`, one after the other. -/
private theorem sheet (hu : 2 ≤ u) (he : u % 2 = 0) {y : ℤ} (hy : 1 ≤ y) (hyu : y ≤ u) {f : ℕ → ℤ}
    (hf : (∀ j, f j = u - j) ∨ ∀ j, f j = 1 + j) {c : ℕ}
    (hc : c = if y = 1 ∨ y = u then u * u else 0) (j : ℕ) (hj : j < u) :
    Route (u + 2) (List.replicate ((j + 1) * (u + 2) + c + if j + 1 = u then c else 0) true)
      (u + 1, y, f 0) (if j % 2 = 0 then 0 else u + 1, y, f j)
      (fun p => Core u p ∧ (owner u p).1 = y ∧ ∃ i ≤ j, (owner u p).2 = f i) := by
  have hrow (i : ℕ) (hi : i < u) := row hu he hy hyu (z := f i)
    (by rcases hf with h | h <;> rw [h] <;> omega) (by rcases hf with h | h <;> rw [h] <;> omega)
  have hsize (i : ℕ) (hi : i < u) :
      size u y (f i) = u + 2 + if i = 0 ∨ i + 1 = u then c else 0 := by
    have : f i = 1 ∨ f i = u ↔ i = 0 ∨ i + 1 = u := by
      rcases hf with h | h <;> rw [h] <;> omega
    simp only [size, hc, this]
    by_cases h₁ : y = 1 ∨ y = u <;> by_cases h₂ : i = 0 ∨ i + 1 = u <;> simp [h₁, h₂]
  induction j with
  | zero =>
    have := (hrow 0 hj).reverse
    rw [List.reverse_replicate, hsize 0 hj] at this
    convert this.mono ?_ using 2
    · simp; omega
    · simp
    · rintro p ⟨h₁, h₂⟩
      exact ⟨h₁, by rw [h₂], 0, le_rfl, by rw [h₂]⟩
  | succ j ih =>
    have near : Near (if j % 2 = 0 then 0 else (u : ℤ) + 1, y, f j)
        (if j % 2 = 0 then 0 else (u : ℤ) + 1, y, f (j + 1)) := by
      unfold Near
      rcases hf with h | h <;> simp only [h] <;> omega
    have hnew : ∀ p, (Core u p ∧ (owner u p).1 = y ∧ ∃ i ≤ j, (owner u p).2 = f i) →
        Core u p ∧ owner u p = (y, f (j + 1)) → False := by
      rintro p ⟨-, -, i, hi, h₁⟩ ⟨-, h₂⟩
      rw [h₂] at h₁
      rcases hf with h | h <;> simp only [h] at h₁ <;> omega
    have hw : (j + 1 + 1) * (u + 2) + c + (if j + 1 + 1 = u then c else 0) =
        ((j + 1) * (u + 2) + c + if j + 1 = u then c else 0) + size u y (f (j + 1)) := by
      rw [hsize _ hj, ite_eq_right (show ¬j + 1 = u by omega), add_mul (j + 1)]
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, false_or]
      omega
    rw [hw, List.replicate_add]
    have hR : ∀ p, (Core u p ∧ (owner u p).1 = y ∧ ∃ i ≤ j, (owner u p).2 = f i) ∨
        (Core u p ∧ owner u p = (y, f (j + 1))) →
          Core u p ∧ (owner u p).1 = y ∧ ∃ i ≤ j + 1, (owner u p).2 = f i := by
      rintro p (⟨h₁, h₂, i, hi, h₃⟩ | ⟨h₁, h₂⟩)
      · exact ⟨h₁, h₂, i, by omega, h₃⟩
      · exact ⟨h₁, by rw [h₂], j + 1, le_rfl, by rw [h₂]⟩
    have r := ih (by omega)
    rcases Nat.mod_two_eq_zero_or_one j with h | h
    · rw [ite_eq_left h] at r near
      rw [ite_eq_right (show ¬(j + 1) % 2 = 0 by omega)]
      exact (r.append (hrow (j + 1) hj) near hnew).mono hR
    · rw [ite_eq_right (show ¬j % 2 = 0 by omega)] at r near
      rw [ite_eq_left (show (j + 1) % 2 = 0 by omega)]
      have := (hrow (j + 1) hj).reverse
      rw [List.reverse_replicate] at this
      exact (r.append this near hnew).mono hR

/- The last stretch. -/
theorem solid_run (hu : 2 ≤ u) (he : u % 2 = 0) :
    ∃ b, Route (u + 2) (List.replicate ((u + 2 + 4) * u ^ 2) true) (u + 1, u, u) b (Core u) := by
  have hsheet (i : ℕ) (hi : i < u) : Route (u + 2)
      (List.replicate (u * (u + 2) + if i = 0 ∨ i + 1 = u then 2 * (u * u) else 0) true)
      (u + 1, u - i, if i % 2 = 0 then u else 1) (u + 1, u - i, if i % 2 = 0 then 1 else u)
      (fun p => Core u p ∧ (owner u p).1 = u - i) := by
    have h := sheet hu he (y := u - i) (by omega) (by omega)
      (f := fun j => if i % 2 = 0 then u - j else 1 + j)
      (by by_cases h : i % 2 = 0 <;> simp [h]) rfl (u - 1) (by omega)
    have hc : ((u : ℤ) - i = 1 ∨ (u : ℤ) - i = u) ↔ i = 0 ∨ i + 1 = u := by omega
    simp only [ite_eq_right (show ¬(u - 1) % 2 = 0 by omega),
      Nat.sub_add_cancel (show 1 ≤ u by omega), ite_true, hc] at h
    convert h.mono (S := fun p => Core u p ∧ (owner u p).1 = u - i)
      fun p hp => ⟨hp.1, hp.2.1⟩ using 2
    · by_cases h : i = 0 ∨ i + 1 = u <;> simp [h]; ring
    · simp
    · by_cases h : i % 2 = 0 <;> simp [h] <;> omega
  have key (i : ℕ) (hi : i < u) : Route (u + 2)
      (List.replicate ((i + 1) * (u * (u + 2)) + 2 * (u * u) + if i + 1 = u then 2 * (u * u) else 0)
        true) (u + 1, u, u) (u + 1, u - i, if i % 2 = 0 then 1 else u)
      (fun p => Core u p ∧ ∃ k ≤ i, (owner u p).1 = u - k) := by
    induction i with
    | zero =>
      convert (hsheet 0 hi).mono ?_ using 2
      · simp [show ¬1 = u by omega]
      · simp
      · rintro p ⟨h₁, h₂⟩
        exact ⟨h₁, 0, le_rfl, h₂⟩
    | succ i ih =>
      have hw : (i + 1 + 1) * (u * (u + 2)) + 2 * (u * u) +
          (if i + 1 + 1 = u then 2 * (u * u) else 0) =
          ((i + 1) * (u * (u + 2)) + 2 * (u * u) + if i + 1 = u then 2 * (u * u) else 0) +
            (u * (u + 2) + if i + 1 = 0 ∨ i + 1 + 1 = u then 2 * (u * u) else 0) := by
        rw [ite_eq_right (show ¬i + 1 = u by omega), add_mul (i + 1)]
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, false_or]
        omega
      rw [hw, List.replicate_add]
      refine ((ih (by omega)).append (hsheet (i + 1) hi) ?_ ?_).mono ?_
      · unfold Near
        rcases Nat.mod_two_eq_zero_or_one i with h | h
        · simp [h, show (i + 1) % 2 = 1 by omega]
        · simp [h, show (i + 1) % 2 = 0 by omega]
      · rintro p ⟨-, k, hk, h₁⟩ ⟨-, h₂⟩
        omega
      · rintro p (⟨h₁, k, hk, h₂⟩ | ⟨h₁, h₂⟩)
        · exact ⟨h₁, k, by omega, h₂⟩
        · exact ⟨h₁, i + 1, le_rfl, h₂⟩
  have h := (key (u - 1) (by omega)).mono (S := Core u) fun p hp => hp.1
  rw [Nat.sub_add_cancel (by omega), ite_eq_left rfl,
    show u * (u * (u + 2)) + 2 * (u * u) + 2 * (u * u) = (u + 2 + 4) * u ^ 2 by ring] at h
  exact ⟨_, h⟩

end MetaMathlibExt.Complexity.NPComplete.HPFolding3D.Internal
