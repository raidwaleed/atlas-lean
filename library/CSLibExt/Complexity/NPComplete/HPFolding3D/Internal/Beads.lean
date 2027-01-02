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
# Runs of beads on the edges of the cube

A run of beads follows a path on the edges. The polar residues between two consecutive beads pass
over a face of the cube that contains both beads, and consecutive passages use different faces.
Every site outside the cube has at most one neighbour in the cube, so runs on disjoint paths are
disjoint.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.HPFolding3D.Internal

/- The site of the cube nearest to `p`. -/
def nearest (m : ℕ) (p : Point) : Point :=
  (max 0 (min p.1 (m - 1)), max 0 (min p.2.1 (m - 1)), max 0 (min p.2.2 (m - 1)))

/- The sites whose nearest site of the cube is in `E` and whose second and third coordinates are at
least `-1`. -/
def Shell (m : ℕ) (E : Point → Prop) (p : Point) : Prop :=
  E (nearest m p) ∧ -1 ≤ p.2.1 ∧ -1 ≤ p.2.2

variable {m : ℕ}

theorem Shell.mono {E E' : Point → Prop} (h : ∀ p, E p → E' p) {p : Point} (hp : Shell m E p) :
    Shell m E' p := ⟨h _ hp.1, hp.2⟩

theorem nearest_of_inside {p : Point} (h : inside m p = true) : nearest m p = p := by
  simp only [inside, decide_eq_true_eq] at h
  exact Prod.ext (by dsimp only [nearest]; omega)
    (Prod.ext (by dsimp only [nearest]; omega) (by dsimp only [nearest]; omega))

private theorem nearest_of_near {s p : Point} (hs : inside m s = true) (hp : inside m p = false)
    (h : Near s p) : nearest m p = s ∧ -1 ≤ p.2.1 ∧ -1 ≤ p.2.2 := by
  simp only [inside, decide_eq_true_eq, decide_eq_false_iff_not] at hs hp
  unfold Near at h
  refine ⟨Prod.ext ?_ (Prod.ext ?_ ?_), ?_, ?_⟩ <;> try dsimp only [nearest]
  all_goals omega

private theorem bead {s u v : Point} (hs : inside m s = true) (hu : inside m u = false)
    (hv : inside m v = false) (hsu : Near s u) (hsv : Near s v) (huv : u ≠ v) :
    Route m [false, true, false] u v (Shell m (· = s)) := by
  have hus : Near u s := by unfold Near at *; omega
  have h₁ : s ≠ u := fun h => by simp [h, hu] at hs
  have h₂ : s ≠ v := fun h => by simp [h, hv] at hs
  refine (((Route.single m u false hu).snoc true hus hs h₁).snoc false hsv hv ?_).mono ?_
  · rintro (h | h)
    exacts [huv h.symm, h₂ h.symm]
  · rintro p ((rfl | rfl) | rfl)
    · exact nearest_of_near hs hu hsu
    · have := hs
      simp only [inside, decide_eq_true_eq] at this
      exact ⟨nearest_of_inside hs, by omega, by omega⟩
    · exact nearest_of_near hs hv hsv

private theorem beads_succ (n : ℕ) : beads (n + 1) = beads n ++ [false, true, false] := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change false :: true :: false :: beads (n + 1) = (false :: true :: false :: beads n) ++ _
    rw [ih]
    rfl

/- A run of `k` beads at the sites `s 0, s 1, …`. The passage from bead `i` to the next one is
shifted out of the cube by `ν (i + 1)`. -/
theorem run {s ν : ℕ → Point} {k : ℕ} (hk : 0 < k) (hs : ∀ i < k, inside m (s i) = true)
    (hν : ∀ i ≤ k, Near 0 (ν i)) (h₁ : ∀ i < k, inside m (s i + ν i) = false)
    (h₂ : ∀ i < k, inside m (s i + ν (i + 1)) = false) (hne : ∀ i < k, ν i ≠ ν (i + 1))
    (hn : ∀ i, i + 1 < k → Near (s i) (s (i + 1)))
    (hinj : ∀ i j, i < k → j < k → s i = s j → i = j) :
    Route m (beads k) (s 0 + ν 0) (s (k - 1) + ν k) (Shell m fun q => ∃ i < k, q = s i) := by
  have shift {p q : Point} (h : Near 0 q) : Near p (p + q) := by
    unfold Near at *
    simp only [Prod.fst_add, Prod.snd_add, Prod.fst_zero, Prod.snd_zero] at *
    omega
  have one (i : ℕ) (hi : i < k) :
      Route m [false, true, false] (s i + ν i) (s i + ν (i + 1)) (Shell m (· = s i)) :=
    bead (hs i hi) (h₁ i hi) (h₂ i hi) (shift (hν i hi.le)) (shift (hν (i + 1) hi))
      fun h => hne i hi (add_left_cancel h)
  have key (n : ℕ) (hnk : n < k) : Route m (beads (n + 1)) (s 0 + ν 0) (s n + ν (n + 1))
      (Shell m fun q => ∃ i < n + 1, q = s i) := by
    induction n with
    | zero => exact (one 0 hnk).mono fun p hp => hp.mono fun q hq => ⟨0, by omega, hq⟩
    | succ n ih =>
      rw [beads_succ]
      refine ((ih (by omega)).append (one (n + 1) hnk) ?_ ?_).mono ?_
      · have := hn n hnk
        unfold Near at *
        simp only [Prod.fst_add, Prod.snd_add] at *
        omega
      · rintro p ⟨⟨i, hi, hp⟩, -⟩ ⟨hp', -⟩
        have := hinj i (n + 1) (by omega) hnk (hp.symm.trans hp')
        omega
      · rintro p (hp | hp)
        · exact hp.mono fun q ⟨i, hi, hq⟩ => ⟨i, by omega, hq⟩
        · exact hp.mono fun q hq => ⟨n + 1, by omega, hq⟩
  have := key (k - 1) (by omega)
  rwa [Nat.sub_add_cancel hk] at this

end MetaMathlibExt.Complexity.NPComplete.HPFolding3D.Internal
