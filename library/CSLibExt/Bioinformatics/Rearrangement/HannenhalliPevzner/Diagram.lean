/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Bioinformatics.Rearrangement.HannenhalliPevzner.Spans
public import CSLibExt.Bioinformatics.Rearrangement.HannenhalliPevzner.Breakpoints

/-!
# The chord diagram of a signed permutation

The gray matching of a valid signed permutation, together with the element pairs of its unsigned
image, connects all positions: the values `0, 1, 2, …, 2n + 1` form a path that alternates between
gray partners `{2t, 2t + 1}` and the two ends `{2x - 1, 2x}` of an element. Hence the gray matching
is a `ChordDiagram`, and the orbits of the cycle step stay inside components of the overlap graph.
-/

@[expose] public section

namespace Cslib.Bioinformatics.Rearrangement.HannenhalliPevzner

open Function (forwardOrbit)
open Cslib.Bioinformatics.Rearrangement.SortingByReversals
open WantedExt.Biology.ComputationalBiology.HannenhalliPevznerWanted

/-- The two ends of an element are adjacent positions holding partner values. -/
theorem img_elt {n : ℕ} {π : List ℤ} (h : SValid n π) {p : ℕ} (h1 : 1 ≤ p) (h2 : p ≤ 2 * n) :
    img n π (elt (2 * n + 2) p) =
      if img n π p % 2 = 1 then img n π p + 1 else img n π p - 1 := by
  obtain ⟨k, hk⟩ : ∃ k, p = 2 * k + 1 ∨ p = 2 * k + 2 := ⟨(p - 1) / 2, by omega⟩
  obtain ⟨m, hm, hpair⟩ := image_pair h (show k < n by omega)
  have e1 : elt (2 * n + 2) (2 * k + 1) = 2 * k + 2 := by unfold elt; split_ifs <;> omega
  have e2 : elt (2 * n + 2) (2 * k + 2) = 2 * k + 1 := by unfold elt; split_ifs <;> omega
  rcases hk with rfl | rfl <;> rcases hpair with ⟨a1, a2⟩ | ⟨a1, a2⟩ <;>
    simp only [e1, e2, a1, a2] <;> split_ifs <;> omega

theorem img_zero {n : ℕ} {π : List ℤ} (_h : SValid n π) : img n π 0 = 0 := by
  unfold img
  rw [List.getD_eq_getElem?_getD, image_getElem?_zero]
  rfl

theorem img_last {n : ℕ} {π : List ℤ} (h : SValid n π) : img n π (2 * n + 1) = 2 * n + 1 := by
  unfold img
  rw [List.getD_eq_getElem?_getD, image_getElem?_succ h (2 * n)]
  simp
  omega

/-- **The gray matching of a signed permutation is a chord diagram.** -/
theorem chordDiagram_gray {n : ℕ} {π : List ℤ} (h : SValid n π) :
    ChordDiagram (2 * n + 2) (gray n π) := by
  refine ⟨by omega, matching_gray h, fun S hG hE ⟨x0, hx0, hSx0⟩ x hx => ?_⟩
  -- the set of values whose position is in `S`
  let V : ℕ → Prop := fun v => S (pos n π v)
  have hVblk : ∀ v, v < 2 * n + 2 → V v → V (blk v) := fun v hv hV => by
    simpa only [gray, img_pos h hv] using hG (pos n π v) (pos_lt h hv) hV
  have hVptn : ∀ v, 1 ≤ v → v ≤ 2 * n → V v →
      V (if v % 2 = 1 then v + 1 else v - 1) := by
    intro v h1 h2 hV
    have hv : v < 2 * n + 2 := by omega
    have hi := img_pos h hv
    have hp : pos n π v ≠ 0 ∧ pos n π v ≠ 2 * n + 1 := by
      constructor <;> intro e <;> simp only [e, img_zero h, img_last h] at hi <;> omega
    have hlt := pos_lt h hv
    have he : elt (2 * n + 2) (pos n π v) < 2 * n + 2 := by unfold elt; split_ifs <;> omega
    have e := img_elt h (p := pos n π v) (by omega) (by omega)
    rw [hi] at e
    simpa only [V, ← e, pos_img h he] using hE (pos n π v) hlt hV
  -- neighbouring values are partners under one of the two maps, so all are reached or none is
  have hV0 : ∀ w, w ≤ 2 * n + 1 → (V w ↔ V 0) := by
    intro w hw
    induction w with
    | zero => rfl
    | succ w ih =>
      rw [← ih (by omega)]
      rcases Nat.mod_two_eq_zero_or_one w with hp | hp
      · have hp' : (w + 1) % 2 ≠ 0 := by omega
        exact ⟨by simpa [blk_eq, hp'] using hVblk (w + 1) (by omega),
          by simpa [blk_eq, hp] using hVblk w (by omega)⟩
      · have hp' : (w + 1) % 2 ≠ 1 := by omega
        exact ⟨by simpa [hp'] using hVptn (w + 1) (by omega) (by omega),
          by simpa [hp] using hVptn w (by omega) (by omega)⟩
  have hS : ∀ y, y < 2 * n + 2 → (S y ↔ V 0) := fun y hy => by
    simpa only [V, pos_img h hy] using hV0 (img n π y) (Nat.le_of_lt_succ (img_lt h hy))
  exact (hS x hx).2 ((hS x0 hx0).1 hSx0)

/-- **The orbits of the cycle step stay inside components.** Every step goes from a position to the
other end of its black edge, whose chords are in one component (`black_edge_conn`), and then along
a gray chord. -/
theorem conn_of_reach {n : ℕ} {π : List ℤ} (h : SValid n π) {x y : ℕ} (hx : x < 2 * n + 2)
    (hr : y ∈ forwardOrbit (cycleStep n π) x) : Conn (2 * n + 2) (gray n π) x y := by
  have hD := chordDiagram_gray h
  obtain ⟨k, rfl⟩ := Function.mem_forwardOrbit.mp hr
  clear hr
  induction k generalizing x with
  | zero => exact Relation.ReflTransGen.refl
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    have hb := black_edge_conn hD (s := x / 2) (by omega)
    have h1 : Conn (2 * n + 2) (gray n π) x (blk x) := by
      rw [blk_eq]
      split_ifs with hev
      · rwa [show 2 * (x / 2) = x by omega] at hb
      · rw [show 2 * (x / 2) + 1 = x by omega, show 2 * (x / 2) = x - 1 by omega] at hb
        exact hb.symm hD.matching
    exact (h1.partner' hD.matching (blk_lt hD.even hx)).trans (ih ((permOn_cycleStep h).lt x hx))

end Cslib.Bioinformatics.Rearrangement.HannenhalliPevzner
