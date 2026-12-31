/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.HPFolding3D.Internal.Runs
import CSLibExt.Complexity.NPComplete.HPFolding3D.Internal.Line
import Mathlib.Tactic

/-!
# A folding gives a packing

The three long runs leave one edge of the cube to the items and the separators. The first separator
is near one end of this edge and the last one near the other end, and consecutive separators are
close to each other. So the `p + 1` separators leave `p` gaps with room for one bin each.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.HPFolding3D.Internal

open StatMech.Lattice Finset

/- The items can be divided among the bins: `g i` is the bin of item `i`. -/
def Packs (d : Data) : Prop :=
  ∃ g : ℕ → ℕ, (∀ i < d.items.length, g i < d.p) ∧
    ∀ b < d.p, ∑ i ∈ (range d.items.length).filter (g · = b), d.items.getD i 0 = d.target

namespace Data

variable (d : Data)

private theorem length_blocks : d.blocks.length = d.items.length + d.p + 4 := by
  simp [blocks]; omega

private theorem blocks_item {i : ℕ} (hi : i < d.items.length) :
    d.blocks.getD i (0, 0) = (d.scale * d.items.getD i 0, d.far) := by
  rw [blocks, List.getD_append _ _ _ _ (by simpa using hi)]
  simp [List.getD, hi]

private theorem blocks_right (i : ℕ) : d.blocks.getD (d.items.length + i) (0, 0) =
    ((3 * d.inner + 2, d.entry) :: (List.replicate d.p (2, d.gap) ++
      [(2, d.entry), (3 * d.inner + 2, d.inner), (5 * d.inner + 4, 1)])).getD i (0, 0) := by
  rw [blocks, List.getD_append_right _ _ _ _ (by simp)]
  simp

private theorem blocks_first : d.blocks.getD d.items.length (0, 0) = (3 * d.inner + 2, d.entry) :=
  d.blocks_right 0

private theorem blocks_separator {k : ℕ} (hk : k < d.p) :
    d.blocks.getD (d.items.length + 1 + k) (0, 0) = (2, d.gap) := by
  rw [Nat.add_assoc, d.blocks_right, Nat.add_comm 1 k, List.getD_cons_succ,
    List.getD_append _ _ _ _ (by simpa using hk)]
  simp [List.getD, hk]

private theorem blocks_end (k : ℕ) : d.blocks.getD (d.items.length + 1 + d.p + k) (0, 0) =
    [(2, d.entry), (3 * d.inner + 2, d.inner), (5 * d.inner + 4, 1)].getD k (0, 0) := by
  rw [show d.items.length + 1 + d.p + k = d.items.length + (d.p + k + 1) by omega, d.blocks_right,
    List.getD_cons_succ, List.getD_append_right _ _ _ _ (by simp)]
  simp

private theorem blocks_last : d.blocks.getD (d.items.length + 1 + d.p) (0, 0) = (2, d.entry) :=
  d.blocks_end 0

private theorem blocks_second : d.blocks.getD (d.items.length + 1 + d.p + 1) (0, 0) =
    (3 * d.inner + 2, d.inner) := d.blocks_end 1

private theorem blocks_third : d.blocks.getD (d.items.length + 1 + d.p + 2) (0, 0) =
    (5 * d.inner + 4, 1) := d.blocks_end 2

/- The place of the second long run in the string. -/
private theorem start_second : start d.blocks (d.items.length + 1 + d.p + 1) =
    start d.blocks d.items.length + 3 * (3 * d.inner + 2) + 2 * d.entry + 6 +
      d.p * (d.gap + 6) := by
  have hl := d.length_blocks
  have h (k : ℕ) (hk : k ≤ d.p) : start d.blocks (d.items.length + 1 + k) =
      start d.blocks d.items.length + 3 * (3 * d.inner + 2) + d.entry + k * (d.gap + 6) := by
    induction k with
    | zero =>
      rw [Nat.add_zero, start_succ _ (by omega), d.blocks_first]
      simp
    | succ k ih =>
      rw [← Nat.add_assoc, start_succ _ (by omega), d.blocks_separator hk, ih (by omega)]
      ring
  rw [start_succ _ (by omega), d.blocks_last, h _ le_rfl]
  ring

end Data

private theorem adj_parity {x y : Site 3} (h : (hypercubicLattice 3).Adj x y) :
    2 ∣ ∑ l, x l - ∑ l, y l - 1 := by
  have h : ∑ l, (x l - y l).natAbs = 1 := h
  rw [Fin.sum_univ_three] at h
  rw [Fin.sum_univ_three, Fin.sum_univ_three]
  omega

private theorem dist_le (x y z : Site 3) :
    ∑ l, (x l - z l).natAbs ≤ ∑ l, (y l - x l).natAbs + ∑ l, (y l - z l).natAbs := by
  rw [← sum_add_distrib]
  exact sum_le_sum fun l _ => by omega

/- **A folding with the required number of contacts gives a packing.** -/
theorem unpack {d : Data} (hv : Valid d) {F : ℕ → Site 3} (hF : Traces d.side d.chain F) :
    Packs d := by
  set r : ℕ → ℕ → Site 3 := fun b i => F (start d.blocks b + 3 * i + 1)
  have hside : d.side = d.inner + 2 := rfl
  have hU := inner_pos d
  have h : Threads d.side d.blocks r := threads (by omega) hF
  have hl := d.length_blocks
  set n := d.items.length
  set p := d.p
  -- The three long runs.
  let ix : Fin 3 → ℕ := ![n, n + 1 + p + 1, n + 1 + p + 2]
  let c : Fin 3 → ℕ := ![2, 2, 4]
  have hix (k) : ix k < d.blocks.length := by fin_cases k <;> simp [ix, hl] <;> omega
  have hsize (k) : (d.blocks.getD (ix k) (0, 0)).1 = c k * (d.side - 1) + (d.side - 2) := by
    fin_cases k
    · change (d.blocks.getD n (0, 0)).1 = 2 * _ + _
      rw [d.blocks_first]; dsimp only; omega
    · change (d.blocks.getD (n + 1 + p + 1) (0, 0)).1 = 2 * _ + _
      rw [d.blocks_second]; dsimp only; omega
    · change (d.blocks.getD (n + 1 + p + 2) (0, 0)).1 = 4 * _ + _
      rw [d.blocks_third]; dsimp only; omega
  have hL : Long d.side c fun k => r (ix k) := by
    refine ⟨by simp [Fin.sum_univ_three, c], fun k i hi => ?_, fun k i hi => ?_,
      fun k i k' i' hi hi' he => ?_⟩
    · rw [← hsize] at hi
      exact ⟨h.cube _ _ (hix k) hi, h.edge _ _ (hix k) hi⟩
    · rw [← hsize] at hi
      exact h.step _ _ (hix k) hi
    · rw [← hsize] at hi hi'
      obtain ⟨h₁, h₂⟩ := h.inj _ _ _ _ (hix k) hi (hix k') hi' he
      refine ⟨?_, h₂⟩
      fin_cases k <;> fin_cases k' <;> simp [ix] at h₁ ⊢ <;> omega
  obtain ⟨⟨a, u, v⟩, hfree, hnot⟩ := hL.free_edge (by omega)
  -- The other beads are on the free edge.
  have hon (b i : ℕ) (hb : b < d.blocks.length) (hi : i < (d.blocks.getD b (0, 0)).1)
      (hne : ∀ k, ix k ≠ b) : On d.side (a, u, v) (r b i) := by
    refine hfree _ ⟨h.cube _ _ hb hi, h.edge _ _ hb hi⟩ fun k j hj he => ?_
    rw [← hsize] at hj
    exact hne k (h.inj _ _ _ _ (hix k) hj hb hi he).1
  have hsep (k : ℕ) (hk : k ≤ p) : (d.blocks.getD (n + 1 + k) (0, 0)).1 = 2 := by
    rcases Nat.lt_or_eq_of_le hk with hk | rfl
    · rw [d.blocks_separator hk]
    · rw [d.blocks_last]
  have hw (k i : ℕ) (hk : k ≤ p) (hi : i < 2) : On d.side (a, u, v) (r (n + 1 + k) i) :=
    hon _ _ (by omega) (by rw [hsep k hk]; exact hi) fun l => by
      fin_cases l <;> simp [ix] <;> omega
  have hz (i j : ℕ) (hi : i < n) (hj : j < d.scale * d.items.getD i 0) :
      On d.side (a, u, v) (r i j) :=
    hon _ _ (by omega) (by rw [d.blocks_item hi]; exact hj) fun l => by
      fin_cases l <;> simp [ix] <;> omega
  have along {x y : Site 3} (hx : On d.side (a, u, v) x) (hy : On d.side (a, u, v) y) :
      ∑ l, (x l - y l).natAbs = (x a - y a).natAbs := by
    have h₁ : x (a + 1) = y (a + 1) := hx.left.trans hy.left.symm
    have h₂ : x (a + 2) = y (a + 2) := hx.right.trans hy.right.symm
    rw [sum_axes a, h₁, h₂]
    simp
  have hS : d.scale = 2 * d.depth + 4 := rfl
  have hH : 8 ≤ d.depth := by unfold Data.depth; omega
  have hsum : 0 < d.items.sum := hv.total ▸ Nat.mul_pos hv.bins hv.target_pos
  have hUS : 2 * d.depth + 8 ≤ d.inner := by
    have : d.scale * 1 ≤ d.scale * d.items.sum := Nat.mul_le_mul_left _ hsum
    have := hv.bins
    unfold Data.inner
    omega
  -- Let a corner that is not on the line of the free edge be hardly farther from a site of this
  -- edge than the edge is long. Then the two differ little along the edge.
  have far {x q : Site 3} (hx : Corner d.side x)
      (hxn : ¬(x (a + 1) = bit d.side u ∧ x (a + 2) = bit d.side v)) (hq : On d.side (a, u, v) q)
      (hd : ∑ l, (x l - q l).natAbs ≤ 2 * d.depth + d.inner + 4) :
      (x a - q a).natAbs ≤ 2 * d.depth + 3 ∧
        2 ∣ ∑ l, x l - (x a + q (a + 1) + q (a + 2) + (d.inner + 1)) := by
    have h₁ : q (a + 1) = bit d.side u := hq.left
    have h₂ : q (a + 2) = bit d.side v := hq.right
    rw [sum_axes a] at hd ⊢
    have h₃ := hx (a + 1)
    have h₄ := hx (a + 2)
    unfold Extreme at h₃ h₄
    unfold bit at *
    rw [← h₁, ← h₂] at hxn
    generalize x (a + 1) = x₁ at *
    generalize x (a + 2) = x₂ at *
    generalize q (a + 1) = q₁ at *
    generalize q (a + 2) = q₂ at *
    split_ifs at h₁ h₂ <;> omega
  -- The corners at the two ends of the walk through the separators.
  obtain ⟨x, hx, hxa, hxn⟩ := hL.end_corner (by omega) hnot (k := 0) (.inr rfl)
  obtain ⟨y, hy, hya, hyn⟩ := hL.end_corner (by omega) hnot (k := 1) (.inl rfl)
  change (hypercubicLattice 3).Adj (r n (2 * (d.side - 1) + (d.side - 3))) x at hxa
  change (hypercubicLattice 3).Adj (r (n + 1 + p + 1) 0) y at hya
  rw [show 2 * (d.side - 1) + (d.side - 3) = 3 * d.inner + 1 by omega] at hxa
  have hxd : ∑ l, (x l - r (n + 1) 0 l).natAbs ≤ 2 * d.depth + d.inner + 4 := by
    refine (dist_le _ (r n (3 * d.inner + 1)) _).trans ?_
    have h₁ : ∑ l, (r n (3 * d.inner + 1) l - x l).natAbs = 1 := hxa
    have h₂ := h.link n (3 * d.inner + 1) (by omega) (by rw [d.blocks_first])
      (by rw [hsep 0 (Nat.zero_le _)]; omega)
    rw [d.blocks_first] at h₂
    unfold Data.entry at h₂
    dsimp only at h₂
    rw [h₁]
    omega
  have hyd : ∑ l, (y l - r (n + 1 + p) 1 l).natAbs ≤ 2 * d.depth + d.inner + 4 := by
    refine (dist_le _ (r (n + 1 + p + 1) 0) _).trans ?_
    have h₁ : ∑ l, (r (n + 1 + p + 1) 0 l - y l).natAbs = 1 := hya
    have h₂ := h.link (n + 1 + p) 1 (by omega) (hsep p le_rfl)
      (by rw [d.blocks_second]; dsimp only; omega)
    rw [d.blocks_last] at h₂
    unfold Data.entry at h₂
    dsimp only at h₂
    have h₃ : ∑ l, (r (n + 1 + p + 1) 0 l - r (n + 1 + p) 1 l).natAbs =
        ∑ l, (r (n + 1 + p) 1 l - r (n + 1 + p + 1) 0 l).natAbs :=
      sum_congr rfl fun l _ => by omega
    rw [h₁, h₃]
    omega
  have hw₀ := hw 0 0 (Nat.zero_le _) (by omega)
  have hw₁ := hw p 1 le_rfl (by omega)
  obtain ⟨hxw, hxp⟩ := far hx hxn hw₀ hxd
  obtain ⟨hyw, hyp⟩ := far hy hyn hw₁ hyd
  -- By parity they lie at different ends of the free edge.
  have hst : start d.blocks (n + 1 + p + 1) = start d.blocks n + 3 * (3 * d.inner + 2) +
      2 * d.entry + 6 + p * (d.gap + 6) := d.start_second
  have hne : x a ≠ y a := by
    intro he
    have h₁ := h.parity n (3 * d.inner + 1) (n + 1 + p + 1) 0 (by omega)
      (by rw [d.blocks_first]; dsimp only; omega) (by omega)
      (by rw [d.blocks_second]; dsimp only; omega) (by rw [hst]; omega)
    have h₂ := adj_parity hxa
    have h₃ := adj_parity hya
    have h₄ : r (n + 1) 0 (a + 1) = r (n + 1 + p) 1 (a + 1) := hw₀.left.trans hw₁.left.symm
    have h₅ : r (n + 1) 0 (a + 2) = r (n + 1 + p) 1 (a + 2) := hw₀.right.trans hw₁.right.symm
    obtain ⟨g, hg⟩ : 2 ∣ d.gap := by
      have : 2 ∣ d.scale * d.target := Dvd.dvd.mul_right (by omega) _
      unfold Data.gap
      omega
    have h₆ : p * (d.gap + 6) = 2 * (p * (g + 3)) := by rw [hg]; ring
    rw [hst, h₆] at h₁
    push_cast at h₁
    simp only [Nat.add_zero] at hxp hyp
    rw [h₄, h₅] at hxp
    omega
  have hstep (k : ℕ) (hk : k ≤ p) : (r (n + 1 + k) 0 a - r (n + 1 + k) 1 a).natAbs = 1 := by
    rw [← along (hw k 0 hk (by omega)) (hw k 1 hk (by omega))]
    exact h.step (n + 1 + k) 0 (by omega) (by rw [hsep k hk]; omega)
  have line : Line n p d.target d.scale d.inner (fun i => d.items.getD i 0) (fun i j => r i j a)
      fun k => r (n + 1 + k) 0 a := by
    have hx' := hx a
    have hy' := hy a
    unfold Extreme at hx' hy'
    have hp := hstep p le_rfl
    constructor
    · intro i hi
      rw [List.getD_eq_getElem _ _ hi]
      exact hv.pos _ (List.getElem_mem hi)
    · intro i hi j hj
      have h₁ := (hz i j hi hj).pos
      have h₂ := (hz i j hi hj).lt
      dsimp only at h₁ h₂ ⊢
      omega
    · intro i hi j hj
      rw [← along (hz i j hi (by omega)) (hz i (j + 1) hi hj)]
      exact h.step i j (by omega) (by rw [d.blocks_item hi]; exact hj)
    · intro i j i' j' hi hj hi' hj' he
      exact h.inj _ _ _ _ (by omega) (by rw [d.blocks_item hi]; exact hj) (by omega)
        (by rw [d.blocks_item hi']; exact hj') ((hz i j hi hj).eq_of_pos (hz i' j' hi' hj') he)
    · intro i hi j hj k hk he
      have := (h.inj i j (n + 1 + k) 0 (by omega) (by rw [d.blocks_item hi]; exact hj) (by omega)
        (by rw [hsep k hk]; omega)
        ((hz i j hi hj).eq_of_pos (hw k 0 hk (by omega)) he)).1
      omega
    · intro k k' hk hk' he
      have := (h.inj (n + 1 + k) 0 (n + 1 + k') 0 (by omega) (by rw [hsep k hk]; omega) (by omega)
        (by rw [hsep k' hk']; omega)
        ((hw k 0 hk (by omega)).eq_of_pos (hw k' 0 hk' (by omega)) he)).1
      omega
    · intro k hk
      have h₁ := hstep k hk.le
      have h₂ := h.link (n + 1 + k) 1 (by omega) (hsep k hk.le)
        (by rw [Nat.add_assoc (n + 1), hsep (k + 1) hk]; omega)
      rw [d.blocks_separator hk, Nat.add_assoc (n + 1),
        along (hw k 1 hk.le (by omega)) (hw (k + 1) 0 hk (by omega))] at h₂
      unfold Data.gap at h₂
      dsimp only at h₂ ⊢
      have := Nat.zero_le (d.scale * d.target)
      omega
    · rcases hx' with hx' | hx'
      · exact ⟨0, Nat.zero_le _, by omega⟩
      · exact ⟨p, le_rfl, by omega⟩
    · rcases hx' with hx' | hx'
      · exact ⟨p, le_rfl, by omega⟩
      · exact ⟨0, Nat.zero_le _, by omega⟩
    · rw [← hv.total, sum_range, ← Fin.sum_univ_getElem]
      exact sum_congr rfl fun i _ => List.getD_eq_getElem _ _ i.2
  exact line.packs (by omega)

end MetaMathlibExt.Complexity.NPComplete.HPFolding3D.Internal
