/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.MinimumCutLinearArrangementPlanarMaxDegreeThree.Wall
import CSLibExt.Complexity.NPComplete.MinimumCutLinearArrangementTwoSubdivisionPlanarSatDecPolyManyOneRedMinimumCutLinearArrangementTwoSubdivisionPlanar
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Chapter 3. From a weighted layout to a layout of the thickening

Under the hypotheses `T.Good K`, take injective positions of the weighted graph with every
weighted cut at most `K`. The walls
are laid out one after another in the order of the positions. Inside a wall the columns are
swept one at a time, each from the inner ring outwards, starting after the column where the
running sum of the signed ports is largest (a port counts `-1` when its lane goes to an
earlier wall, `+1` otherwise; `cycle_rotation`). Then every partial sum is at most the larger
of `0` and the total, so at most `lam` times the larger of the two weighted cuts beside the
wall's vertex cross from lanes, and at most `2 W + 1` edges of the wall itself cross: one ring
edge per ring inside the current column or between it and a neighbouring column, one per ring
closing the cylinder, and one radial edge.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.MinimumCutLinearArrangementPlanarMaxDegreeThree
namespace Internal

open Finset
open MetaMathlibExt.Complexity.NPComplete.MinimumCutLinearArrangementTwoSubdivisionPlanar
  (keys_feasible)

-- The cycle lemma: some rotation of a cyclic sequence of integers has all its partial sums at
-- most the larger of 0 and the total.
private theorem cycle_rotation (L : ℕ) (hL : 0 < L) (s : ℕ → ℤ) :
    ∃ t < L, ∀ k ≤ L, ∑ i ∈ range k, s ((t + i) % L) ≤ max 0 (∑ i ∈ range L, s i) := by
  set F : ℕ → ℤ := fun n => ∑ i ∈ range n, s (i % L) with hF
  obtain ⟨t, ht, hmax⟩ := Finset.exists_max_image (range L) F ⟨0, mem_range.mpr hL⟩
  have ht' := mem_range.mp ht
  have hD : ∑ i ∈ range L, s i = F L :=
    sum_congr rfl fun i hi => by rw [Nat.mod_eq_of_lt (mem_range.mp hi)]
  have hwrap : ∀ n, F (L + n) = F L + F n := fun n => by
    simp only [hF]
    rw [Finset.sum_range_add]
    simp only [Nat.add_mod_left]
  have h0 : 0 ≤ F t := by simpa [hF] using hmax 0 (mem_range.mpr hL)
  refine ⟨t, ht', fun k hk => ?_⟩
  have hsum : ∑ i ∈ range k, s ((t + i) % L) = F (t + k) - F t := by
    simp only [hF]
    rw [Finset.sum_range_add]
    ring
  rw [hsum, hD]
  rcases Nat.lt_or_ge (t + k) L with h | h
  · have := hmax _ (mem_range.mpr h)
    exact le_max_of_le_left (by linarith)
  · obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le h
    have := hmax n (mem_range.mpr (by omega))
    rw [hn, hwrap]
    exact le_max_of_le_right (by linarith)

/-! ### Rotated columns -/

-- The rank of column `c` when a wall of `L` columns is swept from column `t` on.
private def rot (L t c : ℕ) : ℕ := (c + L - t) % L

private theorem rot_lt {L t c : ℕ} (hL : 0 < L) : rot L t c < L := Nat.mod_lt _ hL

private theorem rot_eq {L t c : ℕ} (ht : t < L) (hc : c < L) :
    rot L t c = if t ≤ c then c - t else c + L - t := by
  unfold rot
  rw [mod_two_lt (by omega)]
  split_ifs <;> omega

private theorem eq_add_iff {L t c k : ℕ} (ht : t < L) (hc : c < L) (hk : k < L) :
    c = (t + k) % L ↔ rot L t c = k := by
  rw [rot_eq ht hc, mod_two_lt (by omega)]
  split_ifs <;> omega

private theorem rot_inj {L t c d : ℕ} (ht : t < L) (hc : c < L) (hd : d < L)
    (h : rot L t c = rot L t d) : c = d := by
  rw [rot_eq ht hc, rot_eq ht hd] at h
  split_ifs at h <;> omega

private theorem rot_succ {L t c : ℕ} (ht : t < L) (hc : c < L) :
    rot L t ((c + 1) % L) = if rot L t c + 1 < L then rot L t c + 1 else 0 := by
  have h1 : (c + 1) % L < L := Nat.mod_lt _ (by omega)
  rw [rot_eq ht h1, rot_eq ht hc]
  rcases Nat.lt_or_ge (c + 1) L with h | h
  · rw [Nat.mod_eq_of_lt h]
    split_ifs <;> omega
  · have : c + 1 = L := by omega
    rw [this, Nat.mod_self]
    split_ifs <;> omega

/-! ### Counting -/

private theorem countP_range (p : ℕ → Bool) (n : ℕ) :
    (List.range n).countP p = ∑ i ∈ range n, if p i then 1 else 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.countP_append, ih, sum_range_succ, List.countP_singleton]

private theorem countP_flatMap_range {α : Type} (p : α → Bool) (f : ℕ → List α) (n : ℕ) :
    ((List.range n).flatMap f).countP p = ∑ i ∈ range n, (f i).countP p := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append, List.countP_append, ih, sum_range_succ]
    simp

private theorem sum_ite_le_one {α : Type} (s : Finset α) (p : α → Prop) [DecidablePred p]
    (h : ∀ a ∈ s, ∀ b ∈ s, p a → p b → a = b) : ∑ a ∈ s, (if p a then 1 else 0) ≤ 1 := by
  rw [← Finset.card_filter]
  refine Finset.card_le_one.mpr fun a ha b hb => ?_
  rw [mem_filter] at ha hb
  exact h a ha.1 b hb.1 ha.2 hb.2

private theorem ite_add_ite_le {p₁ p₂ p₃ p₄ : Prop} [Decidable p₁] [Decidable p₂] [Decidable p₃]
    [Decidable p₄] (h₁ : p₁ → p₃) (h₂ : p₂ → p₃ ∨ p₄) (h : p₁ → p₂ → p₄) :
    (if p₁ then 1 else 0) + (if p₂ then 1 else 0) ≤
      (if p₃ then 1 else 0) + (if p₄ then 1 else 0) := by
  by_cases a : p₁ <;> by_cases b : p₂ <;> by_cases c : p₃ <;> by_cases d : p₄ <;> simp_all

/-! ### One wall -/

-- The rank of the vertex `(c, r, b)` of a wall with `L` columns swept from column `t` on.
private def slot (W L t c r b : ℕ) : ℕ := 2 * (W * rot L t c + r) + b

private theorem slot_lt {W L t c r b : ℕ} (hL : 0 < L) (hr : r < W) (hb : b < 2) :
    slot W L t c r b < 2 * W * L := by
  unfold slot
  have h : W * (rot L t c + 1) ≤ W * L := Nat.mul_le_mul_left _ (rot_lt hL)
  rw [Nat.mul_succ] at h
  have : 2 * W * L = 2 * (W * L) := by ring
  omega

-- Two ranks in the same window of length `W` agree.
private theorem window_unique {W k k' a : ℕ} (h1 : W * k ≤ a) (h2 : a < W * k + W)
    (h1' : W * k' ≤ a) (h2' : a < W * k' + W) : k = k' := by
  rcases Nat.lt_trichotomy k k' with h | h | h
  · have := Nat.mul_le_mul_left W (Nat.succ_le_of_lt h)
    rw [Nat.mul_succ] at this
    omega
  · exact h
  · have := Nat.mul_le_mul_left W (Nat.succ_le_of_lt h)
    rw [Nat.mul_succ] at this
    omega

-- At most two edges of one ring cross: one between consecutive ranks and one closing the ring.
private theorem ring_cross {W L t r : ℕ} (q : ℕ) (ht : t < L) (hr : r < W) :
    ∑ c ∈ range L,
      ((if (slot W L t c r 0 ≤ q ∧ q < slot W L t c r 1) ∨
            (slot W L t c r 1 ≤ q ∧ q < slot W L t c r 0) then 1 else 0) +
        (if (slot W L t c r 1 ≤ q ∧ q < slot W L t ((c + 1) % L) r 0) ∨
            (slot W L t ((c + 1) % L) r 0 ≤ q ∧ q < slot W L t c r 1) then 1 else 0)) ≤ 2 := by
  have hle : ∀ c ∈ range L,
      ((if (slot W L t c r 0 ≤ q ∧ q < slot W L t c r 1) ∨
            (slot W L t c r 1 ≤ q ∧ q < slot W L t c r 0) then 1 else 0) +
        (if (slot W L t c r 1 ≤ q ∧ q < slot W L t ((c + 1) % L) r 0) ∨
            (slot W L t ((c + 1) % L) r 0 ≤ q ∧ q < slot W L t c r 1) then 1 else 0)) ≤
      (if 2 * (W * rot L t c + r) ≤ q ∧ q < 2 * (W * rot L t c + r) + 2 * W then 1 else 0) +
        (if rot L t c + 1 = L then 1 else 0) := by
    intro c hc
    have hc := mem_range.mp hc
    have h1 := rot_lt (t := t) (c := c) (show 0 < L by omega)
    have h2 := rot_succ ht hc
    by_cases h : rot L t c + 1 < L
    · rw [ite_eq_left h] at h2
      refine ite_add_ite_le ?_ ?_ ?_ <;> simp only [slot, h2, Nat.mul_add, Nat.mul_one] <;> omega
    · rw [ite_eq_right h] at h2
      refine ite_add_ite_le ?_ ?_ ?_ <;> simp only [slot, h2, Nat.mul_zero] <;> omega
  refine (sum_le_sum hle).trans ?_
  rw [sum_add_distrib]
  refine Nat.add_le_add (sum_ite_le_one _ _ fun c hc d hd h h' => ?_)
    (sum_ite_le_one _ _ fun c hc d hd h h' => ?_)
  · refine rot_inj ht (mem_range.mp hc) (mem_range.mp hd) ?_
    exact window_unique (W := W) (a := q / 2 - r) (by omega) (by omega) (by omega) (by omega)
  · exact rot_inj ht (mem_range.mp hc) (mem_range.mp hd) (by omega)

-- At most one radial edge crosses.
private theorem radial_cross {W L t : ℕ} (q : ℕ) (ht : t < L) :
    ∑ c ∈ range L, ∑ r ∈ range (W - 1),
      (if (slot W L t c r 1 ≤ q ∧ q < slot W L t c (r + 1) 0) ∨
          (slot W L t c (r + 1) 0 ≤ q ∧ q < slot W L t c r 1) then 1 else 0) ≤ 1 := by
  rw [← Finset.sum_product']
  refine sum_ite_le_one _ (fun x : ℕ × ℕ => (slot W L t x.1 x.2 1 ≤ q ∧
    q < slot W L t x.1 (x.2 + 1) 0) ∨ (slot W L t x.1 (x.2 + 1) 0 ≤ q ∧
      q < slot W L t x.1 x.2 1)) ?_
  rintro ⟨c, r⟩ hx ⟨d, r'⟩ hy h h'
  simp only [mem_product, mem_range] at hx hy
  simp only [slot] at h h'
  have h1 : rot L t c = rot L t d :=
    window_unique (W := W) (a := q / 2) (by omega) (by omega) (by omega) (by omega)
  have h2 := rot_inj ht hx.1 hy.1 h1
  subst h2
  have : r = r' := by omega
  rw [this]

/-! ### Lanes at a wall -/

-- One lane: whether it crosses, in terms of the cut before the wall at position `P` and of the
-- signs of its ports among the swept columns.
private theorem lane_cross {P p₀ p₁ : ℕ} (hP : 1 ≤ P) (hne : ¬(p₀ = P ∧ p₁ = P)) (i₀ i₁ : Prop)
    [Decidable i₀] [Decidable i₁] :
    (if ((p₀ < P ∨ p₀ = P ∧ i₀) ∧ ¬(p₁ < P ∨ p₁ = P ∧ i₁)) ∨
        ((p₁ < P ∨ p₁ = P ∧ i₁) ∧ ¬(p₀ < P ∨ p₀ = P ∧ i₀)) then (1 : ℤ) else 0) =
      (if (p₀ ≤ P - 1 ∧ P - 1 < p₁) ∨ (p₁ ≤ P - 1 ∧ P - 1 < p₀) then 1 else 0) +
        ((if p₀ = P ∧ i₀ then (if p₁ < P then -1 else 1) else 0) +
          (if p₁ = P ∧ i₁ then (if p₀ < P then -1 else 1) else 0)) := by
  by_cases h₀ : i₀ <;> by_cases h₁ : i₁ <;>
    simp only [h₀, h₁, and_true, and_false, or_false, ite_false] <;> split_ifs <;> omega

-- The sum over the first `j` swept columns picks a port when its rank is below `j`.
private theorem sum_port {L t c j : ℕ} (ht : t < L) (hj : j ≤ L) (Q : Prop) [Decidable Q]
    (hc : Q → c < L) (x : ℤ) :
    ∑ k ∈ range j, (if Q ∧ c = (t + k) % L then x else 0) =
      if Q ∧ rot L t c < j then x else 0 := by
  by_cases hQ : Q
  · have : ∀ k ∈ range j, (if Q ∧ c = (t + k) % L then x else 0) =
        if rot L t c = k then x else 0 := fun k hk => by
      simp only [hQ, true_and, eq_add_iff ht (hc hQ) (lt_of_lt_of_le (mem_range.mp hk) hj)]
    rw [sum_congr rfl this, Finset.sum_ite_eq]
    simp [hQ]
  · simp [hQ]

namespace Thick

variable (T : Thick)

/-! ### Sort keys -/

-- Every vertex number is a vertex `(u, c, r, b)`.
private theorem exists_vx {v : ℕ} (hv : v < T.size) : ∃ x : ℕ × ℕ × ℕ × ℕ,
    (x.1 < T.m ∧ x.2.1 < T.L x.1 ∧ x.2.2.1 < T.W ∧ x.2.2.2 < 2) ∧
      T.vx x.1 x.2.1 x.2.2.1 x.2.2.2 = v := by
  have key : ∀ m, v < T.off m → ∃ u < m, T.off u ≤ v ∧ v < T.off (u + 1) := by
    intro m
    induction m with
    | zero => intro h; simp [off] at h
    | succ m ih =>
      intro h
      rcases Nat.lt_or_ge v (T.off m) with h1 | h1
      · obtain ⟨u, hu, h2⟩ := ih h1
        exact ⟨u, by omega, h2⟩
      · exact ⟨m, by omega, h1, h⟩
  obtain ⟨u, hu, h1, h2⟩ := key T.m hv
  rw [T.off_succ] at h2
  set a := v - T.off u with ha
  have h3 : a / 2 < T.W * T.L u := by
    have : 2 * T.W * T.L u = 2 * (T.W * T.L u) := by ring
    omega
  have hW : 0 < T.W := Nat.pos_of_ne_zero fun h => by simp [h] at h3
  refine ⟨(u, a / 2 / T.W, a / 2 % T.W, a % 2),
    ⟨hu, Nat.div_lt_of_lt_mul h3, Nat.mod_lt _ hW, Nat.mod_lt _ (by omega)⟩, ?_⟩
  simp only [vx]
  rw [Nat.div_add_mod]
  omega

variable (pos t : ℕ → ℕ)

open Classical in
-- The sort key of a vertex: the position of its wall, then its rank inside the wall.
private noncomputable def key (v : ℕ) : ℕ :=
  if h : ∃ x : ℕ × ℕ × ℕ × ℕ, (x.1 < T.m ∧ x.2.1 < T.L x.1 ∧ x.2.2.1 < T.W ∧ x.2.2.2 < 2) ∧
      T.vx x.1 x.2.1 x.2.2.1 x.2.2.2 = v then
    pos h.choose.1 * (T.size + 1) +
      slot T.W (T.L h.choose.1) (t h.choose.1) h.choose.2.1 h.choose.2.2.1 h.choose.2.2.2
  else 0

private theorem key_vx {u c r b : ℕ} (hu : u < T.m) (hc : c < T.L u) (hr : r < T.W)
    (hb : b < 2) :
    T.key pos t (T.vx u c r b) = pos u * (T.size + 1) + slot T.W (T.L u) (t u) c r b := by
  have h : ∃ x : ℕ × ℕ × ℕ × ℕ, (x.1 < T.m ∧ x.2.1 < T.L x.1 ∧ x.2.2.1 < T.W ∧ x.2.2.2 < 2) ∧
      T.vx x.1 x.2.1 x.2.2.1 x.2.2.2 = T.vx u c r b := ⟨(u, c, r, b), ⟨hu, hc, hr, hb⟩, rfl⟩
  unfold key
  rw [dite_eq_left h]
  obtain ⟨⟨_, h2, h3, h4⟩, h5⟩ := h.choose_spec
  obtain ⟨e1, e2, e3, e4⟩ := T.vx_inj h2 h3 h4 hc hr hb h5
  rw [e1, e2, e3, e4]

private theorem slot_lt_size {u c r b : ℕ} (hu : u < T.m) (hc : c < T.L u) (hr : r < T.W)
    (hb : b < 2) (s : ℕ) : slot T.W (T.L u) s c r b < T.size + 1 := by
  have h1 := slot_lt (t := s) (c := c) (show 0 < T.L u by omega) hr hb
  have h2 := T.off_mono (show u + 1 ≤ T.m from hu)
  rw [T.off_succ] at h2
  unfold size
  omega

private theorem le_iff_div {B p s θ : ℕ} (hs : s < B) :
    p * B + s ≤ θ ↔ p < θ / B ∨ p = θ / B ∧ s ≤ θ % B := by
  have h1 := Nat.div_add_mod θ B
  have h2 := Nat.mod_lt θ (show 0 < B by omega)
  rw [Nat.mul_comm] at h1
  rcases Nat.lt_trichotomy p (θ / B) with h | h | h
  · have := Nat.mul_le_mul_right B (Nat.succ_le_of_lt h)
    rw [Nat.succ_mul] at this
    exact ⟨fun _ => Or.inl h, fun _ => by omega⟩
  · subst h
    constructor
    · intro h; exact Or.inr ⟨rfl, by omega⟩
    · rintro (h | ⟨-, h⟩) <;> omega
  · have := Nat.mul_le_mul_right B (Nat.succ_le_of_lt h)
    rw [Nat.succ_mul] at this
    constructor
    · intro h; omega
    · rintro (h | ⟨h, -⟩) <;> omega

-- A vertex is before the cut when its wall is, or its wall is the one at the cut and its rank
-- is small enough.
private theorem key_le {u c r b : ℕ} (hu : u < T.m) (hc : c < T.L u) (hr : r < T.W)
    (hb : b < 2) (θ : ℕ) : T.key pos t (T.vx u c r b) ≤ θ ↔
      pos u < θ / (T.size + 1) ∨
        pos u = θ / (T.size + 1) ∧ slot T.W (T.L u) (t u) c r b ≤ θ % (T.size + 1) := by
  rw [T.key_vx pos t hu hc hr hb]
  exact le_iff_div (T.slot_lt_size hu hc hr hb _)

private theorem key_inj (hpos : ∀ u < T.m, ∀ v < T.m, pos u = pos v → u = v)
    (ht : ∀ u < T.m, t u < T.L u) {v w : ℕ} (hv : v < T.size) (hw : w < T.size)
    (h : T.key pos t v = T.key pos t w) : v = w := by
  obtain ⟨⟨u, c, r, b⟩, ⟨h1, h2, h3, h4⟩, rfl⟩ := T.exists_vx hv
  obtain ⟨⟨u', c', r', b'⟩, ⟨h1', h2', h3', h4'⟩, rfl⟩ := T.exists_vx hw
  simp only at h1 h2 h3 h4 h1' h2' h3' h4' h ⊢
  rw [T.key_vx pos t h1 h2 h3 h4, T.key_vx pos t h1' h2' h3' h4'] at h
  have s1 := T.slot_lt_size h1 h2 h3 h4 (t u)
  have s2 := T.slot_lt_size h1' h2' h3' h4' (t u')
  have e1 : pos u = pos u' := by
    have a1 : (pos u * (T.size + 1) + slot T.W (T.L u) (t u) c r b) / (T.size + 1) =
        (pos u' * (T.size + 1) + slot T.W (T.L u') (t u') c' r' b') / (T.size + 1) := by rw [h]
    rwa [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt s1, Nat.mul_comm,
      Nat.mul_add_div (by omega), Nat.div_eq_of_lt s2] at a1
  have e2 := hpos u h1 u' h1' e1
  subst e2
  have e3 : slot T.W (T.L u) (t u) c r b = slot T.W (T.L u) (t u) c' r' b' := by omega
  simp only [slot] at e3
  have e4 : b = b' := by omega
  have e5 : rot (T.L u) (t u) c = rot (T.L u) (t u) c' :=
    window_unique (W := T.W) (a := T.W * rot (T.L u) (t u) c + r) (by omega) (by omega)
      (by omega) (by omega)
  have e6 := rot_inj (ht u h1) h2 h2' e5
  subst e6 e4
  have : r = r' := by omega
  rw [this]

/-! ### The edges of the walls -/

-- The edges of the walls that cross: at most `2 W + 1`.
private theorem walls_cross (hpos : ∀ u < T.m, ∀ v < T.m, pos u = pos v → u = v)
    (ht : ∀ u < T.m, t u < T.L u) (θ : ℕ) :
    (T.ringEdges ++ T.radialEdges).countP
      (fun e => decide (Apart (T.key pos t) θ e.1 e.2)) ≤ 2 * T.W + 1 := by
  set q := θ % (T.size + 1) with hq
  set P := θ / (T.size + 1) with hP
  set f : ℕ → ℕ := fun u =>
    ∑ c ∈ range (T.L u), ∑ r ∈ range T.W,
      ((if Apart (T.key pos t) θ (T.vx u c r 0) (T.vx u c r 1) then 1 else 0) +
        (if Apart (T.key pos t) θ (T.vx u c r 1) (T.vx u ((c + 1) % T.L u) r 0) then 1 else 0)) +
    ∑ c ∈ range (T.L u), ∑ r ∈ range (T.W - 1),
      (if Apart (T.key pos t) θ (T.vx u c r 1) (T.vx u c (r + 1) 0) then 1 else 0) with hf
  have hcount : (T.ringEdges ++ T.radialEdges).countP
      (fun e => decide (Apart (T.key pos t) θ e.1 e.2)) = ∑ u ∈ range T.m, f u := by
    rw [List.countP_append, ringEdges, radialEdges, countP_flatMap_range, countP_flatMap_range,
      ← sum_add_distrib]
    refine sum_congr rfl fun u _ => ?_
    simp only [hf]
    rw [countP_flatMap_range, countP_flatMap_range]
    congr 1
    · refine sum_congr rfl fun c _ => ?_
      rw [countP_flatMap_range]
      refine sum_congr rfl fun r _ => ?_
      simp only [List.countP_cons, List.countP_nil, decide_eq_true_eq]
      omega
    · refine sum_congr rfl fun c _ => ?_
      rw [List.countP_map, countP_range]
      simp only [Function.comp_apply, decide_eq_true_eq]
  have hap : ∀ u < T.m, ∀ c r b c' r' b', c < T.L u → r < T.W → b < 2 → c' < T.L u → r' < T.W →
      b' < 2 → (Apart (T.key pos t) θ (T.vx u c r b) (T.vx u c' r' b') ↔ pos u = P ∧
        ((slot T.W (T.L u) (t u) c r b ≤ q ∧ q < slot T.W (T.L u) (t u) c' r' b') ∨
          (slot T.W (T.L u) (t u) c' r' b' ≤ q ∧ q < slot T.W (T.L u) (t u) c r b))) := by
    intro u hu c r b c' r' b' h1 h2 h3 h4 h5 h6
    have a1 := T.key_le pos t hu h1 h2 h3 θ
    have a2 := T.key_le pos t hu h4 h5 h6 θ
    rw [← hP, ← hq] at a1 a2
    simp only [apart_iff]
    rw [← not_le, ← not_le, a1, a2]
    omega
  have hzero : ∀ u < T.m, pos u ≠ P → f u = 0 := by
    intro u hu hne
    simp only [hf]
    refine Nat.add_eq_zero_iff.mpr ⟨sum_eq_zero fun c hc => sum_eq_zero fun r hr => ?_,
      sum_eq_zero fun c hc => sum_eq_zero fun r hr => ?_⟩
    · have hc := mem_range.mp hc
      have hr := mem_range.mp hr
      have hc' : (c + 1) % T.L u < T.L u := Nat.mod_lt _ (by omega)
      rw [ite_eq_right fun h => hne ((hap u hu c r 0 c r 1 hc hr two_pos hc hr one_lt_two).mp h).1,
        ite_eq_right fun h => hne ((hap u hu c r 1 _ r 0 hc hr one_lt_two hc' hr two_pos).mp h).1,
        Nat.add_zero]
    · have hc := mem_range.mp hc
      have hr := mem_range.mp hr
      exact ite_eq_right fun h => hne ((hap u hu c r 1 c (r + 1) 0 hc (by omega) one_lt_two hc
        (by omega) two_pos).mp h).1
  have hone : ∀ u < T.m, pos u = P → f u ≤ 2 * T.W + 1 := by
    intro u hu heq
    simp only [hf]
    refine Nat.add_le_add ?_ ?_
    · rw [Finset.sum_comm]
      refine (sum_le_sum fun r hr => (le_of_eq ?_).trans
        (ring_cross (W := T.W) (r := r) q (ht u hu) (mem_range.mp hr))).trans ?_
      · refine sum_congr rfl fun c hc => ?_
        have hc := mem_range.mp hc
        have hr := mem_range.mp hr
        have hc' : (c + 1) % T.L u < T.L u := Nat.mod_lt _ (by omega)
        simp only [hap u hu c r 0 c r 1 hc hr two_pos hc hr one_lt_two,
          hap u hu c r 1 _ r 0 hc hr one_lt_two hc' hr two_pos, heq,
          true_and]
      · rw [sum_const, card_range, smul_eq_mul, Nat.mul_comm]
    · refine (le_of_eq ?_).trans (radial_cross (W := T.W) q (ht u hu))
      refine sum_congr rfl fun c hc => sum_congr rfl fun r hr => ?_
      have hc := mem_range.mp hc
      have hr := mem_range.mp hr
      simp only [hap u hu c r 1 c (r + 1) 0 hc (show r < T.W by omega) one_lt_two hc
        (show r + 1 < T.W by omega) two_pos, heq, true_and]
  rw [hcount]
  by_cases h : ∃ u < T.m, pos u = P
  · obtain ⟨u, hu, heq⟩ := h
    rw [sum_eq_single u (fun v hv hvu => hzero v (mem_range.mp hv) fun h' =>
      hvu (hpos v (mem_range.mp hv) u hu (h'.trans heq.symm)))
      (fun h' => absurd (mem_range.mpr hu) h')]
    exact hone u hu heq
  · push Not at h
    rw [sum_eq_zero fun u hu => hzero u (mem_range.mp hu) (h u (mem_range.mp hu))]
    omega

/-! ### The lanes -/

-- The list of weighted edges by index.
private theorem E_eq : T.E = (List.range T.E.length).map fun i => T.E.getD i (0, 0, 0) := by
  refine List.ext_getElem (by simp) fun i h1 h2 => ?_
  simp [List.getElem?_eq_getElem h1]

private theorem lanes_count (p : ℕ × ℕ → Bool) : T.laneEdges.countP p =
    ∑ i ∈ range T.E.length, ∑ k ∈ range (T.lam * (T.E.getD i (0, 0, 0)).2.2),
      if p (T.lane i k) then 1 else 0 := by
  have h : T.laneEdges = (List.range T.E.length).flatMap fun i =>
      (List.range (T.lam * (T.E.getD i (0, 0, 0)).2.2)).map fun k => T.lane i k := by
    have hz : T.E.zipIdx = (List.range T.E.length).map fun i => (T.E.getD i (0, 0, 0), i) := by
      refine List.ext_getElem (by simp) fun i h1 h2 => ?_
      have h3 : i < T.E.length := by simpa using h1
      simp [List.getElem?_eq_getElem h3]
    rw [laneEdges, hz, List.flatMap_map]
    simp [lane, endWall, endCol]
  rw [h, countP_flatMap_range]
  refine sum_congr rfl fun i _ => ?_
  rw [List.countP_map, countP_range]
  rfl

-- `lam` times a weighted cut counts lanes.
private theorem lam_wcut (J : ℕ) : T.lam * wcut pos T.E J =
    ∑ i ∈ range T.E.length, ∑ _k ∈ range (T.lam * (T.E.getD i (0, 0, 0)).2.2),
      if Apart pos J (T.endWall i 0) (T.endWall i 1) then 1 else 0 := by
  have hsum : ∀ n (g : ℕ → WEdge), ((((List.range n).map g).filter fun e =>
      decide (Apart pos J e.1 e.2.1)).map fun e => e.2.2).sum =
        ∑ i ∈ range n, if Apart pos J (g i).1 (g i).2.1 then (g i).2.2 else 0 := by
    intro n g
    induction n with
    | zero => simp
    | succ n ih =>
      rw [List.range_succ, List.map_append, List.filter_append, List.map_append, List.sum_append,
        ih, sum_range_succ]
      by_cases h : Apart pos J (g n).1 (g n).2.1 <;> simp [h]
  have hE : wcut pos T.E J = ∑ i ∈ range T.E.length,
      if Apart pos J (T.endWall i 0) (T.endWall i 1) then (T.E.getD i (0, 0, 0)).2.2 else 0 := by
    conv_lhs => rw [T.E_eq]
    unfold wcut
    rw [hsum]
    simp [endWall]
  rw [hE, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  split_ifs <;> simp

-- The signed ports of wall `u` at column `c`: `-1` for a lane to an earlier wall, else `1`.
private def sgn (u c : ℕ) : ℤ :=
  ∑ i ∈ range T.E.length, ∑ k ∈ range (T.lam * (T.E.getD i (0, 0, 0)).2.2),
    ((if pos (T.endWall i 0) = pos u ∧ T.endCol i k 0 = c then
        (if pos (T.endWall i 1) < pos u then -1 else 1) else 0) +
      (if pos (T.endWall i 1) = pos u ∧ T.endCol i k 1 = c then
        (if pos (T.endWall i 0) < pos u then -1 else 1) else 0))

variable {T pos}

private theorem ends_facts {K : ℕ} (hG : T.Good K) {i k : ℕ} (hi : i ∈ range T.E.length)
    (hk : k ∈ range (T.lam * (T.E.getD i (0, 0, 0)).2.2)) :
    T.endWall i 0 < T.m ∧ T.endWall i 1 < T.m ∧ T.endWall i 0 ≠ T.endWall i 1 ∧
      T.endCol i k 0 < T.L (T.endWall i 0) ∧ T.endCol i k 1 < T.L (T.endWall i 1) := by
  have hi := mem_range.mp hi
  have hk := mem_range.mp hk
  have h1 := hG.ends (T.E.getD i (0, 0, 0)) (by
    rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem hi)
  refine ⟨h1.1, h1.2.1, h1.2.2, hG.col_lt i k 0 ⟨hi, hk, by omega⟩,
    hG.col_lt i k 1 ⟨hi, hk, by omega⟩⟩

-- The lanes separated when the first `j` columns of wall `u` are swept.
private theorem lanes_swept {K : ℕ} (hG : T.Good K)
    (hpos : ∀ u < T.m, ∀ v < T.m, pos u = pos v → u = v) {u s j : ℕ} (hu : u < T.m)
    (hP : 1 ≤ pos u) (hs : s < T.L u) (hj : j ≤ T.L u) :
    (∑ i ∈ range T.E.length, ∑ k ∈ range (T.lam * (T.E.getD i (0, 0, 0)).2.2),
      if ((pos (T.endWall i 0) < pos u ∨
              pos (T.endWall i 0) = pos u ∧ rot (T.L u) s (T.endCol i k 0) < j) ∧
            ¬(pos (T.endWall i 1) < pos u ∨
              pos (T.endWall i 1) = pos u ∧ rot (T.L u) s (T.endCol i k 1) < j)) ∨
          ((pos (T.endWall i 1) < pos u ∨
              pos (T.endWall i 1) = pos u ∧ rot (T.L u) s (T.endCol i k 1) < j) ∧
            ¬(pos (T.endWall i 0) < pos u ∨
              pos (T.endWall i 0) = pos u ∧ rot (T.L u) s (T.endCol i k 0) < j))
        then (1 : ℤ) else 0) =
      T.lam * wcut pos T.E (pos u - 1) + ∑ k ∈ range j, T.sgn pos u ((s + k) % T.L u) := by
  have h1 : ((T.lam * wcut pos T.E (pos u - 1) : ℕ) : ℤ) =
      ∑ i ∈ range T.E.length, ∑ _k ∈ range (T.lam * (T.E.getD i (0, 0, 0)).2.2),
        if Apart pos (pos u - 1) (T.endWall i 0) (T.endWall i 1) then (1 : ℤ) else 0 := by
    rw [T.lam_wcut pos]
    push_cast
    rfl
  have h2 : ∑ k ∈ range j, T.sgn pos u ((s + k) % T.L u) =
      ∑ i ∈ range T.E.length, ∑ k ∈ range (T.lam * (T.E.getD i (0, 0, 0)).2.2),
        ((if pos (T.endWall i 0) = pos u ∧ rot (T.L u) s (T.endCol i k 0) < j then
            (if pos (T.endWall i 1) < pos u then (-1 : ℤ) else 1) else 0) +
          (if pos (T.endWall i 1) = pos u ∧ rot (T.L u) s (T.endCol i k 1) < j then
            (if pos (T.endWall i 0) < pos u then -1 else 1) else 0)) := by
    unfold sgn
    rw [Finset.sum_comm]
    refine sum_congr rfl fun i hi => ?_
    rw [Finset.sum_comm]
    refine sum_congr rfl fun k hk => ?_
    obtain ⟨e1, e2, -, e4, e5⟩ := ends_facts hG hi hk
    rw [sum_add_distrib]
    congr 1
    · exact sum_port hs hj _ (fun h => hpos _ e1 _ hu h ▸ e4) _
    · exact sum_port hs hj _ (fun h => hpos _ e2 _ hu h ▸ e5) _
  push_cast at h1
  rw [h1, h2, ← sum_add_distrib]
  refine sum_congr rfl fun i hi => ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun k hk => ?_
  obtain ⟨e1, e2, e3, -, -⟩ := ends_facts hG hi hk
  exact lane_cross hP (fun h => e3 (hpos _ e1 _ e2 (h.1.trans h.2.symm))) _ _

-- All columns swept: the signed ports add up to the change of the weighted cut.
private theorem sgn_total {K : ℕ} (hG : T.Good K)
    (hpos : ∀ u < T.m, ∀ v < T.m, pos u = pos v → u = v) {u : ℕ} (hu : u < T.m)
    (hP : 1 ≤ pos u) :
    (T.lam * wcut pos T.E (pos u - 1) : ℤ) + ∑ c ∈ range (T.L u), T.sgn pos u c =
      T.lam * wcut pos T.E (pos u) := by
  have hL : 0 < T.L u := by have := hG.wall_large u hu; omega
  have h := lanes_swept hG hpos hu hP hL le_rfl
  have h0 : ∑ k ∈ range (T.L u), T.sgn pos u ((0 + k) % T.L u) =
      ∑ c ∈ range (T.L u), T.sgn pos u c :=
    sum_congr rfl fun k hk => by rw [Nat.zero_add, Nat.mod_eq_of_lt (mem_range.mp hk)]
  rw [h0] at h
  rw [← h]
  have h1 : ((T.lam * wcut pos T.E (pos u) : ℕ) : ℤ) =
      ∑ i ∈ range T.E.length, ∑ _k ∈ range (T.lam * (T.E.getD i (0, 0, 0)).2.2),
        if Apart pos (pos u) (T.endWall i 0) (T.endWall i 1) then (1 : ℤ) else 0 := by
    rw [T.lam_wcut pos]
    push_cast
    rfl
  push_cast at h1
  rw [h1]
  refine sum_congr rfl fun i _ => sum_congr rfl fun k _ => ?_
  simp only [rot_lt hL, and_true, apart_iff]
  refine if_congr ?_ rfl rfl
  omega

-- The lanes that cross: at most `lam K`.
private theorem lanes_cross {K : ℕ} (hG : T.Good K)
    (hpos : ∀ u < T.m, ∀ v < T.m, pos u = pos v → u = v) (hP : ∀ u, 1 ≤ pos u)
    (hK : ∀ J, wcut pos T.E J ≤ K) (ht : ∀ u < T.m, t u < T.L u ∧ ∀ k ≤ T.L u,
      ∑ i ∈ range k, T.sgn pos u ((t u + i) % T.L u) ≤
        max 0 (∑ i ∈ range (T.L u), T.sgn pos u i)) (θ : ℕ) :
    T.laneEdges.countP (fun e => decide (Apart (T.key pos t) θ e.1 e.2)) ≤ T.lam * K := by
  have hW : 0 < T.W := by have := hG.rings; omega
  set q := θ % (T.size + 1) with hq
  set P := θ / (T.size + 1) with hPd
  -- When the port of column `c` of wall `v` is before the cut.
  have hport : ∀ v < T.m, ∀ c < T.L v, (T.key pos t (T.vx v c (T.W - 1) 1) ≤ θ ↔
      pos v < P ∨ pos v = P ∧ rot (T.L v) (t v) c < min (T.L v) ((q + 1) / (2 * T.W))) := by
    intro v hv c hc
    rw [T.key_le pos t hv hc (by omega) (by omega) θ, ← hPd, ← hq]
    have h1 : slot T.W (T.L v) (t v) c (T.W - 1) 1 ≤ q ↔
        rot (T.L v) (t v) c < min (T.L v) ((q + 1) / (2 * T.W)) := by
      rw [lt_min_iff, and_iff_right (rot_lt (by omega)), ← Nat.succ_le_iff,
        Nat.le_div_iff_mul_le (by omega)]
      unfold slot
      have : (rot (T.L v) (t v) c).succ * (2 * T.W) =
          2 * (T.W * rot (T.L v) (t v) c) + 2 * T.W := by rw [Nat.succ_mul]; ring
      omega
    rw [h1]
  rw [T.lanes_count]
  simp only [decide_eq_true_eq]
  by_cases h : ∃ u < T.m, pos u = P
  · obtain ⟨u, hu, heq⟩ := h
    set j := min (T.L u) ((q + 1) / (2 * T.W)) with hj
    have h1 := lanes_swept hG hpos hu (hP u) (ht u hu).1 (show j ≤ T.L u from min_le_left _ _)
    have h2 := (ht u hu).2 j (min_le_left _ _)
    have h3 := sgn_total hG hpos hu (hP u)
    have h4 : (T.lam * wcut pos T.E (pos u - 1) : ℤ) ≤ T.lam * K := by
      exact_mod_cast Nat.mul_le_mul_left _ (hK _)
    have h5 : (T.lam * wcut pos T.E (pos u) : ℤ) ≤ T.lam * K := by
      exact_mod_cast Nat.mul_le_mul_left _ (hK _)
    have h6 : (T.lam * wcut pos T.E (pos u - 1) : ℤ) +
        ∑ k ∈ range j, T.sgn pos u ((t u + k) % T.L u) ≤ T.lam * K := by
      rcases max_cases (0 : ℤ) (∑ i ∈ range (T.L u), T.sgn pos u i) with h | h <;> linarith
    rw [← h1] at h6
    zify
    refine (le_of_eq ?_).trans h6
    refine sum_congr rfl fun i hi => sum_congr rfl fun k hk => ?_
    obtain ⟨e1, e2, -, e4, e5⟩ := ends_facts hG hi hk
    have a1 : T.key pos t (T.lane i k).1 ≤ θ ↔ pos (T.endWall i 0) < pos u ∨
        pos (T.endWall i 0) = pos u ∧ rot (T.L u) (t u) (T.endCol i k 0) < j := by
      rw [lane, hport _ e1 _ e4, heq]
      refine or_congr_right (and_congr_right fun h => ?_)
      rw [hpos _ e1 _ hu (h.trans heq.symm), hj]
    have a2 : T.key pos t (T.lane i k).2 ≤ θ ↔ pos (T.endWall i 1) < pos u ∨
        pos (T.endWall i 1) = pos u ∧ rot (T.L u) (t u) (T.endCol i k 1) < j := by
      rw [lane, hport _ e2 _ e5, heq]
      refine or_congr_right (and_congr_right fun h => ?_)
      rw [hpos _ e2 _ hu (h.trans heq.symm), hj]
    refine if_congr ?_ rfl rfl
    simp only [apart_iff]
    rw [← not_le, ← not_le, a1, a2]
  · push Not at h
    refine le_trans (le_of_eq ?_) (Nat.mul_le_mul_left _ (hK P))
    rw [T.lam_wcut pos]
    refine sum_congr rfl fun i hi => sum_congr rfl fun k hk => ?_
    obtain ⟨e1, e2, -, e4, e5⟩ := ends_facts hG hi hk
    have n1 := h _ e1
    have n2 := h _ e2
    have a1 : T.key pos t (T.lane i k).1 ≤ θ ↔ pos (T.endWall i 0) ≤ P := by
      rw [lane, hport _ e1 _ e4]; omega
    have a2 : T.key pos t (T.lane i k).2 ≤ θ ↔ pos (T.endWall i 1) ≤ P := by
      rw [lane, hport _ e2 _ e5]; omega
    refine if_congr ?_ rfl rfl
    simp only [apart_iff]
    rw [← not_le, ← not_le, a1, a2, not_le, not_le]

/-! ### The layout -/

variable (T)

-- A weighted layout with cuts at most `K` gives a layout of the thickening with cuts at most
-- `2 W + 1 + lam K`.
theorem upper {K : ℕ} (hG : T.Good K) (h : WLayout T.m T.E K) :
    MinimumCutLinearArrangement.MinimumCutLinearArrangementFeasible (T.inst K) := by
  obtain ⟨pos₀, hinj, hK⟩ := h
  -- Positions from 1 on, so that there is a cut before every wall.
  set pos : ℕ → ℕ := fun u => pos₀ u + 1 with hpos
  have hinj' : ∀ u < T.m, ∀ v < T.m, pos u = pos v → u = v := fun u hu v hv h =>
    hinj u hu v hv (by simpa [hpos] using h)
  have hK' : ∀ J, wcut pos T.E J ≤ K := by
    intro J
    rcases Nat.eq_zero_or_pos J with rfl | hJ
    · have : wcut pos T.E 0 = 0 := by
        unfold wcut
        rw [List.filter_eq_nil_iff.mpr]
        · simp
        · intro e _
          simp [apart_iff, hpos]
      omega
    · refine le_trans (le_of_eq ?_) (hK (J - 1))
      unfold wcut
      congr 2
      refine List.filter_congr fun e _ => ?_
      simp only [apart_iff, hpos, decide_eq_decide]
      omega
  have hrot : ∀ u, ∃ t, u < T.m → t < T.L u ∧ ∀ k ≤ T.L u,
      ∑ i ∈ range k, T.sgn pos u ((t + i) % T.L u) ≤
        max 0 (∑ i ∈ range (T.L u), T.sgn pos u i) := by
    intro u
    by_cases hu : u < T.m
    · obtain ⟨t, h1, h2⟩ := cycle_rotation (T.L u)
        (by have := hG.wall_large u hu; omega) (T.sgn pos u)
      exact ⟨t, fun _ => ⟨h1, h2⟩⟩
    · exact ⟨0, fun h => absurd h hu⟩
  choose t ht using hrot
  refine keys_feasible T.size (T.bound K) T.edges (T.key pos t)
    (fun v hv w hw h => T.key_inj pos t hinj' (fun u hu => (ht u hu).1) hv hw h)
    (fun e he => T.edges_lt hG e he) fun θ => ?_
  have h1 := T.walls_cross pos t hinj' (fun u hu => (ht u hu).1) θ
  have h2 := lanes_cross (T := T) (pos := pos) t hG hinj' (fun u => Nat.succ_pos _) hK' ht θ
  have h3 := Nat.add_le_add h1 h2
  rw [← List.countP_append, List.countP_eq_length_filter] at h3
  exact h3

end Thick

end Internal
end MetaMathlibExt.Complexity.NPComplete.MinimumCutLinearArrangementPlanarMaxDegreeThree
