/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.MinimumCutLinearArrangementPlanarMaxDegreeThree.Wall
import Mathlib.Order.Lattice.Nat
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Chapter 4. From a layout of the thickening to a weighted layout

Under the hypotheses `T.Good K`, take a layout of the thickening with every cut at most
`K' = 2 W + 1 + lam K`. A column of a wall is *complete* when all its vertices are placed,
*untouched* when none is, and *mixed* otherwise. The position of a vertex `u` of the weighted graph
is the first cut at which some column of its wall is complete (`firstFull`); these positions are
distinct. Fix a cut `J` of the weighted graph, let `S` be the vertices of position at most `J` and
`v` the next one (if there is none, nothing is separated), and look at the cut of the thickening
at the position of `v`:

* every mixed column contains a crossing edge of its own path, so at most `K'` columns are
  mixed; the wall of `v` has exactly one complete column and, being long, an untouched one;
* a wall with a complete and an untouched column has all `W` rings split, hence `2 W` crossing
  ring edges; since `4 W > K'` no wall of `S` has an untouched column;
* in the wall of `v`, two crossing edges per ring are reserved on the arc between the nearest
  untouched columns on either side of the complete one; that arc spans at most `K' + 2` steps,
  and ports are at least `K' + 3` columns apart, so it holds at most one port;
* a lane of a separated weighted edge that does not cross has a wrong end: an unplaced port in
  `S` or a placed port outside; that port's column is mixed, except the complete column of
  `v`, and its own crossing column edge is charged; the charges are distinct and miss the
  reserved edges except for at most one port of the arc.

So `lam` times the weighted cut is at most `K' - 2 W + 1 = lam K + 2`, and `lam ≥ 3` gives
weighted cut at most `K` (`lower`).
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.MinimumCutLinearArrangementPlanarMaxDegreeThree
namespace Internal

/-! ### Crossing edges in columns and rings -/

-- A change of truth value along `a, ..., b` happens between two consecutive indices.
private theorem exists_switch (f : ℕ → Prop) {a b : ℕ} (hab : a ≤ b) (h : f a ↔ ¬ f b) :
    ∃ i, a ≤ i ∧ i < b ∧ (f i ↔ ¬ f (i + 1)) := by
  induction b, hab using Nat.le_induction with
  | base => exact absurd h (by tauto)
  | succ b hab ih =>
    by_cases hb : f a ↔ ¬ f b
    · obtain ⟨i, h1, h2, h3⟩ := ih hb
      exact ⟨i, h1, by omega, h3⟩
    · exact ⟨b, hab, by omega, by tauto⟩

private theorem apart_comm {pos : ℕ → ℕ} {J x y : ℕ} : Apart pos J x y ↔ Apart pos J y x := by
  simp only [apart_iff]; tauto

namespace Thick

variable (T : Thick) (π : ℕ → ℕ) (θ : ℕ)

/- All vertices of the column `c` of wall `u` are placed. -/
private def Complete (u c : ℕ) : Prop := ∀ r < T.W, ∀ b < 2, π (T.vx u c r b) ≤ θ

/- No vertex of the column `c` of wall `u` is placed. -/
private def Untouched (u c : ℕ) : Prop := ∀ r < T.W, ∀ b < 2, θ < π (T.vx u c r b)

/- The `i`-th vertex of the path of column `c` of wall `u`. -/
private def colV (u c i : ℕ) : ℕ := T.vx u c (i / 2) (i % 2)

variable {T π θ}

private theorem colV_adj {u c i : ℕ} (hu : u < T.m) (hc : c < T.L u) (hi : i + 1 < 2 * T.W) :
    (T.colV u c i, T.colV u c (i + 1)) ∈ T.edges := by
  unfold colV
  rcases Nat.even_or_odd' i with ⟨r, rfl | rfl⟩
  · rw [show 2 * r / 2 = r by omega, show 2 * r % 2 = 0 by omega,
      show (2 * r + 1) / 2 = r by omega, show (2 * r + 1) % 2 = 1 by omega]
    exact T.mem_ring_intra hu hc (by omega)
  · rw [show (2 * r + 1) / 2 = r by omega, show (2 * r + 1) % 2 = 1 by omega,
      show (2 * r + 1 + 1) / 2 = r + 1 by omega, show (2 * r + 1 + 1) % 2 = 0 by omega]
    exact T.mem_radial hu hc (by omega)

-- In a column that is neither complete nor untouched, the cut separates two consecutive vertices
-- of the path.
private theorem col_cross {u c : ℕ} (hnc : ¬ T.Complete π θ u c) (hnu : ¬ T.Untouched π θ u c) :
    ∃ i, i + 1 < 2 * T.W ∧ Apart π θ (T.colV u c i) (T.colV u c (i + 1)) := by
  unfold Complete at hnc
  unfold Untouched at hnu
  push Not at hnc hnu
  obtain ⟨r₁, hr₁, b₁, hb₁, h₁⟩ := hnc
  obtain ⟨r₂, hr₂, b₂, hb₂, h₂⟩ := hnu
  have e₁ : T.colV u c (2 * r₁ + b₁) = T.vx u c r₁ b₁ := by
    unfold colV; congr 1 <;> omega
  have e₂ : T.colV u c (2 * r₂ + b₂) = T.vx u c r₂ b₂ := by
    unfold colV; congr 1 <;> omega
  let f : ℕ → Prop := fun i => π (T.colV u c i) ≤ θ
  have key : ∀ x y, x ≤ y → y < 2 * T.W → (f x ↔ ¬ f y) →
      ∃ i, i + 1 < 2 * T.W ∧ Apart π θ (T.colV u c i) (T.colV u c (i + 1)) := by
    intro x y hxy hy h
    obtain ⟨i, -, hi, hs⟩ := exists_switch f hxy h
    refine ⟨i, by omega, ?_⟩
    simp only [apart_iff]
    simp only [f] at hs
    by_cases h3 : π (T.colV u c i) ≤ θ
    · exact Or.inl ⟨h3, by have := hs.mp h3; omega⟩
    · exact Or.inr ⟨by by_contra h4; exact h3 (hs.mpr h4), by omega⟩
  rcases Nat.lt_or_ge (2 * r₁ + b₁) (2 * r₂ + b₂) with h | h
  · exact key _ _ h.le (by omega) (by simp only [f, e₁, e₂]; omega)
  · exact key _ _ h (by omega) (by simp only [f, e₁, e₂]; omega)

/- The column `c` lies on the arc from `c₁ - b` to `c₁ + a` of a wall with `L` columns. -/
private def InArc (L c₁ a b c : ℕ) : Prop :=
  (∃ d ≤ a, c = (c₁ + d) % L) ∨ (∃ d ≤ b, c = (c₁ + L - d) % L)

variable (T) in
/- The `j`-th vertex of ring `r` of wall `u` going right from column `c₁`. -/
private def rV (u c₁ r j : ℕ) : ℕ := T.vx u ((c₁ + j / 2) % T.L u) r (j % 2)

variable (T) in
/- The `j`-th vertex of ring `r` of wall `u` going left from column `c₁`. -/
private def lV (u c₁ r j : ℕ) : ℕ := T.vx u ((c₁ + T.L u - (j + 1) / 2) % T.L u) r (j % 2)

private theorem rV_adj {u c₁ r : ℕ} (hu : u < T.m) (hL : 0 < T.L u) (hr : r < T.W) (j : ℕ) :
    (T.rV u c₁ r j, T.rV u c₁ r (j + 1)) ∈ T.edges := by
  unfold rV
  rcases Nat.even_or_odd' j with ⟨d, rfl | rfl⟩
  · rw [show 2 * d / 2 = d by omega, show 2 * d % 2 = 0 by omega,
      show (2 * d + 1) / 2 = d by omega, show (2 * d + 1) % 2 = 1 by omega]
    exact T.mem_ring_intra hu (Nat.mod_lt _ hL) hr
  · rw [show (2 * d + 1) / 2 = d by omega, show (2 * d + 1) % 2 = 1 by omega,
      show (2 * d + 1 + 1) / 2 = d + 1 by omega, show (2 * d + 1 + 1) % 2 = 0 by omega]
    have := T.mem_ring_inter hu (Nat.mod_lt (c₁ + d) hL) hr
    rwa [Nat.mod_add_mod, Nat.add_assoc] at this

private theorem lV_adj {u c₁ r : ℕ} (hu : u < T.m) (hL : 0 < T.L u) (hr : r < T.W) {j : ℕ}
    (hj : (j + 2) / 2 ≤ T.L u) : (T.lV u c₁ r (j + 1), T.lV u c₁ r j) ∈ T.edges := by
  unfold lV
  rcases Nat.even_or_odd' j with ⟨d, rfl | rfl⟩
  · rw [show (2 * d + 1 + 1) / 2 = d + 1 by omega, show (2 * d + 1) % 2 = 1 by omega,
      show (2 * d + 1) / 2 = d by omega, show 2 * d % 2 = 0 by omega]
    have := T.mem_ring_inter hu (Nat.mod_lt (c₁ + T.L u - (d + 1)) hL) hr
    rwa [Nat.mod_add_mod, show c₁ + T.L u - (d + 1) + 1 = c₁ + T.L u - d by
      have : (2 * d + 2) / 2 = d + 1 := by omega
      omega] at this
  · rw [show (2 * d + 1 + 1 + 1) / 2 = d + 1 by omega, show (2 * d + 1 + 1) % 2 = 0 by omega,
      show (2 * d + 1 + 1) / 2 = d + 1 by omega, show (2 * d + 1) % 2 = 1 by omega]
    exact T.mem_ring_intra hu (Nat.mod_lt _ hL) hr

-- A ring has two different crossing edges between a complete column and untouched columns on both
-- sides of it; their endpoints lie in the columns of the arc.
private theorem ring_two {u c₁ a b r : ℕ} (hu : u < T.m) (hc₁ : c₁ < T.L u) (ha : 1 ≤ a)
    (hb : 1 ≤ b)
    (hab : a + b ≤ T.L u) (hcomp : T.Complete π θ u c₁)
    (hua : T.Untouched π θ u ((c₁ + a) % T.L u))
    (hub : T.Untouched π θ u ((c₁ + T.L u - b) % T.L u)) (hr : r < T.W) :
    ∃ e₁ e₂ : ℕ × ℕ, e₁ ∈ T.edges ∧ e₂ ∈ T.edges ∧ e₁ ≠ e₂ ∧
      Apart π θ e₁.1 e₁.2 ∧ Apart π θ e₂.1 e₂.2 ∧
      ∀ e ∈ [e₁, e₂], ∃ c c' β β', e = (T.vx u c r β, T.vx u c' r β') ∧ c < T.L u ∧
        c' < T.L u ∧ β < 2 ∧ β' < 2 ∧ InArc (T.L u) c₁ a b c ∧ InArc (T.L u) c₁ a b c' := by
  have hL : 0 < T.L u := by omega
  have hW : 0 < T.W := by omega
  -- the right arc
  let f : ℕ → Prop := fun j => π (T.rV u c₁ r j) ≤ θ
  have f0 : f 0 := by
    simp only [f, rV, Nat.zero_div, Nat.add_zero, Nat.mod_eq_of_lt hc₁, Nat.zero_mod]
    exact hcomp r hr 0 (by omega)
  have fa : ¬ f (2 * a) := by
    simp only [f, rV, show 2 * a / 2 = a by omega, show 2 * a % 2 = 0 by omega, not_le]
    exact hua r hr 0 (by omega)
  obtain ⟨j, -, hj, hsj⟩ := exists_switch f (Nat.zero_le (2 * a)) (by tauto)
  -- the left arc
  let g : ℕ → Prop := fun j => π (T.lV u c₁ r j) ≤ θ
  have g0 : g 0 := by
    simp only [g, lV, Nat.zero_add, Nat.zero_mod, show (0 + 1) / 2 = 0 by omega, Nat.sub_zero,
      Nat.add_mod_right, Nat.mod_eq_of_lt hc₁]
    exact hcomp r hr 0 (by omega)
  have gb : ¬ g (2 * b - 1) := by
    simp only [g, lV, show (2 * b - 1 + 1) / 2 = b by omega, show (2 * b - 1) % 2 = 1 by omega,
      not_le]
    exact hub r hr 1 (by omega)
  obtain ⟨j', -, hj', hsj'⟩ := exists_switch g (Nat.zero_le (2 * b - 1)) (by tauto)
  have sep : ∀ (h : ℕ → ℕ) (k : ℕ), (π (h k) ≤ θ ↔ ¬ π (h (k + 1)) ≤ θ) →
      Apart π θ (h k) (h (k + 1)) := by
    intro h k hs
    simp only [apart_iff]
    by_cases h3 : π (h k) ≤ θ
    · exact Or.inl ⟨h3, by have := hs.mp h3; omega⟩
    · exact Or.inr ⟨by by_contra h4; exact h3 (hs.mpr h4), by omega⟩
  have m2 : ∀ x, x < 2 * T.L u → x % T.L u = if x < T.L u then x else x - T.L u :=
    fun x hx => mod_two_lt hx
  refine ⟨(T.rV u c₁ r j, T.rV u c₁ r (j + 1)), (T.lV u c₁ r (j' + 1), T.lV u c₁ r j'),
    T.rV_adj hu hL hr j, T.lV_adj hu hL hr (by omega), ?_, sep _ j hsj,
    apart_comm.mp (sep (T.lV u c₁ r) j' hsj'), ?_⟩
  · intro heq
    have h1 := congrArg Prod.fst heq
    simp only [rV, lV] at h1
    obtain ⟨-, hc, -, hβ⟩ := T.vx_inj (Nat.mod_lt _ hL) hr (by omega) (Nat.mod_lt _ hL) hr
      (by omega) h1
    rw [m2 _ (by omega), m2 _ (by omega)] at hc
    split_ifs at hc <;> omega
  · intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    · refine ⟨_, _, _, _, rfl, Nat.mod_lt _ hL, Nat.mod_lt _ hL, by omega, by omega,
        Or.inl ⟨j / 2, by omega, rfl⟩, Or.inl ⟨(j + 1) / 2, by omega, rfl⟩⟩
    · refine ⟨_, _, _, _, rfl, Nat.mod_lt _ hL, Nat.mod_lt _ hL, by omega, by omega,
        Or.inr ⟨(j' + 1 + 1) / 2, by omega, rfl⟩, Or.inr ⟨(j' + 1) / 2, by omega, rfl⟩⟩

end Thick



/-! ### The first complete column of each wall -/

namespace Thick

variable {T : Thick} {K : ℕ}

/- Positions of a layout of the thickening: injective on the vertices, below their number, and
with at most `bound K` different edges across every cut. -/
private structure Lay (T : Thick) (K : ℕ) (π : ℕ → ℕ) : Prop where
  inj : ∀ v < T.size, ∀ w < T.size, π v = π w → v = w
  lt : ∀ v < T.size, π v < T.size
  cut : ∀ θ, (T.edges.toFinset.filter fun e => Apart π θ e.1 e.2).card ≤ T.bound K

private theorem lay_of_feasible (hG : T.Good K)
    (h : MinimumCutLinearArrangement.MinimumCutLinearArrangementFeasible (T.inst K)) :
    ∃ π, T.Lay K π := by
  obtain ⟨perm, hperm, hcut⟩ := h
  have hmem : ∀ v < T.size, v ∈ perm := fun v hv => hperm.symm.subset (List.mem_range.mpr hv)
  have hlen : perm.length = T.size := by rw [hperm.length_eq, List.length_range]; rfl
  have hlt : ∀ v < T.size, perm.idxOf v < T.size := fun v hv => by
    rw [← hlen]; exact List.idxOf_lt_length_iff.mpr (hmem v hv)
  refine ⟨fun v => perm.idxOf v, fun v hv w _ h => (List.idxOf_inj (hmem v hv)).mp h, hlt,
    fun θ => ?_⟩
  have hsub : (T.edges.toFinset.filter fun e => Apart (fun v => perm.idxOf v) θ e.1 e.2) ⊆
      (T.edges.filter fun e => decide (Apart (fun v => perm.idxOf v) θ e.1 e.2)).toFinset := by
    intro e he
    simp only [Finset.mem_filter, List.mem_toFinset] at he
    simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
    exact he
  refine le_trans (Finset.card_le_card hsub) (le_trans (List.toFinset_card_le _) ?_)
  by_cases hθ : θ + 1 < T.size
  · refine le_trans (le_of_eq ?_) (hcut θ hθ)
    congr 1
  · have hnil : (T.edges.filter fun e => decide (Apart (fun v => perm.idxOf v) θ e.1 e.2)) = [] :=
      List.filter_eq_nil_iff.mpr fun e he => by
        have := T.edges_lt hG e he
        have h1 := hlt _ this.1
        have h2 := hlt _ this.2
        simp only [apart_iff, decide_eq_true_eq]
        omega
    rw [hnil]
    exact Nat.zero_le _

variable (T) in
/- The first cut at which some column of the wall `u` is complete (`0` if there is none). -/
private noncomputable def firstFull (π : ℕ → ℕ) (u : ℕ) : ℕ :=
  sInf {θ | ∃ c < T.L u, T.Complete π θ u c}

variable {π : ℕ → ℕ}

private theorem complete_mono {θ θ' u c : ℕ} (h : T.Complete π θ u c) (hθ : θ ≤ θ') :
    T.Complete π θ' u c := fun r hr b hb => le_trans (h r hr b hb) hθ

private theorem firstFull_spec (hG : T.Good K) (hπ : T.Lay K π) {u : ℕ} (hu : u < T.m) :
    ∃ c < T.L u, T.Complete π (T.firstFull π u) u c := by
  have hL : 0 < T.L u := by have := hG.wall_large u hu; omega
  have hne : (T.size) ∈ {θ | ∃ c < T.L u, T.Complete π θ u c} :=
    ⟨0, hL, fun r hr b hb => (hπ.lt _ (T.vx_lt_size hu hL hr hb)).le⟩
  exact Nat.sInf_mem ⟨_, hne⟩

private theorem not_complete_of_lt {u θ c : ℕ} (hθ : θ < T.firstFull π u) (hc : c < T.L u) :
    ¬ T.Complete π θ u c := fun h => Nat.notMem_of_lt_sInf hθ ⟨c, hc, h⟩

private theorem firstFull_le {u θ c : ℕ} (hc : c < T.L u) (h : T.Complete π θ u c) :
    T.firstFull π u ≤ θ := Nat.sInf_le ⟨c, hc, h⟩

-- A column complete at the first cut holds the vertex at that position.
private theorem firstFull_hit (hG : T.Good K) {u c : ℕ} (hc : c < T.L u)
    (h : T.Complete π (T.firstFull π u) u c) :
    ∃ r < T.W, ∃ b < 2, π (T.vx u c r b) = T.firstFull π u := by
  have hW : 0 < T.W := by have := hG.rings; omega
  by_cases h0 : T.firstFull π u = 0
  · exact ⟨0, hW, 0, by omega, by have := h 0 hW 0 (by omega); omega⟩
  · have hn := not_complete_of_lt (π := π) (show T.firstFull π u - 1 < T.firstFull π u by omega) hc
    unfold Complete at hn
    push Not at hn
    obtain ⟨r, hr, b, hb, hlt⟩ := hn
    exact ⟨r, hr, b, hb, by have := h r hr b hb; omega⟩

private theorem firstFull_inj (hG : T.Good K) (hπ : T.Lay K π) {u u' : ℕ} (hu : u < T.m)
    (hu' : u' < T.m) (h : T.firstFull π u = T.firstFull π u') : u = u' := by
  obtain ⟨c, hc, hcc⟩ := firstFull_spec hG hπ hu
  obtain ⟨c', hc', hcc'⟩ := firstFull_spec hG hπ hu'
  obtain ⟨r, hr, b, hb, e⟩ := firstFull_hit hG hc hcc
  obtain ⟨r', hr', b', hb', e'⟩ := firstFull_hit hG hc' hcc'
  have := hπ.inj _ (T.vx_lt_size hu hc hr hb) _ (T.vx_lt_size hu' hc' hr' hb') (by omega)
  exact (T.vx_inj hc hr hb hc' hr' hb' this).1

-- At its first cut, a wall has at most one complete column.
private theorem complete_unique (hG : T.Good K) (hπ : T.Lay K π) {u c c' : ℕ} (hu : u < T.m)
    (hc : c < T.L u) (hc' : c' < T.L u) (h : T.Complete π (T.firstFull π u) u c)
    (h' : T.Complete π (T.firstFull π u) u c') : c = c' := by
  obtain ⟨r, hr, b, hb, e⟩ := firstFull_hit hG hc h
  obtain ⟨r', hr', b', hb', e'⟩ := firstFull_hit hG hc' h'
  have := hπ.inj _ (T.vx_lt_size hu hc hr hb) _ (T.vx_lt_size hu hc' hr' hb') (by omega)
  exact (T.vx_inj hc hr hb hc' hr' hb' this).2.1

end Thick



/-! ### Mixed columns and reserved ring edges -/

namespace Thick

variable {T : Thick} {K : ℕ} {π : ℕ → ℕ} {θ : ℕ}

variable (T) in
/- The crossing edges of the cut after position `θ`. -/
private def Cut (π : ℕ → ℕ) (θ : ℕ) : Finset (ℕ × ℕ) :=
  T.edges.toFinset.filter fun e => Apart π θ e.1 e.2

variable (T) in
/- The column is neither complete nor untouched. -/
private def Mixed (π : ℕ → ℕ) (θ u c : ℕ) : Prop := ¬ T.Complete π θ u c ∧ ¬ T.Untouched π θ u c

open Classical in
variable (T) in
/- A chosen crossing edge on the path of a mixed column (`(0, 0)` for other columns). -/
private noncomputable def colE (π : ℕ → ℕ) (θ u c : ℕ) : ℕ × ℕ :=
  if h : T.Mixed π θ u c then
    (T.colV u c (Classical.choose (col_cross h.1 h.2)),
      T.colV u c (Classical.choose (col_cross h.1 h.2) + 1))
  else (0, 0)

private theorem colE_spec {u c : ℕ} (hu : u < T.m) (hc : c < T.L u) (h : T.Mixed π θ u c) :
    T.colE π θ u c ∈ T.Cut π θ ∧ ∃ r < T.W, ∃ β < 2, ∃ r' < T.W, ∃ β' < 2,
      T.colE π θ u c = (T.vx u c r β, T.vx u c r' β') := by
  have hs := Classical.choose_spec (col_cross h.1 h.2)
  set i := Classical.choose (col_cross h.1 h.2)
  have e : T.colE π θ u c = (T.colV u c i, T.colV u c (i + 1)) := by
    unfold colE; rw [dite_eq_left h]
  rw [e]
  refine ⟨?_, i / 2, by omega, i % 2, Nat.mod_lt _ (by omega), (i + 1) / 2, by omega,
    (i + 1) % 2, Nat.mod_lt _ (by omega), rfl⟩
  unfold Cut
  rw [Finset.mem_filter, List.mem_toFinset]
  exact ⟨colV_adj hu hc hs.1, hs.2⟩

private theorem colE_inj {u c u' c' : ℕ} (hu : u < T.m) (hc : c < T.L u) (h : T.Mixed π θ u c)
    (hu' : u' < T.m) (hc' : c' < T.L u') (h' : T.Mixed π θ u' c')
    (heq : T.colE π θ u c = T.colE π θ u' c') : u = u' ∧ c = c' := by
  obtain ⟨-, r, hr, β, hβ, r₁, hr₁, β₁, hβ₁, e⟩ := colE_spec hu hc h
  obtain ⟨-, r', hr', β', hβ', r₂, hr₂, β₂, hβ₂, e'⟩ := colE_spec hu' hc' h'
  rw [e, e'] at heq
  have := T.vx_inj hc hr hβ hc' hr' hβ' (congrArg Prod.fst heq)
  exact ⟨this.1, this.2.1⟩

-- A wall with a complete column and untouched columns `a` steps to its right and `b` steps to its
-- left, `a + b ≤ L`, has `2 W` distinct crossing ring edges, with endpoints in the columns of the
-- arc.
private theorem ring_set {u c₁ a b : ℕ} (hu : u < T.m) (hc₁ : c₁ < T.L u) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hab : a + b ≤ T.L u) (hcomp : T.Complete π θ u c₁)
    (hua : T.Untouched π θ u ((c₁ + a) % T.L u))
    (hub : T.Untouched π θ u ((c₁ + T.L u - b) % T.L u)) :
    ∃ R : Finset (ℕ × ℕ), R ⊆ T.Cut π θ ∧ R.card = 2 * T.W ∧
      ∀ e ∈ R, ∃ c c' r β β', e = (T.vx u c r β, T.vx u c' r β') ∧ c < T.L u ∧
        c' < T.L u ∧ r < T.W ∧ β < 2 ∧ β' < 2 ∧ InArc (T.L u) c₁ a b c ∧
          InArc (T.L u) c₁ a b c' := by
  classical
  have H : ∀ r < T.W, ∃ e₁ e₂ : ℕ × ℕ, e₁ ∈ T.edges ∧ e₂ ∈ T.edges ∧ e₁ ≠ e₂ ∧
      Apart π θ e₁.1 e₁.2 ∧ Apart π θ e₂.1 e₂.2 ∧
      ∀ e ∈ [e₁, e₂], ∃ c c' β β', e = (T.vx u c r β, T.vx u c' r β') ∧ c < T.L u ∧
        c' < T.L u ∧ β < 2 ∧ β' < 2 ∧ InArc (T.L u) c₁ a b c ∧ InArc (T.L u) c₁ a b c' :=
    fun r hr => ring_two hu hc₁ ha hb hab hcomp hua hub hr
  let pick : ℕ → ℕ × ℕ → ℕ × ℕ := fun r s =>
    if hr : r < T.W then
      (if s.2 = 0 then Classical.choose (H r hr)
        else Classical.choose (Classical.choose_spec (H r hr)))
    else (0, 0)
  let f : ℕ × ℕ → ℕ × ℕ := fun p => pick p.1 p
  have spec : ∀ r (hr : r < T.W), (Classical.choose (H r hr)) ∈ T.edges ∧
      (Classical.choose (Classical.choose_spec (H r hr))) ∈ T.edges ∧
      Classical.choose (H r hr) ≠ Classical.choose (Classical.choose_spec (H r hr)) ∧
      Apart π θ (Classical.choose (H r hr)).1 (Classical.choose (H r hr)).2 ∧
      Apart π θ (Classical.choose (Classical.choose_spec (H r hr))).1
        (Classical.choose (Classical.choose_spec (H r hr))).2 ∧
      ∀ e ∈ [Classical.choose (H r hr), Classical.choose (Classical.choose_spec (H r hr))],
        ∃ c c' β β', e = (T.vx u c r β, T.vx u c' r β') ∧ c < T.L u ∧ c' < T.L u ∧ β < 2 ∧
          β' < 2 ∧ InArc (T.L u) c₁ a b c ∧ InArc (T.L u) c₁ a b c' :=
    fun r hr => Classical.choose_spec (Classical.choose_spec (H r hr))
  have mem : ∀ p ∈ Finset.range T.W ×ˢ Finset.range 2, f p ∈ T.Cut π θ ∧
      ∃ c c' β β', f p = (T.vx u c p.1 β, T.vx u c' p.1 β') ∧ c < T.L u ∧ c' < T.L u ∧
        β < 2 ∧ β' < 2 ∧ InArc (T.L u) c₁ a b c ∧ InArc (T.L u) c₁ a b c' := by
    intro p hp
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hp
    obtain ⟨h1, h2, -, h4, h5, h6⟩ := spec p.1 hp.1
    simp only [f, pick, dite_eq_left hp.1]
    unfold Cut
    split_ifs
    · exact ⟨Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr h1, h4⟩, h6 _ (by simp)⟩
    · exact ⟨Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr h2, h5⟩, h6 _ (by simp)⟩
  have inj : Set.InjOn f (Finset.range T.W ×ˢ Finset.range 2 : Finset (ℕ × ℕ)) := by
    intro p hp q hq hpq
    have hp' := hp
    have hq' := hq
    simp only [Finset.coe_product, Finset.coe_range, Set.mem_prod, Set.mem_Iio] at hp' hq'
    obtain ⟨-, c, c', β, β', ep, hc, hc', hβ, hβ', -⟩ := mem p (by simpa using hp')
    obtain ⟨-, d, d', γ, γ', eq, hd, hd', hγ, hγ', -⟩ := mem q (by simpa using hq')
    have hr : p.1 = q.1 := by
      rw [ep, eq] at hpq
      exact (T.vx_inj hc hp'.1 hβ hd hq'.1 hγ (congrArg Prod.fst hpq)).2.2.1
    have hne := (spec p.1 hp'.1).2.2.1
    refine Prod.ext hr ?_
    by_contra hs
    simp only [f, pick, dite_eq_left hp'.1, dite_eq_left hq'.1, hr] at hpq hne
    rcases Nat.lt_or_gt_of_ne hs with h | h
    · rw [ite_eq_left (show p.2 = 0 by omega), ite_eq_right (show q.2 ≠ 0 by omega)] at hpq
      exact (spec q.1 hq'.1).2.2.1 hpq
    · rw [ite_eq_right (show p.2 ≠ 0 by omega), ite_eq_left (show q.2 = 0 by omega)] at hpq
      exact (spec q.1 hq'.1).2.2.1 hpq.symm
  refine ⟨(Finset.range T.W ×ˢ Finset.range 2).image f, ?_, ?_, ?_⟩
  · intro e he
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp he
    exact (mem p hp).1
  · rw [Finset.card_image_of_injOn inj, Finset.card_product, Finset.card_range,
      Finset.card_range, Nat.mul_comm]
  · intro e he
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp he
    obtain ⟨-, c, c', β, β', ep, hc, hc', hβ, hβ', h1, h2⟩ := mem p hp
    exact ⟨c, c', p.1, β, β', ep, hc, hc', (Finset.mem_range.mp (Finset.mem_product.mp hp).1),
      hβ, hβ', h1, h2⟩

-- Two columns of an arc of `a + b ≤ L` steps are at cyclic distance at most `a + b`.
private theorem cdist_arc {L c₁ a b x y : ℕ} (hc₁ : c₁ < L) (hab : a + b ≤ L)
    (hx : InArc L c₁ a b x) (hy : InArc L c₁ a b y) : cdist L x y ≤ a + b := by
  have hL : 0 < L := by omega
  have rep : ∀ z, InArc L c₁ a b z → z < L ∧ ((∃ d ≤ a, z + L = c₁ + d + L ∨ z + L = c₁ + d) ∨
      (∃ d ≤ b, z + L = c₁ + L - d + L ∨ z + L = c₁ + L - d)) := by
    intro z hz
    rcases hz with ⟨d, hd, rfl⟩ | ⟨d, hd, rfl⟩
    · refine ⟨Nat.mod_lt _ hL, Or.inl ⟨d, hd, ?_⟩⟩
      rw [mod_two_lt (show c₁ + d < 2 * L by omega)]
      split_ifs <;> omega
    · refine ⟨Nat.mod_lt _ hL, Or.inr ⟨d, hd, ?_⟩⟩
      rw [mod_two_lt (show c₁ + L - d < 2 * L by omega)]
      split_ifs <;> omega
  obtain ⟨hxL, hx'⟩ := rep x hx
  obtain ⟨hyL, hy'⟩ := rep y hy
  unfold cdist
  have e1 := mod_two_lt (show x + L - y < 2 * L by omega)
  have e2 := mod_two_lt (show y + L - x < 2 * L by omega)
  rcases le_total ((x + L - y) % L) ((y + L - x) % L) with h | h
  · rw [min_eq_left h]
    rcases hx' with ⟨d, hd, hd'⟩ | ⟨d, hd, hd'⟩ <;>
      rcases hy' with ⟨d', hd'', hd'''⟩ | ⟨d', hd'', hd'''⟩ <;> split_ifs at e1 e2 <;> omega
  · rw [min_eq_right h]
    rcases hx' with ⟨d, hd, hd'⟩ | ⟨d, hd, hd'⟩ <;>
      rcases hy' with ⟨d', hd'', hd'''⟩ | ⟨d', hd'', hd'''⟩ <;> split_ifs at e1 e2 <;> omega

private theorem complete_untouched (hW : 0 < T.W) {u c : ℕ} (h₁ : T.Complete π θ u c)
    (h₂ : T.Untouched π θ u c) : False := by
  have := h₁ 0 hW 0 (by omega)
  have := h₂ 0 hW 0 (by omega)
  omega

-- A wall with a complete and an untouched column has `2 W` crossing edges of its own.
private theorem wall_set {u c₁ c₂ : ℕ} (hu : u < T.m) (h₁ : c₁ < T.L u) (h₂ : c₂ < T.L u)
    (hW : 0 < T.W)
    (hc₁ : T.Complete π θ u c₁) (hc₂ : T.Untouched π θ u c₂) :
    ∃ R : Finset (ℕ × ℕ), R ⊆ T.Cut π θ ∧ R.card = 2 * T.W ∧
      ∀ e ∈ R, ∃ c c' r β β', e = (T.vx u c r β, T.vx u c' r β') ∧ c < T.L u ∧ r < T.W ∧
        β < 2 := by
  have hne : c₁ ≠ c₂ := fun h => complete_untouched hW hc₁ (h ▸ hc₂)
  set L := T.L u
  have ea : (c₁ + (c₂ + L - c₁) % L) % L = c₂ := by
    rw [mod_two_lt (show c₂ + L - c₁ < 2 * L by omega)]
    split_ifs
    · rw [mod_two_lt (show c₁ + (c₂ + L - c₁) < 2 * L by omega)]; split_ifs <;> omega
    · rw [mod_two_lt (show c₁ + (c₂ + L - c₁ - L) < 2 * L by omega)]; split_ifs <;> omega
  have ha : 1 ≤ (c₂ + L - c₁) % L ∧ (c₂ + L - c₁) % L < L := by
    rw [mod_two_lt (show c₂ + L - c₁ < 2 * L by omega)]
    split_ifs <;> omega
  have eb : (c₁ + L - (L - (c₂ + L - c₁) % L)) % L = c₂ := by
    rw [show c₁ + L - (L - (c₂ + L - c₁) % L) = c₁ + (c₂ + L - c₁) % L by omega, ea]
  obtain ⟨R, hR, hc, hR'⟩ := ring_set hu h₁ ha.1 (show 1 ≤ L - (c₂ + L - c₁) % L by omega)
    (by omega) hc₁ (by rw [ea]; exact hc₂) (by rw [eb]; exact hc₂)
  refine ⟨R, hR, hc, fun e he => ?_⟩
  obtain ⟨c, c', r, β, β', ep, hc, -, hr, hβ, -⟩ := hR' e he
  exact ⟨c, c', r, β, β', ep, hc, hr, hβ⟩

-- At a cut of a layout within the bound, two walls cannot both have a complete and an untouched
-- column.
private theorem no_two_walls (hG : T.Good K) (hπ : T.Lay K π) {u v c₁ c₂ d₁ d₂ : ℕ} (hu : u < T.m)
    (hv : v < T.m) (huv : u ≠ v) (h₁ : c₁ < T.L u) (h₂ : c₂ < T.L u)
    (hc₁ : T.Complete π θ u c₁) (hc₂ : T.Untouched π θ u c₂) (k₁ : d₁ < T.L v)
    (k₂ : d₂ < T.L v) (kc₁ : T.Complete π θ v d₁) (kc₂ : T.Untouched π θ v d₂) : False := by
  have hW : 0 < T.W := by have := hG.rings; omega
  obtain ⟨R, hR, hRc, hR'⟩ := wall_set hu h₁ h₂ hW hc₁ hc₂
  obtain ⟨Q, hQ, hQc, hQ'⟩ := wall_set hv k₁ k₂ hW kc₁ kc₂
  have hd : Disjoint R Q := by
    rw [Finset.disjoint_left]
    intro e he he'
    obtain ⟨c, c', r, β, β', ep, hc, hr, hβ⟩ := hR' e he
    obtain ⟨d, d', s, γ, γ', eq, hd, hs, hγ⟩ := hQ' e he'
    rw [ep] at eq
    exact huv (T.vx_wall hc hr hβ hd hs hγ (congrArg Prod.fst eq))
  have := Finset.card_le_card (Finset.union_subset hR hQ)
  rw [Finset.card_union_of_disjoint hd, hRc, hQc] at this
  have := hπ.cut θ
  have := hG.rings
  unfold Cut bound at *
  omega

-- The mixed columns of a wall have distinct chosen crossing edges, so there are at most as many as
-- the bound.
private theorem mixed_card (hπ : T.Lay K π) {u : ℕ} (hu : u < T.m) (A : Finset ℕ)
    (hA : ∀ c ∈ A, c < T.L u ∧ T.Mixed π θ u c) : A.card ≤ T.bound K := by
  have hinj : Set.InjOn (T.colE π θ u) A := fun c hc c' hc' h =>
    (colE_inj hu (hA c hc).1 (hA c hc).2 hu (hA c' hc').1 (hA c' hc').2 h).2
  rw [← Finset.card_image_of_injOn hinj]
  refine le_trans (Finset.card_le_card fun e he => ?_) (hπ.cut θ)
  obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp he
  exact (colE_spec hu (hA c hc).1 (hA c hc).2).1

-- Around the only complete column of a wall: untouched columns `a` steps to its right and `b` steps
-- to its left, with `a + b` at most the bound plus 2 (the proof takes the nearest ones).
private theorem arc_exists (hG : T.Good K) (hπ : T.Lay K π) {v c : ℕ} (hv : v < T.m)
    (hc : c < T.L v)
    (hcomp : T.Complete π θ v c) (huniq : ∀ c' < T.L v, T.Complete π θ v c' → c' = c) :
    ∃ a b, 1 ≤ a ∧ 1 ≤ b ∧ a + b ≤ T.L v ∧ a + b ≤ T.bound K + 2 ∧
      T.Untouched π θ v ((c + a) % T.L v) ∧ T.Untouched π θ v ((c + T.L v - b) % T.L v) := by
  classical
  have hW : 0 < T.W := by have := hG.rings; omega
  have hLb := hG.wall_large v hv
  set L := T.L v with hLdef
  have hL : 0 < L := by omega
  -- an untouched column exists
  obtain ⟨c₂, hc₂, hu₂⟩ : ∃ c₂ < L, T.Untouched π θ v c₂ := by
    by_contra hno
    push Not at hno
    have := mixed_card hπ hv ((Finset.range L).erase c) fun c' hc' => by
      obtain ⟨hne, hlt⟩ := Finset.mem_erase.mp hc'
      have hlt := Finset.mem_range.mp hlt
      exact ⟨hlt, fun h => hne (huniq c' hlt h), hno c' hlt⟩
    rw [Finset.card_erase_of_mem (Finset.mem_range.mpr hc), Finset.card_range] at this
    omega
  have hne₂ : c₂ ≠ c := fun h => complete_untouched hW hcomp (h ▸ hu₂)
  have m2 : ∀ x, x < 2 * L → x % L = if x < L then x else x - L := fun x hx => mod_two_lt hx
  have exA : ∃ d, 1 ≤ d ∧ d < L ∧ T.Untouched π θ v ((c + d) % L) := by
    refine ⟨(c₂ + L - c) % L, ?_, Nat.mod_lt _ hL, ?_⟩
    · rw [m2 _ (by omega)]; split_ifs <;> omega
    · convert hu₂ using 2
      rw [m2 (c₂ + L - c) (by omega)]
      split_ifs
      · rw [m2 _ (by omega)]; split_ifs <;> omega
      · rw [m2 _ (by omega)]; split_ifs <;> omega
  have exB : ∃ d, 1 ≤ d ∧ d < L ∧ T.Untouched π θ v ((c + L - d) % L) := by
    refine ⟨(c + L - c₂) % L, ?_, Nat.mod_lt _ hL, ?_⟩
    · rw [m2 _ (by omega)]; split_ifs <;> omega
    · convert hu₂ using 2
      rw [m2 (c + L - c₂) (by omega)]
      split_ifs
      · rw [m2 _ (by omega)]; split_ifs <;> omega
      · rw [m2 _ (by omega)]; split_ifs <;> omega
  obtain ⟨ha1, haL, hua⟩ := Nat.find_spec exA
  have hamin : ∀ d, 1 ≤ d → d < Nat.find exA → ¬ T.Untouched π θ v ((c + d) % L) :=
    fun d h1 h2 hu => Nat.find_min exA h2 ⟨h1, by omega, hu⟩
  obtain ⟨hb1, hbL, hub⟩ := Nat.find_spec exB
  have hbmin : ∀ d, 1 ≤ d → d < Nat.find exB → ¬ T.Untouched π θ v ((c + L - d) % L) :=
    fun d h1 h2 hu => Nat.find_min exB h2 ⟨h1, by omega, hu⟩
  set a := Nat.find exA
  set b := Nat.find exB
  have ncR : ∀ d, 1 ≤ d → d < L → ¬ T.Complete π θ v ((c + d) % L) := fun d h1 h2 h => by
    have := huniq _ (Nat.mod_lt _ hL) h
    rw [m2 _ (by omega)] at this
    split_ifs at this <;> omega
  have ncL : ∀ d, 1 ≤ d → d < L → ¬ T.Complete π θ v ((c + L - d) % L) := fun d h1 h2 h => by
    have := huniq _ (Nat.mod_lt _ hL) h
    rw [m2 _ (by omega)] at this
    split_ifs at this <;> omega
  have hab : a + b ≤ L := by
    by_contra h
    apply hbmin (L - a) (by omega) (by omega)
    rw [show c + L - (L - a) = c + a by omega]
    exact hua
  refine ⟨a, b, ha1, hb1, hab, ?_, hua, hub⟩
  have inj1 : Set.InjOn (fun d => (c + d) % L) (Finset.Ico 1 a : Finset ℕ) := by
    intro d hd d' hd' h
    simp only [Finset.coe_Ico, Set.mem_Ico] at hd hd'
    simp only at h
    rw [m2 _ (by omega), m2 _ (by omega)] at h
    split_ifs at h <;> omega
  have inj2 : Set.InjOn (fun d => (c + L - d) % L) (Finset.Ico 1 b : Finset ℕ) := by
    intro d hd d' hd' h
    simp only [Finset.coe_Ico, Set.mem_Ico] at hd hd'
    simp only at h
    rw [m2 _ (by omega), m2 _ (by omega)] at h
    split_ifs at h <;> omega
  have disj : Disjoint ((Finset.Ico 1 a).image fun d => (c + d) % L)
      ((Finset.Ico 1 b).image fun d => (c + L - d) % L) := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨d', hd', h⟩ := Finset.mem_image.mp hx'
    have hd := Finset.mem_Ico.mp hd
    have hd' := Finset.mem_Ico.mp hd'
    rw [m2 _ (by omega), m2 _ (by omega)] at h
    split_ifs at h <;> omega
  have hcard := mixed_card hπ hv (((Finset.Ico 1 a).image fun d => (c + d) % L) ∪
      ((Finset.Ico 1 b).image fun d => (c + L - d) % L)) (by
    intro c' hc'
    rcases Finset.mem_union.mp hc' with h | h
    · obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp h
      have hd := Finset.mem_Ico.mp hd
      exact ⟨Nat.mod_lt _ hL, ncR d hd.1 (by omega), hamin d hd.1 hd.2⟩
    · obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp h
      have hd := Finset.mem_Ico.mp hd
      exact ⟨Nat.mod_lt _ hL, ncL d hd.1 (by omega), hbmin d hd.1 hd.2⟩)
  rw [Finset.card_union_of_disjoint disj, Finset.card_image_of_injOn inj1,
    Finset.card_image_of_injOn inj2, Nat.card_Ico, Nat.card_Ico] at hcard
  omega

end Thick



/-! ### Counting the lanes -/

open Finset

-- The weighted cut as a sum over the indices of the separated edges.
private theorem wcut_eq_sum (pos : ℕ → ℕ) (l : List WEdge) (J : ℕ) :
    wcut pos l J = ∑ i ∈ (range l.length).filter
      (fun i => Apart pos J (l.getD i (0, 0, 0)).1 (l.getD i (0, 0, 0)).2.1),
        (l.getD i (0, 0, 0)).2.2 := by
  rw [Finset.sum_filter]
  induction l with
  | nil => simp [wcut]
  | cons x l ih =>
    rw [List.length_cons, Finset.sum_range_succ']
    simp only [List.getD_cons_succ, List.getD_cons_zero]
    rw [← ih]
    unfold wcut
    rw [List.filter_cons]
    by_cases h : Apart pos J x.1 x.2.1
    · simp [h, Nat.add_comm]
    · simp [h]

namespace Thick

variable {T : Thick} {K : ℕ} {π : ℕ → ℕ}

variable (T) in
/- The port vertex of the end `(i, k, s)`. -/
private def pv (i k s : ℕ) : ℕ := T.vx (T.endWall i s) (T.endCol i k s) (T.W - 1) 1

private theorem lane_eq (i k : ℕ) : T.lane i k = (T.pv i k 0, T.pv i k 1) := rfl

-- Distinct lane ends at one wall sit at distinct columns.
private theorem end_eq (hG : T.Good K) {i k s i' k' s' : ℕ} (h : T.IsEnd i k s)
    (h' : T.IsEnd i' k' s')
    (hw : T.endWall i s = T.endWall i' s') (hc : T.endCol i k s = T.endCol i' k' s') :
    i = i' ∧ k = k' ∧ s = s' := by
  by_contra hne
  have := hG.sep i k s i' k' s' h h' (fun e => hne (by simp_all)) hw
  rw [hc, cdist_self] at this
  omega

private theorem sig_ext {p q : Σ _ : ℕ, ℕ} (h1 : p.1 = q.1) (h2 : p.2 = q.2) : p = q := by
  obtain ⟨a, b⟩ := p
  obtain ⟨c, d⟩ := q
  simp only at h1 h2
  subst h1; subst h2; rfl

-- In the order of the first complete columns, every weighted cut is at most `K`.
private theorem wcut_le (hG : T.Good K) (hπ : T.Lay K π) (J : ℕ) :
    wcut (T.firstFull π) T.E J ≤ K := by
  classical
  have hW : 0 < T.W := by have := hG.rings; omega
  have hlam := hG.lam_ge
  have hends : ∀ i < T.E.length, (T.E.getD i (0, 0, 0)).1 < T.m ∧
      (T.E.getD i (0, 0, 0)).2.1 < T.m ∧ (T.E.getD i (0, 0, 0)).1 ≠ (T.E.getD i (0, 0, 0)).2.1 :=
    fun i hi => by rw [List.getD_eq_getElem _ _ hi]; exact hG.ends _ (List.getElem_mem hi)
  rw [wcut_eq_sum]
  set Sp := (range T.E.length).filter
    (fun i => Apart (T.firstFull π) J (T.E.getD i (0, 0, 0)).1 (T.E.getD i (0, 0, 0)).2.1) with hSp
  -- every wall's first cut at most `J`: nothing is separated
  by_cases hall : ∀ u < T.m, T.firstFull π u ≤ J
  · have : Sp = ∅ := Finset.filter_false_of_mem fun i hi => by
      have h := hends i (Finset.mem_range.mp hi)
      have := hall _ h.1
      have := hall _ h.2.1
      simp only [apart_iff]; omega
    rw [this, Finset.sum_empty]
    exact Nat.zero_le _
  push Not at hall
  -- the next vertex `v` and its cut `θ`
  obtain ⟨v, hvmem, hvmin⟩ := Finset.exists_min_image
    ((range T.m).filter fun u => J < T.firstFull π u) (T.firstFull π)
    (let ⟨u, hu, h⟩ := hall; ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hu, h⟩⟩)
  obtain ⟨hv, hJv⟩ := Finset.mem_filter.mp hvmem
  have hv := Finset.mem_range.mp hv
  have hS : ∀ u < T.m, T.firstFull π u ≤ J →
      ∃ c < T.L u, T.Complete π (T.firstFull π v) u c := fun u hu h => by
    obtain ⟨c, hc, hcc⟩ := firstFull_spec hG hπ hu
    exact ⟨c, hc, complete_mono hcc (by omega)⟩
  have hN : ∀ u < T.m, J < T.firstFull π u → u ≠ v →
      ∀ c < T.L u, ¬ T.Complete π (T.firstFull π v) u c :=
    fun u hu hJ hne c hc h => by
      have h1 := firstFull_le hc h
      have h2 := hvmin u (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hu, hJ⟩)
      exact hne (firstFull_inj hG hπ hu hv (le_antisymm h1 h2))
  obtain ⟨cs, hcs, hcomp⟩ := firstFull_spec hG hπ hv
  have huniq : ∀ c' < T.L v, T.Complete π (T.firstFull π v) v c' → c' = cs :=
    fun c' hc' h => complete_unique hG hπ hv hc' hcs h hcomp
  obtain ⟨a, b, ha, hb, hab, habK, hua, hub⟩ := arc_exists hG hπ hv hcs hcomp huniq
  obtain ⟨Res, hRes, hResc, hRes'⟩ := ring_set hv hcs ha hb hab hcomp hua hub
  have hLv : 0 < T.L v := by omega
  have hSU : ∀ u < T.m, T.firstFull π u ≤ J → ∀ c < T.L u, ¬ T.Untouched π (T.firstFull π v) u c :=
    fun u hu h c hc hU => by
      obtain ⟨c₁, hc₁, hcc⟩ := hS u hu h
      exact no_two_walls hG hπ hu hv (by rintro rfl; omega) hc₁ hc hcc hU hcs
        (Nat.mod_lt _ hLv) hcomp hua
  -- the side of each separated edge lying in `S`
  set θ := T.firstFull π v with hθ
  let sS : ℕ → ℕ := fun i => if T.firstFull π (T.endWall i 0) ≤ J then 0 else 1
  have hside : ∀ i ∈ Sp, T.firstFull π (T.endWall i (sS i)) ≤ J ∧
      J < T.firstFull π (T.endWall i (1 - sS i)) ∧ sS i < 2 := by
    intro i hi
    have hsep := (Finset.mem_filter.mp hi).2
    have e0 : T.endWall i 0 = (T.E.getD i (0, 0, 0)).1 := by simp [endWall]
    have e1 : T.endWall i 1 = (T.E.getD i (0, 0, 0)).2.1 := by simp [endWall]
    simp only [apart_iff] at hsep
    simp only [sS]
    split_ifs with h
    · rw [show 1 - 0 = 1 by rfl, e1]; rw [e0] at h; exact ⟨by rw [e0]; exact h, by omega, by omega⟩
    · rw [show 1 - 1 = 0 by rfl, e0]; rw [e0] at h; exact ⟨by rw [e1]; omega, by omega, by omega⟩
  -- the lanes of the separated edges
  set Λ := Sp.sigma fun i => range (T.lam * (T.E.getD i (0, 0, 0)).2.2) with hΛ
  have hcardΛ : Λ.card = T.lam * ∑ i ∈ Sp, (T.E.getD i (0, 0, 0)).2.2 := by
    rw [hΛ, Finset.card_sigma, Finset.mul_sum]
    simp only [Finset.card_range]
  have hmemΛ : ∀ p ∈ Λ, p.1 ∈ Sp ∧ p.1 < T.E.length ∧ ∀ s < 2, T.IsEnd p.1 p.2 s := by
    intro p hp
    obtain ⟨h1, h2⟩ := Finset.mem_sigma.mp hp
    have hi := Finset.mem_range.mp (Finset.mem_filter.mp h1).1
    exact ⟨h1, hi, fun s hs => ⟨hi, Finset.mem_range.mp h2, hs⟩⟩
  have hpv : ∀ p ∈ Λ, ∀ s < 2, T.endWall p.1 s < T.m ∧
      T.endCol p.1 p.2 s < T.L (T.endWall p.1 s) := fun p hp s hs =>
    ⟨T.endWall_lt hG (hmemΛ p hp).2.1 s, hG.col_lt _ _ _ ((hmemΛ p hp).2.2 s hs)⟩
  let cross : (Σ _ : ℕ, ℕ) → Prop := fun p => Apart π θ (T.pv p.1 p.2 0) (T.pv p.1 p.2 1)
  set Λc := Λ.filter cross with hΛc
  set Λl := Λ.filter (fun p => ¬ cross p) with hΛl
  -- the wrong end of a lane that does not cross
  let ws : (Σ _ : ℕ, ℕ) → ℕ := fun p =>
    if π (T.pv p.1 p.2 (sS p.1)) ≤ θ then 1 - sS p.1 else sS p.1
  have hws : ∀ p ∈ Λ, ws p < 2 := fun p hp => by
    have := (hside p.1 (hmemΛ p hp).1).2.2
    simp only [ws]; split_ifs <;> omega
  let bad : (Σ _ : ℕ, ℕ) → Prop := fun p =>
    T.endWall p.1 (ws p) = v ∧ InArc (T.L v) cs a b (T.endCol p.1 p.2 (ws p))
  set X := Λl.filter bad with hX
  set Y := Λl.filter (fun p => ¬ bad p) with hY
  have hcross_iff : ∀ p ∈ Λ,
      (cross p ↔ Apart π θ (T.pv p.1 p.2 (sS p.1)) (T.pv p.1 p.2 (1 - sS p.1))) := by
    intro p hp
    have h2 := (hside p.1 (hmemΛ p hp).1).2.2
    simp only [cross]
    rcases (show sS p.1 = 0 ∨ sS p.1 = 1 by omega) with h | h <;> rw [h]
    exact apart_comm
  have hlast : ∀ p ∈ Λ, ∀ s < 2, T.pv p.1 p.2 s =
      T.vx (T.endWall p.1 s) (T.endCol p.1 p.2 s) (T.W - 1) 1 := fun _ _ _ _ => rfl
  -- the wrong end of a lane that does not cross sits in a mixed column
  have hmixY : ∀ p ∈ Y, T.Mixed π θ (T.endWall p.1 (ws p)) (T.endCol p.1 p.2 (ws p)) := by
    intro p hp
    obtain ⟨hpl, hnb⟩ := Finset.mem_filter.mp hp
    obtain ⟨hpΛ, hnc⟩ := Finset.mem_filter.mp hpl
    obtain ⟨hS0, hS1, hs2⟩ := hside p.1 (hmemΛ p hpΛ).1
    have hnc' := (hcross_iff p hpΛ).not.mp hnc
    simp only [apart_iff] at hnc'
    by_cases h0 : π (T.pv p.1 p.2 (sS p.1)) ≤ θ
    · have hws' : ws p = 1 - sS p.1 := by simp only [ws]; rw [ite_eq_left h0]
      have h1 : π (T.pv p.1 p.2 (1 - sS p.1)) ≤ θ := by
        by_contra h; exact hnc' (Or.inl ⟨h0, by omega⟩)
      rw [hws']
      refine ⟨fun hc => ?_, fun hu => ?_⟩
      · by_cases hwv : T.endWall p.1 (1 - sS p.1) = v
        · have hcol := (hpv p hpΛ (1 - sS p.1) (by omega)).2
          rw [hwv] at hc hcol
          have := huniq _ hcol hc
          apply hnb
          change T.endWall p.1 (ws p) = v ∧ InArc (T.L v) cs a b (T.endCol p.1 p.2 (ws p))
          rw [hws']
          exact ⟨hwv, Or.inl ⟨0, Nat.zero_le _, by rw [this, Nat.add_zero, Nat.mod_eq_of_lt hcs]⟩⟩
        · exact hN _ (hpv p hpΛ _ (by omega)).1 hS1 hwv _ (hpv p hpΛ _ (by omega)).2 hc
      · have := hu (T.W - 1) (by omega) 1 (by omega)
        rw [hlast p hpΛ _ (by omega)] at h1
        omega
    · have hws' : ws p = sS p.1 := by simp only [ws]; rw [ite_eq_right h0]
      rw [hws']
      refine ⟨fun hc => ?_, fun hu => hSU _ (hpv p hpΛ _ hs2).1 hS0 _ (hpv p hpΛ _ hs2).2 hu⟩
      have := hc (T.W - 1) (by omega) 1 (by omega)
      rw [hlast p hpΛ _ hs2] at h0
      omega
  have hYΛ : ∀ p ∈ Y, p ∈ Λ := fun p hp =>
    (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1
  have hinjY : Set.InjOn
      (fun p : (Σ _ : ℕ, ℕ) => T.colE π θ (T.endWall p.1 (ws p)) (T.endCol p.1 p.2 (ws p))) Y := by
    intro p hp q hq h
    have hpΛ := hYΛ p hp
    have hqΛ := hYΛ q hq
    obtain ⟨hw, hc⟩ := colE_inj (hpv p hpΛ _ (hws p hpΛ)).1 (hpv p hpΛ _ (hws p hpΛ)).2
      (hmixY p hp) (hpv q hqΛ _ (hws q hqΛ)).1 (hpv q hqΛ _ (hws q hqΛ)).2 (hmixY q hq) h
    obtain ⟨h1, h2, -⟩ := end_eq hG ((hmemΛ p hpΛ).2.2 _ (hws p hpΛ))
      ((hmemΛ q hqΛ).2.2 _ (hws q hqΛ)) hw hc
    exact sig_ext h1 h2
  have hinjC : Set.InjOn (fun p : (Σ _ : ℕ, ℕ) => T.lane p.1 p.2) Λc := by
    intro p hp q hq h
    have hpΛ := (Finset.mem_filter.mp hp).1
    have hqΛ := (Finset.mem_filter.mp hq).1
    have h0 := congrArg Prod.fst h
    simp only [lane_eq, pv] at h0
    obtain ⟨hw, hc, -, -⟩ := T.vx_inj (hpv p hpΛ 0 (by omega)).2 (by omega) (by omega)
      (hpv q hqΛ 0 (by omega)).2 (by omega) (by omega) h0
    obtain ⟨h1, h2, -⟩ := end_eq hG ((hmemΛ p hpΛ).2.2 0 (by omega))
      ((hmemΛ q hqΛ).2.2 0 (by omega)) hw hc
    exact sig_ext h1 h2
  have hCmem : ∀ p ∈ Λc, T.lane p.1 p.2 ∈ T.Cut π θ := fun p hp => by
    have hpΛ := (Finset.mem_filter.mp hp).1
    unfold Cut
    rw [Finset.mem_filter, List.mem_toFinset]
    exact ⟨T.mem_lane (hmemΛ p hpΛ).2.1 ((hmemΛ p hpΛ).2.2 0 (by omega)).2.1,
      (Finset.mem_filter.mp hp).2⟩
  have hYmem : ∀ p ∈ Y,
      T.colE π θ (T.endWall p.1 (ws p)) (T.endCol p.1 p.2 (ws p)) ∈ T.Cut π θ :=
    fun p hp => (colE_spec (hpv p (hYΛ p hp) _ (hws p (hYΛ p hp))).1
      (hpv p (hYΛ p hp) _ (hws p (hYΛ p hp))).2 (hmixY p hp)).1
  -- a lane joins two different walls
  have hlane_two : ∀ p ∈ Λc, ∀ w c r β c' r' β', c < T.L w → r < T.W → β < 2 →
      c' < T.L w → r' < T.W → β' < 2 →
        T.lane p.1 p.2 ≠ (T.vx w c r β, T.vx w c' r' β') := by
    intro p hp w c r β c' r' β' hc hr hβ hc' hr' hβ' h
    have hpΛ := (Finset.mem_filter.mp hp).1
    have hi := (hmemΛ p hpΛ).2.1
    simp only [lane_eq, pv, Prod.mk.injEq] at h
    have w0 := T.vx_wall (hpv p hpΛ 0 (by omega)).2 (by omega) (by omega) hc hr hβ h.1
    have w1 := T.vx_wall (hpv p hpΛ 1 (by omega)).2 (by omega) (by omega) hc' hr' hβ' h.2
    have hne := (hends p.1 hi).2.2
    simp only [endWall, ite_true, show (1 : ℕ) ≠ 0 by omega, ite_false] at w0 w1
    exact hne (w0.trans w1.symm)
  have d1 : Disjoint (Λc.image fun p => T.lane p.1 p.2)
      (Y.image fun p => T.colE π θ (T.endWall p.1 (ws p)) (T.endCol p.1 p.2 (ws p))) := by
    rw [Finset.disjoint_left]
    intro e he he'
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp he
    obtain ⟨q, hq, hpq⟩ := Finset.mem_image.mp he'
    have hqΛ := hYΛ q hq
    obtain ⟨-, r, hr, β, hβ, r', hr', β', hβ', eq⟩ := colE_spec (hpv q hqΛ _ (hws q hqΛ)).1
      (hpv q hqΛ _ (hws q hqΛ)).2 (hmixY q hq)
    rw [eq] at hpq
    exact hlane_two p hp _ _ _ _ _ _ _ (hpv q hqΛ _ (hws q hqΛ)).2 hr hβ
      (hpv q hqΛ _ (hws q hqΛ)).2 hr' hβ' hpq.symm
  have d2 : Disjoint ((Λc.image fun p => T.lane p.1 p.2) ∪
      (Y.image fun p => T.colE π θ (T.endWall p.1 (ws p)) (T.endCol p.1 p.2 (ws p)))) Res := by
    rw [Finset.disjoint_left]
    intro e he he'
    obtain ⟨c, c', r, β, β', ep, hc, hc', hr, hβ, hβ', hia, hia'⟩ := hRes' e he'
    rcases Finset.mem_union.mp he with h | h
    · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp h
      exact hlane_two p hp _ _ _ _ _ _ _ hc hr hβ hc' hr hβ' ep
    · obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp h
      have hqΛ := hYΛ q hq
      obtain ⟨-, r₁, hr₁, β₁, hβ₁, r₂, hr₂, β₂, hβ₂, eq⟩ := colE_spec (hpv q hqΛ _ (hws q hqΛ)).1
        (hpv q hqΛ _ (hws q hqΛ)).2 (hmixY q hq)
      rw [eq] at ep
      obtain ⟨hw, hcc, -, -⟩ := T.vx_inj (hpv q hqΛ _ (hws q hqΛ)).2 hr₁ hβ₁ hc hr hβ
        (congrArg Prod.fst ep)
      exact (Finset.mem_filter.mp hq).2 ⟨hw, hcc ▸ hia⟩
  -- at most one lane has its wrong end on the arc
  have hXc : X.card ≤ 1 := by
    rw [Finset.card_le_one]
    intro p hp q hq
    obtain ⟨hpl, hpw, hpa⟩ := Finset.mem_filter.mp hp
    obtain ⟨hql, hqw, hqa⟩ := Finset.mem_filter.mp hq
    have hpΛ := (Finset.mem_filter.mp hpl).1
    have hqΛ := (Finset.mem_filter.mp hql).1
    by_contra hne
    have hsep := hG.sep p.1 p.2 (ws p) q.1 q.2 (ws q) ((hmemΛ p hpΛ).2.2 _ (hws p hpΛ))
      ((hmemΛ q hqΛ).2.2 _ (hws q hqΛ))
      (fun h => hne (sig_ext (congrArg Prod.fst h) (congrArg (fun x => x.2.1) h)))
      (hpw.trans hqw.symm)
    rw [hpw] at hsep
    have := cdist_arc hcs hab hpa hqa
    omega
  -- the count
  have hsplit : Λc.card + Λl.card = Λ.card := Finset.card_filter_add_card_filter_not _
  have hsplit' : X.card + Y.card = Λl.card := Finset.card_filter_add_card_filter_not _
  have hsub : (Λc.image fun p => T.lane p.1 p.2) ∪
      (Y.image fun p => T.colE π θ (T.endWall p.1 (ws p)) (T.endCol p.1 p.2 (ws p))) ∪ Res ⊆
        T.Cut π θ := by
    refine Finset.union_subset (Finset.union_subset ?_ ?_) hRes
    · intro e he
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp he
      exact hCmem p hp
    · intro e he
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp he
      exact hYmem p hp
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint d2, Finset.card_union_of_disjoint d1,
    Finset.card_image_of_injOn hinjC, Finset.card_image_of_injOn hinjY, hResc] at hcard
  have hcut := hπ.cut θ
  have hbound : T.bound K = 2 * T.W + 1 + T.lam * K := rfl
  have hfin : T.lam * ∑ i ∈ Sp, (T.E.getD i (0, 0, 0)).2.2 ≤ T.lam * K + 2 := by
    rw [← hcardΛ]
    unfold Cut at hcard
    omega
  by_contra hgt
  push Not at hgt
  have : T.lam * (K + 1) ≤ T.lam * ∑ i ∈ Sp, (T.E.getD i (0, 0, 0)).2.2 :=
    Nat.mul_le_mul_left _ hgt
  nlinarith

end Thick


namespace Thick

variable (T : Thick)

-- A layout of the thickening with cuts at most `2 W + 1 + lam K` gives a weighted layout with
-- cuts at most `K`.
theorem lower {K : ℕ} (hG : T.Good K)
    (h : MinimumCutLinearArrangement.MinimumCutLinearArrangementFeasible (T.inst K)) :
    WLayout T.m T.E K := by
  obtain ⟨π, hπ⟩ := lay_of_feasible hG h
  exact ⟨T.firstFull π, fun u hu v hv huv => firstFull_inj hG hπ hu hv huv,
    fun J => wcut_le hG hπ J⟩

end Thick

end Internal
end MetaMathlibExt.Complexity.NPComplete.MinimumCutLinearArrangementPlanarMaxDegreeThree
