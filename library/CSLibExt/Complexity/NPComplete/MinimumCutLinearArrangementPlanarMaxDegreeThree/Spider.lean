/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.MinimumCutLinearArrangementPlanarMaxDegreeThree.Wall
public import CSLibExt.Complexity.NPComplete.MinimumCutLinearArrangementTwoSubdivisionPlanarSatDecPolyManyOneRedMinimumCutLinearArrangementTwoSubdivisionPlanar

/-!
# Chapter 1. The weighted spider and its thickening

The reduction of 3-COLOR to cutwidth on planar 2-subdivision graphs
(`MinimumCutLinearArrangementTwoSubdivisionPlanar`) builds, from a graph on `n` vertices with
edge list `es`, a weighted *spider*: a center `0` and `N = Nc n es` chains of `cl R`
vertices (`R = Rc n es`), the `s`-th edge of chain `j` joining `eu R j s` to `ev R j s` with
weight `wt (ac n es) (bc n es) j s`. From that module's lemmas, `spider_iff` proves here, for
`n ≥ 1` vertices and edges joining distinct vertices below `n`, that the graph is 3-colorable
exactly when the spider has a layout with every weighted cut at most `bc n es 0`: a
3-coloring gives a balanced set of columns (`col_to_U`) and with it a layout of that module's
graph (`backward`), whose cuts bound those of the spider (`spiderCross_le`); a layout of the spider
gives a balanced set through the cuts beside the center and beside each chain (`right_side`), and
a balanced set gives a 3-coloring (`U_to_col`).

Here the spider is thickened (`graphThick`) with `W = 3 K + 1` rings, `3` lanes per unit of
weight, `K = bc n es 0`, and ports spaced `S = 9 K + 6` columns apart: the center's wall has
its ports on its top side, one block of slots per chain; a chain vertex's wall has the ports of
the edge to the next vertex on its top side and those of the edge to the previous vertex, in
mirror order, on its bottom side (`spider_good`).
-/

@[expose] public section

open MetaMathlibExt.Complexity.NPComplete.MinimumCutLinearArrangementTwoSubdivisionPlanar
  (Nc Rc ac bc cl wt dv eu ev nS spiderCross)

open MetaMathlibExt.Complexity.NPComplete.MinimumCutLinearArrangementTwoSubdivisionPlanar
  (Hyp inst src_hyp col_to_U U_to_col backward spiderCross_le right_side spiderCross_rev cl_pos
    wt_le dv_lt dv_ne_zero dv_inj eu_zero eu_succ ev_eq nS_le_n)

namespace MetaMathlibExt.Complexity.NPComplete.MinimumCutLinearArrangementPlanarMaxDegreeThree
namespace Internal

open Finset

-- The weighted spider: the edge `(eu R j s, ev R j s)` of weight `wt a b j s` for every chain
-- `j < N` and step `s < cl R`, in this order.
@[nolint docBlame] def spiderE (N R : ℕ) (a : ℕ → ℕ → ℕ) (b : ℕ → ℕ) : List WEdge :=
  (List.range N).flatMap fun j => (List.range (cl R)).map fun s => (eu R j s, ev R j s, wt a b j s)

private theorem sum_filter_map {α : Type*} (l : List α) (p : α → Bool) (f : α → ℕ) :
    ((l.filter p).map f).sum = (l.map fun x => if p x then f x else 0).sum := by
  induction l with
  | nil => rfl
  | cons x l ih => by_cases h : p x <;> simp [h, ih]

private theorem sum_map_flatMap {α β : Type*} (l : List α) (g : α → List β) (f : β → ℕ) :
    ((l.flatMap g).map f).sum = (l.map fun x => ((g x).map f).sum).sum := by
  induction l with
  | nil => rfl
  | cons x l ih => simp [ih]

private theorem sum_map_range (n : ℕ) (f : ℕ → ℕ) :
    ((List.range n).map f).sum = ∑ i ∈ range n, f i := by
  rw [← List.sum_toFinset _ List.nodup_range, List.toFinset_range]

-- The weighted cut of the spider is the spider cut of the 2-subdivision module.
private theorem wcut_spiderE (N R : ℕ) (a : ℕ → ℕ → ℕ) (b : ℕ → ℕ) (pos : ℕ → ℕ) (J : ℕ) :
    wcut pos (spiderE N R a b) J = spiderCross N R a b pos J := by
  unfold wcut spiderE spiderCross
  rw [sum_filter_map, sum_map_flatMap, sum_map_range]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [List.map_map, sum_map_range]
  refine Finset.sum_congr rfl fun s _ => ?_
  by_cases h : MinimumCutLinearArrangementTwoSubdivisionPlanar.Sep pos J (eu R j s) (ev R j s)
  · simp [h]
  · simp [h]

-- Columns of a chain wall: top side `0 .. T - 1` with `T = (Q + 1) S`, right corner `T`,
-- bottom side `T + 1 .. 2 T`, left corner `2 T + 1`.
@[nolint docBlame] def chainTop (S Q : ℕ) : ℕ := (Q + 1) * S

-- Columns of the center's wall: top side `0 .. N (Q + 2) S - 1`, then two corner columns.
@[nolint docBlame] def centerTop (N S Q : ℕ) : ℕ := N * (Q + 2) * S

-- The thickened spider with `W` rings, port spacing `S` and at most `Q` lanes per edge.
@[nolint docBlame] def spiderThick (N R : ℕ) (a : ℕ → ℕ → ℕ) (b : ℕ → ℕ) (W S Q : ℕ) : Thick where
  m := nS N R
  E := spiderE N R a b
  W := W
  lam := 3
  L u := if u = 0 then centerTop N S Q + 2 else 2 * chainTop S Q + 2
  port i k :=
    (if i % cl R = 0 then ((i / cl R) * (Q + 2) + k + 1) * S else (k + 1) * S,
      2 * chainTop S Q + 1 - (k + 1) * S)

-- The weighted bound, the rings, the port spacing and the lane slots for a graph.
@[nolint docBlame] def graphK (n : ℕ) (es : List (ℕ × ℕ)) : ℕ := bc n es 0

@[nolint docBlame] def graphThick (n : ℕ) (es : List (ℕ × ℕ)) : Thick :=
  spiderThick (Nc n es) (Rc n es) (ac n es) (bc n es) (3 * graphK n es + 1)
    (9 * graphK n es + 6) (3 * (bc n es 0 + ac n es 0 0))

/-! ### Lane ends of the thickened spider -/

section Slots

variable {N R : ℕ} {a : ℕ → ℕ → ℕ} {b : ℕ → ℕ}

-- The edges of the spider, listed by their index.
theorem spiderE_eq (hc : 0 < cl R) :
    spiderE N R a b = (List.range (N * cl R)).map fun i =>
      (eu R (i / cl R) (i % cl R), ev R (i / cl R) (i % cl R), wt a b (i / cl R) (i % cl R)) := by
  unfold spiderE
  induction N with
  | zero => simp
  | succ N ih =>
    rw [List.range_succ, List.flatMap_append, ih, Nat.succ_mul, List.range_add, List.map_append,
      List.map_map]
    congr 1
    rw [List.flatMap_singleton]
    refine List.map_congr_left fun s hs => ?_
    rw [List.mem_range] at hs
    have h1 : (N * cl R + s) / cl R = N := by
      rw [Nat.mul_comm, Nat.mul_add_div hc, Nat.div_eq_of_lt hs, Nat.add_zero]
    have h2 : (N * cl R + s) % cl R = s := by
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hs]
    simp only [Function.comp_apply, h1, h2]

private theorem spiderE_length (hc : 0 < cl R) : (spiderE N R a b).length = N * cl R := by
  rw [spiderE_eq hc, List.length_map, List.length_range]

private theorem spiderE_getD {j t : ℕ} (hj : j < N) (ht : t < cl R) :
    (spiderE N R a b).getD (j * cl R + t) (0, 0, 0) = (eu R j t, ev R j t, wt a b j t) := by
  have hc : 0 < cl R := by omega
  have hi : j * cl R + t < N * cl R := by
    have : (j + 1) * cl R ≤ N * cl R := Nat.mul_le_mul_right _ hj
    rw [Nat.succ_mul] at this
    omega
  have h1 : (j * cl R + t) / cl R = j := by
    rw [Nat.mul_comm, Nat.mul_add_div hc, Nat.div_eq_of_lt ht, Nat.add_zero]
  have h2 : (j * cl R + t) % cl R = t := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt ht]
  rw [spiderE_eq hc, List.getD_eq_getElem _ _ (by simpa using hi)]
  simp [h1, h2]

-- A lane end sits on the center, on a chain vertex in the edge to the next one, or on a chain
-- vertex in the edge to the previous one.
private theorem end_cases (H : Hyp N R a b) {W S Q i k s : ℕ} (hQ : Q = 3 * (b 0 + a 0 0))
    (h : (spiderThick N R a b W S Q).IsEnd i k s) :
    ∃ j < N, k < Q ∧
      ((s = 0 ∧ i = j * cl R ∧ (spiderThick N R a b W S Q).endWall i s = 0 ∧
          (spiderThick N R a b W S Q).endCol i k s = (j * (Q + 2) + k + 1) * S) ∨
        (∃ t, t + 1 < cl R ∧ s = 0 ∧ i = j * cl R + (t + 1) ∧
          (spiderThick N R a b W S Q).endWall i s = dv R j t ∧
          (spiderThick N R a b W S Q).endCol i k s = (k + 1) * S) ∨
        ∃ t < cl R, s = 1 ∧ i = j * cl R + t ∧
          (spiderThick N R a b W S Q).endWall i s = dv R j t ∧
          (spiderThick N R a b W S Q).endCol i k s = 2 * ((Q + 1) * S) + 1 - (k + 1) * S) := by
  have hc : 0 < cl R := cl_pos H
  obtain ⟨hi, hk, hs⟩ := h
  change i < (spiderE N R a b).length at hi
  change k < 3 * ((spiderE N R a b).getD i (0, 0, 0)).2.2 at hk
  rw [spiderE_length hc] at hi
  obtain ⟨j, t, ht, rfl⟩ : ∃ j t, t < cl R ∧ i = j * cl R + t :=
    ⟨i / cl R, i % cl R, Nat.mod_lt _ hc, by rw [Nat.mul_comm]; exact (Nat.div_add_mod i _).symm⟩
  have hj : j < N := by
    by_contra hj
    have : N * cl R ≤ j * cl R := Nat.mul_le_mul_right _ (by omega)
    omega
  have hg := spiderE_getD (a := a) (b := b) hj ht
  rw [hg] at hk
  have h1 : (j * cl R + t) / cl R = j := by
    rw [Nat.mul_comm, Nat.mul_add_div hc, Nat.div_eq_of_lt ht, Nat.add_zero]
  have h2 : (j * cl R + t) % cl R = t := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt ht]
  have hw : wt a b j t ≤ b 0 + a 0 0 := wt_le H hj ht
  refine ⟨j, hj, by dsimp only at hk; omega, ?_⟩
  unfold Thick.endWall Thick.endCol spiderThick chainTop
  dsimp only
  rw [hg]
  dsimp only
  obtain rfl | rfl : s = 0 ∨ s = 1 := by omega
  · rcases Nat.eq_zero_or_pos t with rfl | ht0
    · rw [Nat.add_zero] at h1 h2
      exact Or.inl ⟨rfl, by omega, by simp [eu_zero], by simp [h1, h2]⟩
    · obtain ⟨t, rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
      refine Or.inr (Or.inl ⟨t, ht, rfl, rfl, by simp [eu_succ], ?_⟩)
      simp [h2]
  · refine Or.inr (Or.inr ⟨t, ht, rfl, rfl, by simp [ev_eq], ?_⟩)
    simp

private theorem le_cdist {L S c d : ℕ} (hc : c < L) (hd : d < L)
    (h : (c + S ≤ d ∧ d + S ≤ c + L) ∨ (d + S ≤ c ∧ c + S ≤ d + L)) : S ≤ Thick.cdist L c d := by
  unfold Thick.cdist
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rcases Nat.eq_zero_or_pos S with rfl | hS
    · omega
    rw [Nat.mod_eq_of_lt (show c + L - d < L by omega), show d + L - c = (d - c) + L by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt (show d - c < L by omega)]
    omega
  · rcases Nat.eq_zero_or_pos S with rfl | hS
    · omega
    rw [Nat.mod_eq_of_lt (show d + L - c < L by omega), show c + L - d = (c - d) + L by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt (show c - d < L by omega)]
    omega

private theorem mul_step {x y S : ℕ} (h : x < y) : x * S + S ≤ y * S := by
  rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ h

private theorem spiderThick_good (H : Hyp N R a b) {S Q : ℕ} (hS : S = 9 * b 0 + 6)
    (hQ : Q = 3 * (b 0 + a 0 0)) : (spiderThick N R a b (3 * b 0 + 1) S Q).Good (b 0) := by
  have hc := cl_pos H
  have hN := H.hN
  have hb : (spiderThick N R a b (3 * b 0 + 1) S Q).bound (b 0) + 3 = S := by
    unfold Thick.bound spiderThick; dsimp only; omega
  have hL0 : (spiderThick N R a b (3 * b 0 + 1) S Q).L 0 = N * (Q + 2) * S + 2 := by
    simp [spiderThick, centerTop]
  have hL1 : ∀ j t, (spiderThick N R a b (3 * b 0 + 1) S Q).L (dv R j t) =
      2 * ((Q + 1) * S) + 2 := fun j t => by
    simp [spiderThick, chainTop, dv_ne_zero]
  -- slots of the center
  have slot : ∀ {j k : ℕ}, j < N → k < Q → j * (Q + 2) + k + 1 + 1 ≤ N * (Q + 2) := by
    intro j k hj hk
    have : j * (Q + 2) + (Q + 2) ≤ N * (Q + 2) := mul_step hj
    omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro e he
    change e ∈ spiderE N R a b at he
    unfold spiderE at he
    simp only [List.mem_flatMap, List.mem_map, List.mem_range] at he
    obtain ⟨j, hj, s, hs, rfl⟩ := he
    change eu R j s < nS N R ∧ ev R j s < nS N R ∧ eu R j s ≠ ev R j s
    rcases Nat.eq_zero_or_pos s with rfl | hs0
    · rw [eu_zero, ev_eq]
      exact ⟨by unfold nS; omega, dv_lt hj hs, (dv_ne_zero j 0).symm⟩
    · obtain ⟨s, rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
      rw [eu_succ, ev_eq]
      exact ⟨dv_lt hj (by omega), dv_lt hj hs, by unfold dv; omega⟩
  · intro i k s h
    obtain ⟨j, hj, hk, ⟨-, -, hw, hcol⟩ | ⟨t, ht, -, -, hw, hcol⟩ | ⟨t, ht, -, -, hw, hcol⟩⟩ :=
      end_cases H hQ h
    · rw [hw, hcol, hL0]
      have := mul_step (S := S) (Nat.lt_of_succ_le (slot hj hk))
      omega
    · rw [hw, hcol, hL1]
      have := mul_step (S := S) (show k + 1 < Q + 1 by omega)
      omega
    · rw [hw, hcol, hL1]
      omega
  · intro i k s i' k' s' h h' hne hwall
    rw [hb]
    obtain ⟨j, hj, hk, ⟨rfl, rfl, hw, hcol⟩ | ⟨t, ht, rfl, rfl, hw, hcol⟩ |
      ⟨t, ht, rfl, rfl, hw, hcol⟩⟩ := end_cases H hQ h <;>
    obtain ⟨j', hj', hk', ⟨rfl, rfl, hw', hcol'⟩ | ⟨t', ht', rfl, rfl, hw', hcol'⟩ |
      ⟨t', ht', rfl, rfl, hw', hcol'⟩⟩ := end_cases H hQ h' <;>
    rw [hw, hw'] at hwall
    · -- two slots of the center
      rw [hw, hcol, hcol', hL0]
      have e1 := mul_step (S := S) (Nat.lt_of_succ_le (slot hj hk))
      have e2 := mul_step (S := S) (Nat.lt_of_succ_le (slot hj' hk'))
      have hx : j * (Q + 2) + k + 1 < j' * (Q + 2) + k' + 1 ∨
          j' * (Q + 2) + k' + 1 < j * (Q + 2) + k + 1 := by
        rcases Nat.lt_trichotomy j j' with hlt | rfl | hlt
        · have : j * (Q + 2) + (Q + 2) ≤ j' * (Q + 2) := mul_step hlt
          omega
        · have : k ≠ k' := fun hk => hne (by rw [hk])
          omega
        · have : j' * (Q + 2) + (Q + 2) ≤ j * (Q + 2) := mul_step hlt
          omega
      refine le_cdist (by omega) (by omega) ?_
      rcases hx with hx | hx
      · have := mul_step (S := S) hx
        exact Or.inl ⟨by omega, by omega⟩
      · have := mul_step (S := S) hx
        exact Or.inr ⟨by omega, by omega⟩
    · exact absurd hwall.symm (dv_ne_zero _ _)
    · exact absurd hwall.symm (dv_ne_zero _ _)
    · exact absurd hwall (dv_ne_zero _ _)
    · -- two slots of the top side of a chain wall
      obtain ⟨rfl, rfl⟩ := dv_inj H (by omega) (by omega) hwall
      have : k ≠ k' := fun hk => hne (by rw [hk])
      rw [hw, hcol, hcol', hL1]
      have e1 := mul_step (S := S) (show k + 1 < Q + 1 by omega)
      have e2 := mul_step (S := S) (show k' + 1 < Q + 1 by omega)
      refine le_cdist (by omega) (by omega) ?_
      rcases Nat.lt_or_gt_of_ne this with hx | hx
      · have := mul_step (S := S) (show k + 1 < k' + 1 by omega)
        exact Or.inl ⟨by omega, by omega⟩
      · have := mul_step (S := S) (show k' + 1 < k + 1 by omega)
        exact Or.inr ⟨by omega, by omega⟩
    · -- a slot of the top side and one of the bottom side
      rw [hw, hcol, hcol', hL1]
      have e1 := mul_step (S := S) (show k + 1 < Q + 1 by omega)
      have e2 := mul_step (S := S) (show k' + 1 < Q + 1 by omega)
      have e3 := mul_step (S := S) (show 0 < k' + 1 by omega)
      refine le_cdist (by omega) (by omega) (Or.inl ⟨by omega, by omega⟩)
    · exact absurd hwall (dv_ne_zero _ _)
    · -- a slot of the bottom side and one of the top side
      rw [hw, hcol, hcol', hL1]
      have e1 := mul_step (S := S) (show k + 1 < Q + 1 by omega)
      have e2 := mul_step (S := S) (show k' + 1 < Q + 1 by omega)
      have e3 := mul_step (S := S) (show 0 < k + 1 by omega)
      refine le_cdist (by omega) (by omega) (Or.inr ⟨by omega, by omega⟩)
    · -- two slots of the bottom side of a chain wall
      obtain ⟨rfl, rfl⟩ := dv_inj H ht ht' hwall
      have : k ≠ k' := fun hk => hne (by rw [hk])
      rw [hw, hcol, hcol', hL1]
      have e1 := mul_step (S := S) (show k + 1 < Q + 1 by omega)
      have e2 := mul_step (S := S) (show k' + 1 < Q + 1 by omega)
      have e3 := mul_step (S := S) (show 0 < k + 1 by omega)
      have e4 := mul_step (S := S) (show 0 < k' + 1 by omega)
      refine le_cdist (by omega) (by omega) ?_
      rcases Nat.lt_or_gt_of_ne this with hx | hx
      · have := mul_step (S := S) (show k + 1 < k' + 1 by omega)
        exact Or.inr ⟨by omega, by omega⟩
      · have := mul_step (S := S) (show k' + 1 < k + 1 by omega)
        exact Or.inl ⟨by omega, by omega⟩
  · intro u hu
    rw [hb]
    rcases Nat.eq_zero_or_pos u with rfl | hu0
    · rw [hL0]
      have : 1 * S ≤ N * (Q + 2) * S :=
        Nat.mul_le_mul_right _ (Nat.mul_pos (by omega) (by omega))
      omega
    · have : (spiderThick N R a b (3 * b 0 + 1) S Q).L u = 2 * ((Q + 1) * S) + 2 := by
        simp [spiderThick, chainTop, Nat.pos_iff_ne_zero.mp hu0]
      rw [this]
      have : 1 * S ≤ (Q + 1) * S := Nat.mul_le_mul_right _ (by omega)
      omega
  · change 1 + 3 * b 0 < 2 * (3 * b 0 + 1)
    omega
  · exact le_rfl

end Slots

-- The thickened spider of a graph satisfies the hypotheses of chapters 2 to 4.
theorem spider_good (n : ℕ) (es : List (ℕ × ℕ)) (hn : 1 ≤ n)
    (hes : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) :
    (graphThick n es).Good (graphK n es) :=
  spiderThick_good (src_hyp hn fun e he => ⟨(hes e he).1, (hes e he).2.1⟩) rfl rfl

/-! ### Layouts of the spider and colorings -/

-- Injective positions of `0, ..., m - 1` can be replaced by injective positions of
-- `0, ..., n - 1` below `n` with the same cuts between the first `m` vertices.
private theorem normalize {m n : ℕ} (hmn : m ≤ n) (pos : ℕ → ℕ)
    (hinj : ∀ u < m, ∀ v < m, pos u = pos v → u = v) :
    ∃ pos' : ℕ → ℕ, (∀ v < n, pos' v < n) ∧ (∀ v < n, ∀ w < n, pos' v = pos' w → v = w) ∧
      ∀ J, ∃ J', ∀ u < m, (pos' u ≤ J ↔ pos u ≤ J') := by
  set rk : ℕ → ℕ := fun v => ((range m).filter fun u => pos u < pos v).card with hrk
  have mono : ∀ {u v}, pos u ≤ pos v → rk u ≤ rk v := fun {u v} h =>
    Finset.card_le_card fun w hw => by
      rw [mem_filter] at hw ⊢
      exact ⟨hw.1, by omega⟩
  have strict : ∀ {u v}, u < m → pos u < pos v → rk u < rk v := fun {u v} hu h =>
    Finset.card_lt_card ((Finset.ssubset_iff_of_subset fun w hw => by
      rw [mem_filter] at hw ⊢
      exact ⟨hw.1, by omega⟩).mpr ⟨u, by simp [hu, h], by simp⟩)
  have lt : ∀ {v}, v < m → rk v < m := fun {v} hv => by
    have : ((range m).filter fun u => pos u < pos v).card < (range m).card :=
      Finset.card_lt_card ((Finset.ssubset_iff_of_subset (Finset.filter_subset _ _)).mpr
        ⟨v, by simp [hv], by simp⟩)
    simpa using this
  refine ⟨fun v => if v < m then rk v else v, fun v hv => ?_, fun v hv w hw h => ?_, fun J => ?_⟩
  · dsimp only
    split_ifs with h
    · have := lt h; omega
    · exact hv
  · dsimp only at h
    split_ifs at h with h1 h2 h2
    · refine hinj v h1 w h2 ?_
      rcases Nat.lt_trichotomy (pos v) (pos w) with h3 | h3 | h3
      · have := strict h1 h3; omega
      · exact h3
      · have := strict h2 h3; omega
    · have := lt h1; omega
    · have := lt h2; omega
    · exact h
  · refine ⟨((range m).filter fun u => rk u ≤ J).sup pos, fun u hu => ?_⟩
    dsimp only
    rw [ite_eq_left hu]
    constructor
    · intro h
      exact Finset.le_sup (f := pos) (by simp [hu, h])
    · intro h
      obtain ⟨u₀, hu₀, hmin⟩ := Finset.exists_min_image (range m) pos ⟨u, mem_range.mpr hu⟩
      have h0 : rk u₀ = 0 := by
        rw [hrk]
        refine Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun w hw => ?_)
        have := hmin w hw
        omega
      have hne : ((range m).filter fun u => rk u ≤ J).Nonempty :=
        ⟨u₀, by rw [mem_filter]; exact ⟨hu₀, by omega⟩⟩
      obtain ⟨w, hw, hsup⟩ := Finset.exists_mem_eq_sup _ hne pos
      rw [hsup] at h
      rw [mem_filter] at hw
      exact le_trans (mono h) hw.2

-- The spider cut depends only on which vertices are placed.
private theorem spiderCross_congr {N R : ℕ} {a : ℕ → ℕ → ℕ} {b : ℕ → ℕ} {pos pos' : ℕ → ℕ}
    {J J' : ℕ} (h : ∀ u < nS N R, (pos' u ≤ J ↔ pos u ≤ J')) :
    spiderCross N R a b pos' J = spiderCross N R a b pos J' := by
  unfold spiderCross
  refine Finset.sum_congr rfl fun j hj => Finset.sum_congr rfl fun s hs => ?_
  rw [mem_range] at hj hs
  have h1 : eu R j s < nS N R := by
    rcases Nat.eq_zero_or_pos s with rfl | hs0
    · rw [eu_zero]; unfold nS; omega
    · obtain ⟨s, rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
      rw [eu_succ]; exact dv_lt hj (by omega)
  have e1 := h _ h1
  have e2 := h (ev R j s) (dv_lt hj hs)
  have : MinimumCutLinearArrangementTwoSubdivisionPlanar.Sep pos' J (eu R j s) (ev R j s) ↔
      MinimumCutLinearArrangementTwoSubdivisionPlanar.Sep pos J' (eu R j s) (ev R j s) := by
    unfold MinimumCutLinearArrangementTwoSubdivisionPlanar.Sep; omega
  by_cases h' : MinimumCutLinearArrangementTwoSubdivisionPlanar.Sep pos J' (eu R j s) (ev R j s)
  · rw [ite_eq_left h', ite_eq_left (this.mpr h')]
  · rw [ite_eq_right h', ite_eq_right fun h'' => h' (this.mp h'')]

-- A layout of the spider with cuts at most `b 0` gives a set of columns with the target sums.
private theorem balanced {N R : ℕ} {a : ℕ → ℕ → ℕ} {b : ℕ → ℕ} (H : Hyp N R a b) (pos : ℕ → ℕ)
    (hrange : ∀ v < (inst N R a b).1, pos v < (inst N R a b).1)
    (hinj : ∀ v < (inst N R a b).1, ∀ w < (inst N R a b).1, pos v = pos w → v = w)
    (hcut : ∀ J, J + 1 < (inst N R a b).1 → spiderCross N R a b pos J ≤ b 0) :
    ∃ U ⊆ range N, ∀ i < R, ∑ j ∈ U, a i j = b i := by
  have hnS : nS N R ≤ (inst N R a b).1 := nS_le_n
  have hN := H.hN
  have hcl := cl_pos H
  have hn3 : 3 ≤ (inst N R a b).1 := by
    have := Nat.mul_le_mul hN hcl
    unfold nS at hnS
    omega
  obtain ⟨hR0, hR⟩ := right_side H pos hrange hinj hcut
  have hrev : ∀ J, J + 1 < (inst N R a b).1 →
      spiderCross N R a b (fun v => (inst N R a b).1 - 1 - pos v) J ≤ b 0 := fun J hJ => by
    rw [spiderCross_rev pos hrange J hJ]
    exact hcut _ (by omega)
  obtain ⟨hL0, hL⟩ := right_side H (fun v => (inst N R a b).1 - 1 - pos v)
    (fun v hv => by have := hrange v hv; omega)
    (fun v hv w hw h => by
      have h1 := hrange v hv
      have h2 := hrange w hw
      exact hinj v hv w hw (by omega)) hrev
  have hV : (range N).filter (fun j => (inst N R a b).1 - 1 - pos 0 <
      (inst N R a b).1 - 1 - pos (dv R j 0)) =
      (range N).filter fun j => ¬ pos 0 < pos (dv R j 0) := by
    refine Finset.filter_congr fun j hj => ?_
    have hj' := lt_of_lt_of_le (dv_lt (R := R) (mem_range.mp hj) hcl) hnS
    have h1 := hrange 0 (by omega)
    have h2 := hrange _ hj'
    have hne : pos (dv R j 0) ≠ pos 0 := fun h =>
      dv_ne_zero j 0 (hinj _ hj' 0 (by omega) h)
    omega
  rw [hV] at hL
  refine ⟨(range N).filter fun j => pos 0 < pos (dv R j 0), Finset.filter_subset _ _,
    fun i hi => ?_⟩
  have hsum := Finset.sum_filter_add_sum_filter_not (range N)
    (fun j => pos 0 < pos (dv R j 0)) (a i)
  rw [H.sum i hi] at hsum
  rcases Nat.eq_zero_or_pos i with rfl | hi0
  · exact hR0
  · have := hR i hi0 hi
    have := hL i hi0 hi
    omega

-- A layout of the graph of the 2-subdivision module with cuts at most `b 0` gives one of the
-- spider.
private theorem wlayout_of_feasible {N R : ℕ} {a : ℕ → ℕ → ℕ} {b : ℕ → ℕ}
    (h : MinimumCutLinearArrangement.MinimumCutLinearArrangementFeasible (inst N R a b)) :
    WLayout (nS N R) (spiderE N R a b) (b 0) := by
  obtain ⟨perm, hperm, hcut⟩ := h
  have hmem : ∀ v < nS N R, v ∈ perm := fun v hv =>
    hperm.symm.subset (List.mem_range.mpr (lt_of_lt_of_le hv nS_le_n))
  refine ⟨fun v => perm.idxOf v, fun u hu v _ h => (List.idxOf_inj (hmem u hu)).mp h, fun J => ?_⟩
  rw [wcut_spiderE]
  by_cases hJ : J + 1 < (inst N R a b).1
  · refine le_trans (spiderCross_le N R a b _ J) (le_trans (le_of_eq ?_) (hcut J hJ))
    unfold MinimumCutLinearArrangementTwoSubdivisionPlanar.cross
    congr 1
  · -- every vertex is placed, so nothing is separated
    rw [spiderCross_congr (pos := fun _ => 0) (J' := 0) fun u hu => ?_]
    · simp [spiderCross, MinimumCutLinearArrangementTwoSubdivisionPlanar.Sep]
    · have h1 : perm.idxOf u < perm.length := List.idxOf_lt_length_iff.mpr (hmem u hu)
      rw [hperm.length_eq, List.length_range] at h1
      omega

-- A graph is 3-colorable exactly when its weighted spider has a layout with cuts at most
-- `bc n es 0`.
theorem spider_iff (n : ℕ) (es : List (ℕ × ℕ)) (hn : 1 ≤ n)
    (hes : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) :
    (Cslib.Complexity.Karp.edgeGraph n es).Colorable 3 ↔
      WLayout (graphThick n es).m (graphThick n es).E (graphK n es) := by
  have H := src_hyp hn fun e he => ⟨(hes e he).1, (hes e he).2.1⟩
  change _ ↔ WLayout (nS (Nc n es) (Rc n es))
    (spiderE (Nc n es) (Rc n es) (ac n es) (bc n es)) (bc n es 0)
  constructor
  · intro hcol
    obtain ⟨U, hU, h0, h1, hbal⟩ := col_to_U hes hcol
    exact wlayout_of_feasible (backward H h0 h1 hU hbal)
  · rintro ⟨pos, hinj, hcut⟩
    obtain ⟨pos', hr, hi, hJ⟩ := normalize (nS_le_n (a := ac n es) (b := bc n es)) pos hinj
    obtain ⟨U, hU, hbal⟩ := balanced H pos' hr hi fun J _ => by
      obtain ⟨J', hJ'⟩ := hJ J
      rw [spiderCross_congr hJ', ← wcut_spiderE]
      exact hcut J'
    exact U_to_col hn hes U hU hbal

end Internal
end MetaMathlibExt.Complexity.NPComplete.MinimumCutLinearArrangementPlanarMaxDegreeThree
