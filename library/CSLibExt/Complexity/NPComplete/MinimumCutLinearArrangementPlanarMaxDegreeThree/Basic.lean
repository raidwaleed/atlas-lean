/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.MinimumCutLinearArrangementPlanarMaxDegreeThree.Wall
public import CSLibExt.Computability.Complexity.Karp.Color
public import Mathlib.Combinatorics.SimpleGraph.Finite

/-!
# Chapter 2. The thickening is simple and of maximum degree 3

Under the hypotheses `Thick.Good`, the edge list of a thickening (`Thick.edges`) has no repeated
edge in either orientation and no loop, its endpoints are vertices (`wellFormed`), and every
vertex has at most three neighbours (`degree_le`): two on its ring and one along a radial edge or
a lane, since different lane ends sit at different ports.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.MinimumCutLinearArrangementPlanarMaxDegreeThree
namespace Internal

namespace Thick

variable (T : Thick)

/-! ### Edges, decoded -/

private theorem nodup_flatMap_of_det {α β : Type*} {l : List α} {f : α → List β} (hl : l.Nodup)
    (hf : ∀ a ∈ l, (f a).Nodup) (h : ∀ a ∈ l, ∀ a' ∈ l, ∀ b, b ∈ f a → b ∈ f a' → a = a') :
    (l.flatMap f).Nodup :=
  List.nodup_flatMap.mpr ⟨hf, hl.pairwise_of_forall_ne fun a ha a' ha' hne =>
    List.disjoint_left.mpr fun b hb hb' => hne (h a ha a' ha' b hb hb')⟩

-- The half of a vertex is its parity.
private theorem vx_mod_two (u c r : ℕ) {b : ℕ} (hb : b < 2) : T.vx u c r b % 2 = b := by
  have : T.off u % 2 = 0 := by unfold off; rw [Nat.mul_assoc]; exact Nat.mul_mod_right 2 _
  unfold vx; omega

private theorem mem_ringEdges {e : ℕ × ℕ} (he : e ∈ T.ringEdges) :
    ∃ u < T.m, ∃ c < T.L u, ∃ r < T.W, e = (T.vx u c r 0, T.vx u c r 1) ∨
      e = (T.vx u c r 1, T.vx u ((c + 1) % T.L u) r 0) := by
  unfold ringEdges at he
  simp only [List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil, or_false] at he
  exact he

private theorem mem_radialEdges {e : ℕ × ℕ} (he : e ∈ T.radialEdges) :
    ∃ u < T.m, ∃ c < T.L u, ∃ r, r + 1 < T.W ∧ e = (T.vx u c r 1, T.vx u c (r + 1) 0) := by
  unfold radialEdges at he
  simp only [List.mem_flatMap, List.mem_range, List.mem_map] at he
  obtain ⟨u, hu, c, hc, r, hr, rfl⟩ := he
  exact ⟨u, hu, c, hc, r, by omega, rfl⟩

private theorem mem_laneEdges {e : ℕ × ℕ} (he : e ∈ T.laneEdges) :
    ∃ i k, T.IsEnd i k 0 ∧ T.IsEnd i k 1 ∧ e = T.lane i k := by
  unfold laneEdges at he
  simp only [List.mem_flatMap, List.mem_range, List.mem_map] at he
  obtain ⟨⟨p, i⟩, hp, k, hk, rfl⟩ := he
  obtain ⟨hi, hpi⟩ := List.mem_zipIdx' hp
  have hg : T.E.getD i (0, 0, 0) = p := by rw [List.getD_eq_getElem _ _ hi, hpi]
  refine ⟨i, k, ⟨hi, by rw [hg]; exact hk, by omega⟩, ⟨hi, by rw [hg]; exact hk, by omega⟩, ?_⟩
  unfold lane endWall endCol
  rw [hg]
  simp

section

variable {T} {K : ℕ}

private theorem one_le_W (hG : T.Good K) : 1 ≤ T.W := by have := hG.rings; omega

private theorem three_le_L (hG : T.Good K) {u : ℕ} (hu : u < T.m) : 3 ≤ T.L u := by
  have := hG.wall_large u hu; omega

private theorem succ_mod_ne {L c : ℕ} (hL : 3 ≤ L) (hc : c < L) : (c + 1) % L ≠ c := by
  rcases Nat.lt_or_ge (c + 1) L with h | h
  · rw [Nat.mod_eq_of_lt h]; omega
  · rw [show c + 1 = L by omega, Nat.mod_self]; omega

-- Distinct lane ends sit at distinct ports.
private theorem end_inj (hG : T.Good K) {i k s i' k' s' : ℕ} (h : T.IsEnd i k s)
    (h' : T.IsEnd i' k' s') (he : T.vx (T.endWall i s) (T.endCol i k s) (T.W - 1) 1 =
      T.vx (T.endWall i' s') (T.endCol i' k' s') (T.W - 1) 1) : i = i' ∧ k = k' ∧ s = s' := by
  have hW := one_le_W hG
  obtain ⟨hw, hc, -, -⟩ := T.vx_inj (hG.col_lt _ _ _ h) (by omega) (by omega)
    (hG.col_lt _ _ _ h') (by omega) (by omega) he
  by_contra hne
  have := hG.sep i k s i' k' s' h h' (fun heq => hne (by simpa using heq)) hw
  rw [hw, hc, cdist_self] at this
  omega

/-! ### The edge list is simple -/

-- No edge is a loop.
private theorem edges_ne (hG : T.Good K) {e : ℕ × ℕ} (he : e ∈ T.edges) : e.1 ≠ e.2 := by
  have hW := one_le_W hG
  unfold edges at he
  rcases List.mem_append.mp he with he | he
  · rcases List.mem_append.mp he with he | he
    · obtain ⟨u, hu, c, hc, r, hr, rfl | rfl⟩ := T.mem_ringEdges he
      · have := T.vx_mod_two u c r (b := 0) (by omega)
        have := T.vx_mod_two u c r (b := 1) (by omega)
        dsimp only; omega
      · have := T.vx_mod_two u c r (b := 1) (by omega)
        have := T.vx_mod_two u ((c + 1) % T.L u) r (b := 0) (by omega)
        dsimp only; omega
    · obtain ⟨u, hu, c, hc, r, hr, rfl⟩ := T.mem_radialEdges he
      have := T.vx_mod_two u c r (b := 1) (by omega)
      have := T.vx_mod_two u c (r + 1) (b := 0) (by omega)
      dsimp only; omega
  · obtain ⟨i, k, h0, h1, rfl⟩ := T.mem_laneEdges he
    intro h
    have := (end_inj hG h0 h1 h).2.2
    omega

-- No edge is listed in both orientations.
private theorem no_reverse (hG : T.Good K) {x y : ℕ} (h : (x, y) ∈ T.edges)
    (h' : (y, x) ∈ T.edges) : False := by
  have hW := one_le_W hG
  unfold edges at h h'
  simp only [List.mem_append] at h h'
  have half : ∀ {z u c r b : ℕ}, z = T.vx u c r b → b < 2 → z % 2 = b := fun hz hb => by
    rw [hz]; exact T.vx_mod_two _ _ _ hb
  rcases h with (h | h) | h <;> rcases h' with (h' | h') | h'
  · obtain ⟨u, hu, c, hc, r, hr, e | e⟩ := T.mem_ringEdges h <;>
      obtain ⟨u', hu', c', hc', r', hr', e' | e'⟩ := T.mem_ringEdges h' <;>
      rw [Prod.mk.injEq] at e e'
    · have := half e.1 (by omega); have := half e'.2 (by omega); omega
    · obtain ⟨rfl, rfl, rfl, -⟩ :=
        T.vx_inj hc hr (by omega) hc' hr' (by omega) (e.2.symm.trans e'.1)
      have := (T.vx_inj hc hr (by omega) (Nat.mod_lt _ (by omega)) hr (by omega)
        (e.1.symm.trans e'.2)).2.1
      exact succ_mod_ne (three_le_L hG hu) hc this.symm
    · obtain ⟨rfl, rfl, rfl, -⟩ :=
        T.vx_inj hc hr (by omega) hc' hr' (by omega) (e.1.symm.trans e'.2)
      have := (T.vx_inj (Nat.mod_lt _ (by omega)) hr (by omega) hc hr (by omega)
        (e.2.symm.trans e'.1)).2.1
      exact succ_mod_ne (three_le_L hG hu) hc this
    · have := half e.1 (by omega); have := half e'.2 (by omega); omega
  · obtain ⟨u, hu, c, hc, r, hr, e | e⟩ := T.mem_ringEdges h <;>
      obtain ⟨u', hu', c', hc', r', hr', e'⟩ := T.mem_radialEdges h' <;>
      rw [Prod.mk.injEq] at e e'
    · have h1 := T.vx_inj hc hr (by omega) hc' (by omega) (by omega) (e.2.symm.trans e'.1)
      have h2 := T.vx_inj hc hr (by omega) hc' hr' (by omega) (e.1.symm.trans e'.2)
      omega
    · have := half e.1 (by omega); have := half e'.2 (by omega); omega
  · obtain ⟨u, hu, c, hc, r, hr, e | e⟩ := T.mem_ringEdges h <;>
      obtain ⟨i, k, h0, h1, e'⟩ := T.mem_laneEdges h' <;>
      unfold lane at e' <;> rw [Prod.mk.injEq] at e e'
    · have := half e.1 (by omega); have := half e'.2 (by omega); omega
    · have := half e.2 (by omega); have := half e'.1 (by omega); omega
  · obtain ⟨u, hu, c, hc, r, hr, e⟩ := T.mem_radialEdges h
    obtain ⟨u', hu', c', hc', r', hr', e' | e'⟩ := T.mem_ringEdges h' <;>
      rw [Prod.mk.injEq] at e e'
    · have h1 := T.vx_inj hc (by omega) (by omega) hc' hr' (by omega) (e.1.symm.trans e'.2)
      have h2 := T.vx_inj hc hr (by omega) hc' hr' (by omega) (e.2.symm.trans e'.1)
      omega
    · have := half e.1 (by omega); have := half e'.2 (by omega); omega
  · obtain ⟨u, hu, c, hc, r, hr, e⟩ := T.mem_radialEdges h
    obtain ⟨u', hu', c', hc', r', hr', e'⟩ := T.mem_radialEdges h'
    rw [Prod.mk.injEq] at e e'
    have := half e.1 (by omega); have := half e'.2 (by omega); omega
  · obtain ⟨u, hu, c, hc, r, hr, e⟩ := T.mem_radialEdges h
    obtain ⟨i, k, h0, h1, e'⟩ := T.mem_laneEdges h'
    unfold lane at e'
    rw [Prod.mk.injEq] at e e'
    have := half e.2 (by omega); have := half e'.1 (by omega); omega
  · obtain ⟨i, k, h0, h1, e⟩ := T.mem_laneEdges h
    unfold lane at e
    obtain ⟨u', hu', c', hc', r', hr', e' | e'⟩ := T.mem_ringEdges h' <;>
      rw [Prod.mk.injEq] at e e'
    · have := half e.2 (by omega); have := half e'.1 (by omega); omega
    · have := half e.1 (by omega); have := half e'.2 (by omega); omega
  · obtain ⟨i, k, h0, h1, e⟩ := T.mem_laneEdges h
    obtain ⟨u', hu', c', hc', r', hr', e'⟩ := T.mem_radialEdges h'
    unfold lane at e
    rw [Prod.mk.injEq] at e e'
    have := half e.1 (by omega); have := half e'.2 (by omega); omega
  · obtain ⟨i, k, h0, h1, e⟩ := T.mem_laneEdges h
    obtain ⟨i', k', h0', h1', e'⟩ := T.mem_laneEdges h'
    unfold lane at e e'
    rw [Prod.mk.injEq] at e e'
    have := (end_inj hG h0 h1' (e.1.symm.trans e'.2)).2.2
    omega

private theorem ringEdges_nodup : T.ringEdges.Nodup := by
  unfold ringEdges
  have dec : ∀ {u c r u' c' r' : ℕ} {e : ℕ × ℕ}, c < T.L u → r < T.W → c' < T.L u' → r' < T.W →
      e ∈ [(T.vx u c r 0, T.vx u c r 1), (T.vx u c r 1, T.vx u ((c + 1) % T.L u) r 0)] →
      e ∈ [(T.vx u' c' r' 0, T.vx u' c' r' 1),
        (T.vx u' c' r' 1, T.vx u' ((c' + 1) % T.L u') r' 0)] →
        u = u' ∧ c = c' ∧ r = r' := by
    intro u c r u' c' r' e hc hr hc' hr' h h'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h h'
    obtain ⟨b, hb, h1⟩ : ∃ b < 2, e.1 = T.vx u c r b := by
      rcases h with rfl | rfl
      exacts [⟨0, by omega, rfl⟩, ⟨1, by omega, rfl⟩]
    obtain ⟨b', hb', h1'⟩ : ∃ b < 2, e.1 = T.vx u' c' r' b := by
      rcases h' with rfl | rfl
      exacts [⟨0, by omega, rfl⟩, ⟨1, by omega, rfl⟩]
    have := T.vx_inj hc hr hb hc' hr' hb' (h1.symm.trans h1')
    exact ⟨this.1, this.2.1, this.2.2.1⟩
  refine nodup_flatMap_of_det List.nodup_range (fun u hu => ?_) fun u hu u' hu' e h h' => ?_
  · refine nodup_flatMap_of_det List.nodup_range (fun c hc => ?_) fun c hc c' hc' e h h' => ?_
    · refine nodup_flatMap_of_det List.nodup_range (fun r hr => ?_) fun r hr r' hr' e h h' => ?_
      · rw [List.nodup_cons]
        refine ⟨fun h => ?_, List.nodup_singleton _⟩
        rw [List.mem_singleton, Prod.mk.injEq] at h
        have := T.vx_mod_two u c r (b := 0) (by omega)
        have := T.vx_mod_two u c r (b := 1) (by omega)
        omega
      · rw [List.mem_range] at hc hr hr'
        exact (dec hc hr hc hr' h h').2.2
    · simp only [List.mem_flatMap, List.mem_range] at h h' hc hc'
      obtain ⟨r, hr, h⟩ := h
      obtain ⟨r', hr', h'⟩ := h'
      exact (dec hc hr hc' hr' h h').2.1
  · simp only [List.mem_flatMap, List.mem_range] at h h'
    obtain ⟨c, hc, r, hr, h⟩ := h
    obtain ⟨c', hc', r', hr', h'⟩ := h'
    exact (dec hc hr hc' hr' h h').1

private theorem radialEdges_nodup : T.radialEdges.Nodup := by
  unfold radialEdges
  have dec : ∀ {u c r u' c' r' : ℕ}, c < T.L u → r < T.W - 1 → c' < T.L u' → r' < T.W - 1 →
      (T.vx u c r 1, T.vx u c (r + 1) 0) = (T.vx u' c' r' 1, T.vx u' c' (r' + 1) 0) →
        u = u' ∧ c = c' ∧ r = r' := by
    intro u c r u' c' r' hc hr hc' hr' h
    rw [Prod.mk.injEq] at h
    have := T.vx_inj hc (by omega) (by omega) hc' (by omega) (by omega) h.1
    exact ⟨this.1, this.2.1, this.2.2.1⟩
  refine nodup_flatMap_of_det List.nodup_range (fun u hu => ?_) fun u hu u' hu' e h h' => ?_
  · refine nodup_flatMap_of_det List.nodup_range (fun c hc => ?_) fun c hc c' hc' e h h' => ?_
    · refine List.Nodup.map_on (fun r hr r' hr' h => ?_) List.nodup_range
      rw [List.mem_range] at hc hr hr'
      exact (dec hc hr hc hr' h).2.2
    · simp only [List.mem_map, List.mem_range] at h h' hc hc'
      obtain ⟨r, hr, rfl⟩ := h
      obtain ⟨r', hr', h'⟩ := h'
      exact (dec hc hr hc' hr' h'.symm).2.1
  · simp only [List.mem_flatMap, List.mem_map, List.mem_range] at h h'
    obtain ⟨c, hc, r, hr, rfl⟩ := h
    obtain ⟨c', hc', r', hr', h'⟩ := h'
    exact (dec hc hr hc' hr' h'.symm).1

private theorem laneEdges_nodup (hG : T.Good K) : T.laneEdges.Nodup := by
  unfold laneEdges
  have dec : ∀ {p p' : WEdge × ℕ} {k k' : ℕ}, p ∈ T.E.zipIdx → p' ∈ T.E.zipIdx →
      k < T.lam * p.1.2.2 → k' < T.lam * p'.1.2.2 →
      (T.vx p.1.1 (T.port p.2 k).1 (T.W - 1) 1, T.vx p.1.2.1 (T.port p.2 k).2 (T.W - 1) 1) =
        (T.vx p'.1.1 (T.port p'.2 k').1 (T.W - 1) 1,
          T.vx p'.1.2.1 (T.port p'.2 k').2 (T.W - 1) 1) → p = p' ∧ k = k' := by
    rintro ⟨q, i⟩ ⟨q', i'⟩ k k' hp hp' hk hk' h
    obtain ⟨hi, hqi⟩ := List.mem_zipIdx' hp
    obtain ⟨hi', hqi'⟩ := List.mem_zipIdx' hp'
    have hg : T.E.getD i (0, 0, 0) = q := by rw [List.getD_eq_getElem _ _ hi, hqi]
    have hg' : T.E.getD i' (0, 0, 0) = q' := by rw [List.getD_eq_getElem _ _ hi', hqi']
    rw [Prod.mk.injEq] at h
    have h0 : T.IsEnd i k 0 := ⟨hi, by rw [hg]; exact hk, by omega⟩
    have h0' : T.IsEnd i' k' 0 := ⟨hi', by rw [hg']; exact hk', by omega⟩
    obtain ⟨rfl, rfl, -⟩ := end_inj hG h0 h0' (by
      unfold endWall endCol
      rw [hg, hg']
      simpa using h.1)
    exact ⟨by rw [← hg, ← hg'], rfl⟩
  have hz : T.E.zipIdx.Nodup :=
    .of_map Prod.snd (by rw [List.zipIdx_map_snd]; exact List.nodup_range')
  refine nodup_flatMap_of_det hz (fun p hp => ?_)
    fun p hp p' hp' e h h' => ?_
  · refine List.Nodup.map_on (fun k hk k' hk' h => ?_) List.nodup_range
    rw [List.mem_range] at hk hk'
    exact (dec hp hp hk hk' h).2
  · simp only [List.mem_map, List.mem_range] at h h'
    obtain ⟨k, hk, rfl⟩ := h
    obtain ⟨k', hk', h'⟩ := h'
    exact (dec hp hp' hk hk' h'.symm).1

private theorem edges_nodup (hG : T.Good K) : T.edges.Nodup := by
  have hW := one_le_W hG
  have half : ∀ {z u c r b : ℕ}, z = T.vx u c r b → b < 2 → z % 2 = b := fun hz hb => by
    rw [hz]; exact T.vx_mod_two _ _ _ hb
  unfold edges
  refine List.Nodup.append (ringEdges_nodup.append radialEdges_nodup ?_)
    (laneEdges_nodup hG) ?_
  · refine List.disjoint_left.mpr fun e h h' => ?_
    obtain ⟨u, hu, c, hc, r, hr, e1 | e1⟩ := T.mem_ringEdges h <;>
      obtain ⟨u', hu', c', hc', r', hr', e2⟩ := T.mem_radialEdges h' <;>
      rw [e1, Prod.mk.injEq] at e2
    · have := half e2.1 (by omega); have := T.vx_mod_two u c r (b := 0) (by omega); omega
    · have h1 := T.vx_inj hc hr (by omega) hc' (by omega) (by omega) e2.1
      have h2 := T.vx_inj (Nat.mod_lt _ (by omega)) hr (by omega) hc' hr' (by omega) e2.2
      omega
  · refine List.disjoint_left.mpr fun e h h' => ?_
    obtain ⟨i, k, h0, h1, e2⟩ := T.mem_laneEdges h'
    unfold lane at e2
    rcases List.mem_append.mp h with h | h
    · obtain ⟨u, hu, c, hc, r, hr, e1 | e1⟩ := T.mem_ringEdges h <;>
        rw [e1, Prod.mk.injEq] at e2
      · have := half e2.1 (by omega); have := T.vx_mod_two u c r (b := 0) (by omega); omega
      · have := half e2.2 (by omega)
        have := T.vx_mod_two u ((c + 1) % T.L u) r (b := 0) (by omega); omega
    · obtain ⟨u, hu, c, hc, r, hr, e1⟩ := T.mem_radialEdges h
      rw [e1, Prod.mk.injEq] at e2
      have := half e2.2 (by omega); have := T.vx_mod_two u c (r + 1) (b := 0) (by omega); omega

end

-- The thickened instance is a simple edge list with a positive bound.
theorem wellFormed {K : ℕ} (hG : T.Good K) :
    MinimumCutLinearArrangement.WellFormed (T.inst K) := by
  refine ⟨⟨edges_nodup hG, fun e he => ?_⟩, ?_⟩
  · obtain ⟨h1, h2⟩ := T.edges_lt hG e he
    exact ⟨h1, h2, edges_ne hG he, fun h => no_reverse hG he h⟩
  · change 0 < T.bound K
    unfold bound; omega

/-! ### Three neighbours -/

section

variable {T} {K : ℕ}

-- The neighbours of the first half of a column cell.
private theorem nbr_zero (hG : T.Good K) {u c r w : ℕ} (hc : c < T.L u) (hr : r < T.W)
    (h : (T.vx u c r 0, w) ∈ T.edges ∨ (w, T.vx u c r 0) ∈ T.edges) :
    w = T.vx u c r 1 ∨ w = T.vx u ((c + T.L u - 1) % T.L u) r 1 ∨ w = T.vx u c (r - 1) 1 := by
  have hW := one_le_W hG
  have half : ∀ {z u c r b : ℕ}, z = T.vx u c r b → b < 2 → z % 2 = b := fun hz hb => by
    rw [hz]; exact T.vx_mod_two _ _ _ hb
  have h00 := T.vx_mod_two u c r (b := 0) (by omega)
  unfold edges at h
  simp only [List.mem_append] at h
  rcases h with ((h | h) | h) | ((h | h) | h)
  · obtain ⟨u', hu', c', hc', r', hr', e | e⟩ := T.mem_ringEdges h <;> rw [Prod.mk.injEq] at e
    · obtain ⟨rfl, rfl, rfl, -⟩ := T.vx_inj hc hr (by omega) hc' hr' (by omega) e.1
      exact Or.inl e.2
    · have := half e.1 (by omega); omega
  · obtain ⟨u', hu', c', hc', r', hr', e⟩ := T.mem_radialEdges h
    rw [Prod.mk.injEq] at e
    have := half e.1 (by omega); omega
  · obtain ⟨i, k, h0, h1, e⟩ := T.mem_laneEdges h
    unfold lane at e
    rw [Prod.mk.injEq] at e
    have := half e.1 (by omega); omega
  · obtain ⟨u', hu', c', hc', r', hr', e | e⟩ := T.mem_ringEdges h <;> rw [Prod.mk.injEq] at e
    · have := half e.2 (by omega); omega
    · have hm : (c' + 1) % T.L u' < T.L u' := Nat.mod_lt _ (by omega)
      obtain ⟨rfl, h2, rfl, -⟩ := T.vx_inj hc hr (by omega) hm hr' (by omega) e.2
      refine Or.inr (Or.inl ?_)
      rw [e.1]
      congr 1
      rcases Nat.lt_or_ge (c' + 1) (T.L u) with h3 | h3
      · rw [Nat.mod_eq_of_lt h3] at h2
        rw [h2, show c' + 1 + T.L u - 1 = c' + T.L u by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt hc']
      · rw [show c' + 1 = T.L u by omega, Nat.mod_self] at h2
        rw [h2, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
        omega
  · obtain ⟨u', hu', c', hc', r', hr', e⟩ := T.mem_radialEdges h
    rw [Prod.mk.injEq] at e
    obtain ⟨rfl, rfl, rfl, -⟩ := T.vx_inj hc hr (by omega) hc' hr' (by omega) e.2
    exact Or.inr (Or.inr (by rw [e.1]; simp))
  · obtain ⟨i, k, h0, h1, e⟩ := T.mem_laneEdges h
    unfold lane at e
    rw [Prod.mk.injEq] at e
    have := half e.2 (by omega); omega

-- The neighbours of the second half of a column cell.
private theorem nbr_one (hG : T.Good K) {u c r : ℕ} (hc : c < T.L u) (hr : r < T.W) :
    ∃ t, ∀ w, ((T.vx u c r 1, w) ∈ T.edges ∨ (w, T.vx u c r 1) ∈ T.edges) →
      w = T.vx u c r 0 ∨ w = T.vx u ((c + 1) % T.L u) r 0 ∨ w = t := by
  have hW := one_le_W hG
  have half : ∀ {z u c r b : ℕ}, z = T.vx u c r b → b < 2 → z % 2 = b := fun hz hb => by
    rw [hz]; exact T.vx_mod_two _ _ _ hb
  have h11 := T.vx_mod_two u c r (b := 1) (by omega)
  -- the lane at this port, if there is one
  obtain ⟨t, ht⟩ : ∃ t, ∀ w, ((T.vx u c r 1, w) ∈ T.laneEdges ∨ (w, T.vx u c r 1) ∈ T.laneEdges) →
      w = t := by
    by_cases hex : ∃ i k s, T.IsEnd i k s ∧
        T.vx u c r 1 = T.vx (T.endWall i s) (T.endCol i k s) (T.W - 1) 1
    · obtain ⟨i, k, s, hs, hv⟩ := hex
      refine ⟨T.vx (T.endWall i (1 - s)) (T.endCol i k (1 - s)) (T.W - 1) 1, fun w hw => ?_⟩
      rcases hw with hw | hw <;> obtain ⟨i', k', h0, h1, e⟩ := T.mem_laneEdges hw <;>
        unfold lane at e <;> rw [Prod.mk.injEq] at e
      · obtain ⟨rfl, rfl, rfl⟩ := end_inj hG hs h0 (hv.symm.trans e.1)
        exact e.2
      · obtain ⟨rfl, rfl, rfl⟩ := end_inj hG hs h1 (hv.symm.trans e.2)
        exact e.1
    · refine ⟨0, fun w hw => absurd ?_ hex⟩
      rcases hw with hw | hw <;> obtain ⟨i', k', h0, h1, e⟩ := T.mem_laneEdges hw <;>
        unfold lane at e <;> rw [Prod.mk.injEq] at e
      · exact ⟨i', k', 0, h0, e.1⟩
      · exact ⟨i', k', 1, h1, e.2⟩
  -- lanes start at the last ring only, radial edges below it
  refine ⟨if r + 1 < T.W then T.vx u c (r + 1) 0 else t, fun w h => ?_⟩
  unfold edges at h
  simp only [List.mem_append] at h
  have lanes : ((T.vx u c r 1, w) ∈ T.laneEdges ∨ (w, T.vx u c r 1) ∈ T.laneEdges) →
      ¬ r + 1 < T.W := by
    rintro (h | h) <;> obtain ⟨i, k, h0, h1, e⟩ := T.mem_laneEdges h <;>
      unfold lane at e <;> rw [Prod.mk.injEq] at e
    · have := (T.vx_inj hc hr (by omega) (hG.col_lt _ _ _ h0) (by omega) (by omega) e.1).2.2.1
      omega
    · have := (T.vx_inj hc hr (by omega) (hG.col_lt _ _ _ h1) (by omega) (by omega) e.2).2.2.1
      omega
  rcases h with ((h | h) | h) | ((h | h) | h)
  · obtain ⟨u', hu', c', hc', r', hr', e | e⟩ := T.mem_ringEdges h <;> rw [Prod.mk.injEq] at e
    · have := half e.1 (by omega); omega
    · obtain ⟨rfl, rfl, rfl, -⟩ := T.vx_inj hc hr (by omega) hc' hr' (by omega) e.1
      exact Or.inr (Or.inl e.2)
  · obtain ⟨u', hu', c', hc', r', hr', e⟩ := T.mem_radialEdges h
    rw [Prod.mk.injEq] at e
    obtain ⟨rfl, rfl, rfl, -⟩ := T.vx_inj hc hr (by omega) hc' (by omega) (by omega) e.1
    rw [ite_eq_left hr']
    exact Or.inr (Or.inr e.2)
  · rw [ite_eq_right (lanes (Or.inl h))]
    exact Or.inr (Or.inr (ht w (Or.inl h)))
  · obtain ⟨u', hu', c', hc', r', hr', e | e⟩ := T.mem_ringEdges h <;> rw [Prod.mk.injEq] at e
    · obtain ⟨rfl, rfl, rfl, -⟩ := T.vx_inj hc hr (by omega) hc' hr' (by omega) e.2
      exact Or.inl e.1
    · have := half e.2 (by omega); omega
  · obtain ⟨u', hu', c', hc', r', hr', e⟩ := T.mem_radialEdges h
    rw [Prod.mk.injEq] at e
    have := half e.2 (by omega); omega
  · rw [ite_eq_right (lanes (Or.inr h))]
    exact Or.inr (Or.inr (ht w (Or.inr h)))

-- Every endpoint of an edge is a vertex of a wall.
private theorem edge_vx (hG : T.Good K) {x y : ℕ} (h : (x, y) ∈ T.edges ∨ (y, x) ∈ T.edges) :
    ∃ u c r b, c < T.L u ∧ r < T.W ∧ b < 2 ∧ x = T.vx u c r b := by
  have hW := one_le_W hG
  unfold edges at h
  simp only [List.mem_append] at h
  rcases h with ((h | h) | h) | ((h | h) | h)
  · obtain ⟨u, hu, c, hc, r, hr, e | e⟩ := T.mem_ringEdges h <;> rw [Prod.mk.injEq] at e
    exacts [⟨u, c, r, 0, hc, hr, by omega, e.1⟩, ⟨u, c, r, 1, hc, hr, by omega, e.1⟩]
  · obtain ⟨u, hu, c, hc, r, hr, e⟩ := T.mem_radialEdges h
    rw [Prod.mk.injEq] at e
    exact ⟨u, c, r, 1, hc, by omega, by omega, e.1⟩
  · obtain ⟨i, k, h0, h1, e⟩ := T.mem_laneEdges h
    unfold lane at e
    rw [Prod.mk.injEq] at e
    exact ⟨_, _, _, 1, hG.col_lt _ _ _ h0, by omega, by omega, e.1⟩
  · obtain ⟨u, hu, c, hc, r, hr, e | e⟩ := T.mem_ringEdges h <;> rw [Prod.mk.injEq] at e
    exacts [⟨u, c, r, 1, hc, hr, by omega, e.2⟩,
      ⟨u, (c + 1) % T.L u, r, 0, Nat.mod_lt _ (by omega), hr, by omega, e.2⟩]
  · obtain ⟨u, hu, c, hc, r, hr, e⟩ := T.mem_radialEdges h
    rw [Prod.mk.injEq] at e
    exact ⟨u, c, r + 1, 0, hc, hr, by omega, e.2⟩
  · obtain ⟨i, k, h0, h1, e⟩ := T.mem_laneEdges h
    unfold lane at e
    rw [Prod.mk.injEq] at e
    exact ⟨_, _, _, 1, hG.col_lt _ _ _ h1, by omega, by omega, e.2⟩

-- At most three numbers are joined to a given one.
private theorem nbr_three (hG : T.Good K) (x : ℕ) :
    ∃ p q t, ∀ w, ((x, w) ∈ T.edges ∨ (w, x) ∈ T.edges) → w = p ∨ w = q ∨ w = t := by
  by_cases hex : ∃ u c r b, c < T.L u ∧ r < T.W ∧ b < 2 ∧ x = T.vx u c r b
  · obtain ⟨u, c, r, b, hc, hr, hb, rfl⟩ := hex
    obtain rfl | rfl : b = 0 ∨ b = 1 := by omega
    · exact ⟨_, _, _, fun w h => nbr_zero hG hc hr h⟩
    · obtain ⟨t, ht⟩ := nbr_one hG hc hr
      exact ⟨_, _, t, ht⟩
  · exact ⟨0, 0, 0, fun w h => absurd (edge_vx hG h) hex⟩

end

open Classical in
-- Every vertex of the thickening has degree at most three.
theorem degree_le {K : ℕ} (hG : T.Good K) (v : Fin T.size) :
    (Cslib.Complexity.Karp.edgeGraph T.size T.edges).degree v ≤ 3 := by
  obtain ⟨p, q, t, h⟩ := nbr_three hG (v : ℕ)
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  refine le_trans ?_ (Finset.card_le_three (a := p) (b := q) (c := t))
  refine Finset.card_le_card_of_injOn (fun w : Fin T.size => (w : ℕ)) (fun w hw => ?_)
    fun a _ b _ hab => Fin.ext hab
  rw [Finset.mem_coe, SimpleGraph.mem_neighborFinset] at hw
  unfold Cslib.Complexity.Karp.edgeGraph at hw
  rw [SimpleGraph.fromRel_adj] at hw
  simpa using h w hw.2

end Thick

end Internal
end MetaMathlibExt.Complexity.NPComplete.MinimumCutLinearArrangementPlanarMaxDegreeThree
