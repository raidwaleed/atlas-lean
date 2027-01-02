/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.HamiltonianPathFourRegularPlanar.Internal.Root
public import CSLibExt.Complexity.NPComplete.LineGraphHamiltonianPathDefs
public import Mathlib.Combinatorics.SimpleGraph.Hamiltonian
import CSLibExt.Complexity.NPComplete.HamiltonianCircuitThreeConnectedCubicBipartiteHardness.Ports

/-!
# From a Hamiltonian circuit to a Hamiltonian path

If the cubic graph is Hamiltonian, then the edges of the expanded graph have an order in which
consecutive edges share an end (`IsRoot.path_of_hamiltonian`).

The order starts in one block of the gadget and ends in the other one. In between it follows a
Hamiltonian circuit, given as a `Route`. It visits every edge outside the gadget at one vertex of
the circuit (`visit`): the edges of a triangle there, the edges of the circuit at the vertex that
the circuit leaves by them, and every other edge at one of its ends.
-/

namespace MetaMathlibExt.Complexity.NPComplete.HamiltonianPathFourRegularPlanar.Internal

open Cslib.Complexity.Karp (edgeGraph)
open HamiltonianCircuitThreeConnectedCubicBipartite (Lists Route)
open LineGraphHamiltonianPath (ShareEndpoint)

/-! ### The edges of the expanded graph -/

variable {n : ℕ} {es : List (ℕ × ℕ)} {a b : ℕ} {r : List (ℕ × ℕ)}

private theorem pair_left (d d' : ℕ) : (pair d d').1 = d ∨ (pair d d').2 = d :=
  (pair_ends d d').imp And.left And.right

private theorem pair_right (d d' : ℕ) : (pair d d').1 = d' ∨ (pair d d').2 = d' :=
  ((pair_ends d d').imp And.right And.left).symm

private theorem old_ends (es : List (ℕ × ℕ)) (d : ℕ) : ((old es d).1 = d ∧ (old es d).2 = op es d) ∨
    ((old es d).1 = op es d ∧ (old es d).2 = d) := pair_ends _ _

private theorem old_eq {d d' : ℕ} (hd : d < 2 * es.length) (hd' : d' < 2 * es.length) :
    old es d = old es d' ↔ d = d' ∨ d = op es d' := by
  refine pair_eq_pair.trans ⟨Or.imp And.left And.left, ?_⟩
  rintro (rfl | rfl)
  exacts [.inl ⟨rfl, rfl⟩, .inr ⟨rfl, op_op hd'⟩]

private theorem old_notMem (hw : Simple n es) {d : ℕ} (hd : d < 2 * es.length) :
    old es d ∉ triangles es := fun h => by
  have h₁ := (mem_triangles.1 h).2.2
  have h₂ := start_op hw hd
  rcases old_ends es d with ⟨h₃, h₄⟩ | ⟨h₃, h₄⟩ <;> rw [h₃, h₄] at h₁
  exacts [h₂ h₁.symm, h₂ h₁]

private theorem vertex_old (hw : Simple n es) {v₀ : Fin n} {d : ℕ} (hd : d < 2 * es.length) :
    vertex hw v₀ (old es d).1 ≠ vertex hw v₀ (old es d).2 := by
  have h₁ : vertex hw v₀ (op es d) ≠ vertex hw v₀ d := fun h => start_op hw hd (by
    rw [← vertex_lt hw (op_lt hd), h, vertex_lt hw hd])
  rcases old_ends es d with ⟨h₂, h₃⟩ | ⟨h₂, h₃⟩ <;> rw [h₂, h₃]
  exacts [h₁.symm, h₁]

-- The edges of a triangle.
private theorem mem_triangles_at {v : Fin n} {d₁ d₂ d₃ : ℕ} (hne : d₁ ≠ d₂ ∧ d₁ ≠ d₃ ∧ d₂ ≠ d₃)
    (hd : ∀ d, d < 2 * es.length ∧ start es d = v ↔ d = d₁ ∨ d = d₂ ∨ d = d₃) {y : ℕ × ℕ} :
    y ∈ triangles es ∧ start es y.1 = v ↔ y = pair d₁ d₂ ∨ y = pair d₁ d₃ ∨ y = pair d₂ d₃ := by
  rw [mem_triangles]
  constructor
  · rintro ⟨⟨h, h', h''⟩, h'''⟩
    have h₁ := (hd y.1).1 ⟨h.trans h', h'''⟩
    have h₂ := (hd y.2).1 ⟨h', h''.symm.trans h'''⟩
    rw [← pair_of_lt h]
    rcases h₁ with h₁ | h₁ | h₁ <;> rcases h₂ with h₂ | h₂ | h₂ <;> first
      | exact absurd (h₁.trans h₂.symm) h.ne
      | simp [h₁, h₂, pair_eq_pair]
  · have key {d d'} (h : d ≠ d') (h₁ : d = d₁ ∨ d = d₂ ∨ d = d₃)
        (h₂ : d' = d₁ ∨ d' = d₂ ∨ d' = d₃) :
        pair d d' ∈ triangles es ∧ start es (pair d d').1 = v := by
      obtain ⟨h₁, h₁'⟩ := (hd d).2 h₁
      obtain ⟨h₂, h₂'⟩ := (hd d').2 h₂
      refine ⟨pair_mem_triangles h₁ h₂ h (h₁'.trans h₂'.symm), ?_⟩
      rcases pair_ends d d' with ⟨h₃, -⟩ | ⟨h₃, -⟩ <;> rwa [h₃]
    simp only [← mem_triangles]
    rintro (rfl | rfl | rfl)
    exacts [key hne.1 (by simp) (by simp), key hne.2.1 (by simp) (by simp),
      key hne.2.2 (by simp) (by simp)]

private theorem share {e f : ℕ × ℕ} (d : ℕ) (h₁ : e.1 = d ∨ e.2 = d) (h₂ : f.1 = d ∨ f.2 = d) :
    ShareEndpoint e f := by
  simp only [ShareEndpoint]
  omega

/-! ### Routes -/

-- A Hamiltonian circuit as a list of directed edges.
private theorem exists_route {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [Nontrivial V] (hG : G.IsHamiltonian) : ∃ e, Route (fun _ : V => True) G.Adj e := by
  obtain ⟨p, hp⟩ := hG.exists_isHamiltonianCycle (Classical.arbitrary V)
  have ht := hp.isHamiltonian_tail
  refine ⟨_, Route.of_list (l := p.tail.support) (a := p.snd)
    ⟨ht.isPath.support_nodup, fun x => iff_true_intro (ht.mem_support x)⟩ ?_ ?_⟩
  · rw [List.head?_eq_some_head p.tail.support_ne_nil, p.tail.head_support]
  · refine p.tail.isChain_adj_support.append (List.isChain_singleton _) ?_
    simp [List.getLast?_eq_some_getLast p.tail.support_ne_nil, p.adj_snd hp.isCycle.not_nil]

-- The same circuit in the other direction.
private theorem route_swap {V : Type*} {D : V → Prop} {R : V → V → Prop} {e : List (V × V)}
    (h : Route D R e) (hR : ∀ u v, R u v → R v u) : Route D R (e.map Prod.swap) := by
  have mem {u v} (h' : (u, v) ∈ e.map Prod.swap) : (v, u) ∈ e := by
    obtain ⟨⟨x, y⟩, hxy, h'⟩ := List.mem_map.1 h'
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h'
    exact hxy
  refine ⟨?_, ?_, fun u v h' => hR _ _ (h.step (mem h')), fun P hP => ?_⟩
  · rw [List.map_map]
    exact h.dst
  · rw [List.map_map]
    exact h.src
  · exact h.connected P fun u v h' => (hP (List.mem_map.2 ⟨(u, v), h', rfl⟩)).symm

/-! ### From a circuit to a path -/

-- The circuit `e` comes to `v` at the dart `P v` and leaves it at the dart `Q v`, and `T v` is the
-- third dart at `v`.
private structure Passage (es : List (ℕ × ℕ)) (e : List (Fin n × Fin n)) (P Q T : Fin n → ℕ) :
    Prop where
  route : Route (fun _ => True) (edgeGraph n es).Adj e
  ne : ∀ v, P v ≠ Q v ∧ P v ≠ T v ∧ Q v ≠ T v
  dart : ∀ (v : Fin n) d, d < 2 * es.length ∧ start es d = v ↔ d = P v ∨ d = Q v ∨ d = T v
  link : ∀ v w, (v, w) ∈ e → op es (Q v) = P w

private theorem Passage.swap {e : List (Fin n × Fin n)} {P Q T : Fin n → ℕ}
    (h : Passage es e P Q T) : Passage es (e.map Prod.swap) Q P T := by
  refine ⟨route_swap h.route fun u v => SimpleGraph.Adj.symm, fun v => ?_, fun v d => ?_,
    fun v w h' => ?_⟩
  · have := h.ne v
    exact ⟨this.1.symm, this.2.2, this.2.1⟩
  · rw [h.dart, or_left_comm]
  · obtain ⟨⟨x, y⟩, hxy, h'⟩ := List.mem_map.1 h'
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h'
    rw [← h.link _ _ hxy, op_op ((h.dart x _).2 (.inr (.inl rfl))).1]

private theorem fin_three : ∀ i j : Fin 3, i ≠ j →
    -(i + j) ≠ i ∧ -(i + j) ≠ j ∧ ∀ k, k = i ∨ k = j ∨ k = -(i + j) := by decide

open Classical in
private theorem exists_passage (hw : Simple n es) (h3 : (edgeGraph n es).IsRegularOfDegree 3)
    {e : List (Fin n × Fin n)} (h : Route (fun _ => True) (edgeGraph n es).Adj e) :
    ∃ P Q T : Fin n → ℕ, Passage es e P Q T := by
  choose nx hnx using fun v => h.out (u := v) trivial
  choose pv hpv using fun v => h.inc (v := v) trivial
  choose Q hQ hQ₁ hQ₂ using fun v => (adj_iff hw).1 (h.step (hnx v))
  choose P hP hP₁ hP₂ using fun v => (adj_iff hw).1 (h.step (hpv v)).symm
  obtain ⟨u, hu⟩ := exists_darts hw h3
  have hPQ (v) : P v ≠ Q v := by
    intro h'
    have h₁ : pv v = nx v := Fin.ext (by rw [← hP₂, ← hQ₂, h'])
    have h₂ : (edgeGraph n es).neighborFinset v ⊆ {nx v} := fun w hw' => Finset.mem_singleton.2
      ((h.two (hnx v) (h₁ ▸ hpv v) (z := w) trivial).resolve_left
        ((SimpleGraph.mem_neighborFinset _ _ _).1 hw').ne')
    have h₃ := Finset.card_le_card h₂
    rw [SimpleGraph.card_neighborFinset_eq_degree, h3 v, Finset.card_singleton] at h₃
    omega
  have hT (v) : ∃ t, t ≠ P v ∧ t ≠ Q v ∧
      ∀ d, d < 2 * es.length ∧ start es d = v ↔ d = P v ∨ d = Q v ∨ d = t := by
    obtain ⟨i, hi⟩ := ((hu v).2 (P v)).1 ⟨hP v, hP₁ v⟩
    obtain ⟨j, hj⟩ := ((hu v).2 (Q v)).1 ⟨hQ v, hQ₁ v⟩
    have hij : i ≠ j := by
      rintro rfl
      exact hPQ v (hi.symm.trans hj)
    obtain ⟨h₁, h₂, h₃⟩ := fin_three i j hij
    refine ⟨u v (-(i + j)), hi ▸ (hu v).1.ne h₁, hj ▸ (hu v).1.ne h₂, fun d => ?_⟩
    rw [(hu v).2, ← hi, ← hj]
    constructor
    · rintro ⟨k, rfl⟩
      rcases h₃ k with rfl | rfl | rfl
      exacts [.inl rfl, .inr (.inl rfl), .inr (.inr rfl)]
    · rintro (rfl | rfl | rfl)
      exacts [⟨_, rfl⟩, ⟨_, rfl⟩, ⟨_, rfl⟩]
  choose T hT₁ hT₂ hT₃ using hT
  refine ⟨P, Q, T, h, fun v => ⟨hPQ v, (hT₁ v).symm, (hT₂ v).symm⟩, hT₃, fun v w hvw => ?_⟩
  have h₁ : nx v = w := h.out_eq (hnx v) hvw
  have h₂ : pv w = v := h.inc_eq (hpv w) hvw
  refine dart_inj hw (op_lt (hQ v)) (hP w) ?_ ?_
  · rw [hQ₂, h₁, hP₁]
  · rw [op_op (hQ v), hQ₁, hP₂, h₂]

-- The gadget in the order of the path: from one block to the other one.
private def front (a g : ℕ) : List (ℕ × ℕ) :=
  [(g + 5, g + 6), (g + 3, g + 5), (g + 3, g + 6), (g + 4, g + 6), (g + 4, g + 5), (g + 2, g + 4),
    (g + 2, g + 3), (g, g + 2), (g, g + 1), (a, g)]

private def back (b g : ℕ) : List (ℕ × ℕ) :=
  [(b, g + 1), (g + 1, g + 7), (g + 7, g + 8), (g + 7, g + 9), (g + 9, g + 10), (g + 9, g + 11),
    (g + 8, g + 11), (g + 8, g + 10), (g + 10, g + 11)]

private theorem front_back_perm (a b g : ℕ) : (front a g ++ back b g).Perm (gadget a b g) := by
  let φ : ℕ → ℕ
    | 0 => a
    | 1 => b
    | k + 2 => g + k
  have h : (front 0 2 ++ back 1 2).Perm (gadget 0 1 2) := by decide
  exact h.map fun e => (φ e.1, φ e.2)

private theorem front_chain (a g : ℕ) : (front a g).IsChain ShareEndpoint := by
  simp [front, ShareEndpoint]

private theorem back_chain (b g : ℕ) : (back b g).IsChain ShareEndpoint := by
  simp [back, ShareEndpoint]

-- Where the path visits an old edge or an edge of a triangle: at the triangle, at the vertex that
-- the circuit leaves by the old edge, or at one end other than `v₀` if the circuit avoids it.
open Classical in
private noncomputable def visit (hw : Simple n es) (v₀ : Fin n) (Q : Fin n → ℕ) (y : ℕ × ℕ) :
    Fin n :=
  if h : ∃ v, y = old es (Q v) then h.choose else
    if vertex hw v₀ y.1 = v₀ then vertex hw v₀ y.2 else vertex hw v₀ y.1

namespace Passage

variable {e : List (Fin n × Fin n)} {P Q T : Fin n → ℕ} (h : Passage es e P Q T) (v : Fin n)

include h

private theorem lt : P v < 2 * es.length ∧ Q v < 2 * es.length ∧ T v < 2 * es.length :=
  ⟨((h.dart v _).2 (.inl rfl)).1, ((h.dart v _).2 (.inr (.inl rfl))).1,
    ((h.dart v _).2 (.inr (.inr rfl))).1⟩

private theorem start_eq : start es (P v) = v ∧ start es (Q v) = v ∧ start es (T v) = v :=
  ⟨((h.dart v _).2 (.inl rfl)).2, ((h.dart v _).2 (.inr (.inl rfl))).2,
    ((h.dart v _).2 (.inr (.inr rfl))).2⟩

-- If the circuit leaves `w` by the edge with the dart `d` at `v`, then `v = w` or it comes to `v`.
private theorem old_out {v w : Fin n} {d : ℕ} (hd : d < 2 * es.length ∧ start es d = v)
    (hw : old es d = old es (Q w)) : (d = Q v ∧ v = w) ∨ d = P v := by
  rcases (old_eq hd.1 (h.lt w).2.1).1 hw with rfl | rfl
  · have : v = w := Fin.ext (hd.2.symm.trans (h.start_eq w).2.1)
    exact .inl ⟨by rw [this], this⟩
  · obtain ⟨u, hu⟩ := h.route.out (u := w) trivial
    rw [h.link w u hu] at hd ⊢
    have : v = u := Fin.ext (hd.2.symm.trans (h.start_eq u).1)
    exact .inr (by rw [this])

private theorem visit_out (hw : Simple n es) (v₀ : Fin n) : visit hw v₀ Q (old es (Q v)) = v := by
  have hv : ∃ w, old es (Q v) = old es (Q w) := ⟨v, rfl⟩
  simp only [visit, hv, ↓reduceDIte]
  rcases h.old_out ⟨(h.lt v).2.1, (h.start_eq v).2.1⟩ hv.choose_spec with ⟨-, h₁⟩ | h₁
  · exact h₁.symm
  · exact absurd h₁.symm (h.ne v).1

private theorem visit_tri (hw : Simple n es) (v₀ : Fin n) {y : ℕ × ℕ} (hy : y ∈ triangles es) :
    (visit hw v₀ Q y : ℕ) = start es y.1 := by
  obtain ⟨h₁, h₂, h₃⟩ := mem_triangles.1 hy
  have hv : ¬∃ w, y = old es (Q w) := by
    rintro ⟨w, rfl⟩
    exact old_notMem hw (h.lt w).2.1 hy
  simp only [visit, hv, ↓reduceDIte]
  split
  · rw [vertex_lt hw h₂, h₃]
  · exact vertex_lt hw (h₁.trans h₂)

private theorem visit_third (hw : Simple n es) : visit hw v Q (old es (T v)) ≠ v := by
  have h₁ := (h.lt v).2.2
  have hv : ¬∃ w, old es (T v) = old es (Q w) := fun ⟨w, hw⟩ => by
    rcases h.old_out ⟨h₁, (h.start_eq v).2.2⟩ hw with ⟨h₂, -⟩ | h₂
    exacts [(h.ne v).2.2 h₂.symm, (h.ne v).2.1 h₂.symm]
  simp only [visit, hv, ↓reduceDIte]
  split
  · rename_i h₂
    exact fun h₃ => vertex_old hw h₁ (h₂.trans h₃.symm)
  · assumption

private theorem visit_iff (hw : Simple n es) (v₀ : Fin n) {y : ℕ × ℕ}
    (hy : (∃ d < 2 * es.length, old es d = y) ∨ y ∈ triangles es) :
    visit hw v₀ Q y = v ↔ (y ∈ triangles es ∧ start es y.1 = v) ∨ y = old es (Q v) ∨
      (y = old es (T v) ∧ visit hw v₀ Q (old es (T v)) = v) := by
  constructor
  · intro hv
    by_cases hy' : y ∈ triangles es
    · exact .inl ⟨hy', by rw [← h.visit_tri hw v₀ hy', hv]⟩
    obtain ⟨d, hd, rfl⟩ := hy.resolve_right hy'
    by_cases hw' : ∃ w, old es d = old es (Q w)
    · obtain ⟨w, hw'⟩ := hw'
      rw [hw', h.visit_out] at hv
      exact .inr (.inl (hv ▸ hw'))
    · -- one of the darts of the edge starts at `v`
      obtain ⟨d', hd', h₁, h₂⟩ : ∃ d' < 2 * es.length, old es d' = old es d ∧ start es d' = v := by
        have h₁ : old es (op es d) = old es d := (old_eq (op_lt hd) hd).2 (.inr rfl)
        simp only [visit, hw', ↓reduceDIte] at hv
        have h₂ : v = vertex hw v₀ (old es d).1 ∨ v = vertex hw v₀ (old es d).2 := by
          split at hv
          exacts [.inr hv.symm, .inl hv.symm]
        rcases h₂ with rfl | rfl <;> rcases old_ends es d with ⟨h₃, h₄⟩ | ⟨h₃, h₄⟩
        · exact ⟨d, hd, rfl, by rw [h₃, vertex_lt hw hd]⟩
        · exact ⟨_, op_lt hd, h₁, by rw [h₃, vertex_lt hw (op_lt hd)]⟩
        · exact ⟨_, op_lt hd, h₁, by rw [h₄, vertex_lt hw (op_lt hd)]⟩
        · exact ⟨d, hd, rfl, by rw [h₄, vertex_lt hw hd]⟩
      rcases (h.dart v d').1 ⟨hd', h₂⟩ with rfl | rfl | rfl
      · obtain ⟨u, hu⟩ := h.route.inc (v := v) trivial
        refine (hw' ⟨u, ?_⟩).elim
        rw [← h₁, ← h.link u v hu]
        exact (old_eq (op_lt (h.lt u).2.1) (h.lt u).2.1).2 (.inr rfl)
      · exact (hw' ⟨v, h₁.symm⟩).elim
      · exact .inr (.inr ⟨h₁.symm, h₁ ▸ hv⟩)
  · rintro (⟨h₁, h₂⟩ | rfl | ⟨rfl, h₁⟩)
    · exact Fin.ext ((h.visit_tri hw v₀ h₁).trans h₂)
    · exact h.visit_out v hw v₀
    · exact h₁

end Passage

private theorem exists_third {p q t a b : ℕ} (h : p ≠ q ∧ p ≠ t ∧ q ≠ t)
    (ha : a = p ∨ a = q ∨ a = t) (hb : b = p ∨ b = q ∨ b = t) (hab : a ≠ b) :
    ∃ c, c ≠ a ∧ c ≠ b ∧ ∀ d, (d = p ∨ d = q ∨ d = t) ↔ (d = a ∨ d = b ∨ d = c) := by
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;> first
    | exact absurd rfl hab
    | exact ⟨t, by grind, by grind, by grind⟩
    | exact ⟨q, by grind, by grind, by grind⟩
    | exact ⟨p, by grind, by grind, by grind⟩

private theorem IsRoot.path_of_passage (hr : IsRoot es a b r) (hw : Simple n es)
    {e : List (Fin n × Fin n)} {P Q T : Fin n → ℕ} (h : Passage es e P Q T) {v₀ : Fin n}
    (h₀ : start es a = v₀) (hQ : Q v₀ ≠ b) (hP : P v₀ ≠ a) :
    ∃ l : List (ℕ × ℕ), l.Perm r ∧ l.IsChain ShareEndpoint := by
  classical
  obtain ⟨hab, hb, hab'⟩ := mem_triangles.1 hr.special
  dsimp only at hab hb hab'
  have ha : a < 2 * es.length := hab.trans hb
  -- the third dart at `v₀`
  obtain ⟨c, hca, hcb, hc⟩ : ∃ c, c ≠ a ∧ c ≠ b ∧
      ∀ d, d < 2 * es.length ∧ start es d = v₀ ↔ d = a ∨ d = b ∨ d = c := by
    simp only [h.dart]
    exact exists_third (h.ne v₀) ((h.dart v₀ a).1 ⟨ha, h₀⟩)
      ((h.dart v₀ b).1 ⟨hb, hab'.symm.trans h₀⟩) hab.ne
  -- the old edges and the edges of the triangles other than `a, b`
  let B (y : ℕ × ℕ) : Prop := (∃ d < 2 * es.length, old es d = y) ∨ (y ∈ triangles es ∧ y ≠ (a, b))
  let A (x y : ℕ × ℕ) : Prop := ShareEndpoint x y ∧ (y = pair a c → x = pair b c)
  have tri_at {y} := mem_triangles_at (y := y) (v := v₀) ⟨hab.ne, hca.symm, hcb.symm⟩ hc
  have hac : B (pair a c) := by
    refine .inr ⟨(tri_at.2 (.inr (.inl rfl))).1, ?_⟩
    rw [← pair_of_lt (e := (a, b)) hab]
    simp [pair_eq_pair, hab.ne, hcb]
  suffices hg : ∃ g, Route B A g by
    obtain ⟨g, hg⟩ := hg
    obtain ⟨l, hl, hs, hc'⟩ := hg.listing hac
    have hne : l ≠ [] := by
      rintro rfl
      simp at hs
    -- the list ends with the edge `b, c`
    have hlast : l.getLast hne = pair b c :=
      (hg.step ((List.isChain_append.1 hc').2.2 _ (List.getLast?_eq_some_getLast hne) _ rfl)).2 rfl
    have hle : ∀ y, B y → y.2 < 2 * es.length := by
      rintro y (⟨d, hd, rfl⟩ | ⟨hy, -⟩)
      · have := op_lt hd
        simp only [old, pair]
        omega
      · exact (mem_triangles.1 hy).2.1
    refine ⟨front a (2 * es.length) ++ l ++ back b (2 * es.length), ?_, ?_⟩
    · rw [List.append_assoc]
      refine (List.perm_append_comm.append_left _).trans ?_
      rw [← List.append_assoc]
      refine ((front_back_perm a b _).append_right l).trans
        ((List.perm_ext_iff_of_nodup ?_ hr.nodup).2 fun y => ?_)
      · refine (nodup_gadget ha hb).append hl.1 fun y hy hy' => ?_
        have := hle y ((hl.2 y).1 hy')
        have := (gadget_ends y hy).2
        omega
      · rw [List.mem_append, hl.2, hr.mem, or_comm, or_assoc]
    · have hc'' : l.IsChain ShareEndpoint :=
        (List.isChain_append.1 hc').1.imp fun x y h' => (hg.step h').1
      refine ((front_chain _ _).append hc'' ?_).append (back_chain _ _) ?_
      · intro x hx y hy
        rw [hs] at hy
        obtain rfl : (a, 2 * es.length) = x := by simpa [front] using hx
        obtain rfl : pair a c = y := by simpa using hy
        simp only [ShareEndpoint, pair]
        omega
      · intro x hx y hy
        obtain rfl : (b, 2 * es.length + 1) = y := by simpa [back] using hy
        rw [List.getLast?_append_of_ne_nil _ hne, List.getLast?_eq_some_getLast hne, hlast] at hx
        obtain rfl : pair b c = x := by simpa using hx
        simp only [ShareEndpoint, pair]
        omega
  have mem_visit (v y) : B y ∧ visit hw v₀ Q y = v ↔ (y ∈ triangles es ∧ y ≠ (a, b) ∧
      start es y.1 = v) ∨ y = old es (Q v) ∨
        (y = old es (T v) ∧ visit hw v₀ Q (old es (T v)) = v) := by
    constructor
    · rintro ⟨hy, hv⟩
      refine ((h.visit_iff v hw v₀ (hy.imp_right And.left)).1 hv).imp_left
        fun h₁ => ⟨h₁.1, ?_, h₁.2⟩
      rcases hy with ⟨d, hd, rfl⟩ | hy
      · exact absurd h₁.1 (old_notMem hw hd)
      · exact hy.2
    · intro hy
      have hB : B y := by
        rcases hy with hy | rfl | ⟨rfl, -⟩
        exacts [.inr ⟨hy.1, hy.2.1⟩, .inl ⟨_, (h.lt v).2.1, rfl⟩, .inl ⟨_, (h.lt v).2.2, rfl⟩]
      exact ⟨hB, (h.visit_iff v hw v₀ (hB.imp_right And.left)).2
        (hy.imp_left fun h₁ => ⟨h₁.1, h₁.2.2⟩)⟩
  have ne_ac {y} (hy : visit hw v₀ Q y ≠ v₀) : y ≠ pair a c := by
    rintro rfl
    have := tri_at.2 (.inr (.inl rfl))
    exact hy (Fin.ext ((h.visit_tri hw v₀ this.1).trans this.2))
  have ne_bc : pair b c ≠ pair a c := by simp [pair_eq_pair, hab.ne', hca]
  refine h.route.expand (a := v₀) trivial (visit hw v₀ Q) (fun _ _ => trivial)
    (fun v => if v = v₀ then pair b c else pair (P v) (Q v)) (fun v => old es (Q v)) (fun v _ => ?_)
    fun v w hvw => ?_
  · have old_ne (d) (hd : d < 2 * es.length) {y} (hy : y ∈ triangles es) : y ≠ old es d := by
      rintro rfl
      exact old_notMem hw hd hy
    by_cases hv : v = v₀
    · subst hv
      have h₁ := old_ne _ (h.lt v).2.1 (tri_at.2 (.inr (.inl rfl))).1
      have h₂ := old_ne _ (h.lt v).2.1 (tri_at.2 (.inr (.inr rfl))).1
      refine ⟨[pair b c, pair a c, old es (Q v)], ⟨by simp [ne_bc, h₁, h₂], fun y => ?_⟩, ?_,
        by simp, by simp⟩
      · refine Iff.trans ?_ (mem_visit v y).symm
        rw [← and_assoc, and_right_comm, tri_at]
        simp only [h.visit_third v hw, and_false, or_false, List.mem_cons, List.not_mem_nil]
        rw [← pair_of_lt (e := (a, b)) hab]
        constructor
        · rintro (rfl | rfl | rfl)
          exacts [.inl ⟨.inr (.inr rfl), by simp [pair_eq_pair, hab.ne', hca]⟩,
            .inl ⟨.inr (.inl rfl), by simp [pair_eq_pair, hab.ne, hcb]⟩, .inr rfl]
        · rintro (⟨h₃ | h₃ | h₃, h₄⟩ | h₃)
          exacts [absurd h₃ h₄, .inr (.inl h₃), .inl h₃, .inr (.inr h₃)]
      · have h₃ := (hc (Q v)).1 ⟨(h.lt v).2.1, (h.start_eq v).2.1⟩
        have h₄ : (pair a c).1 = Q v ∨ (pair a c).2 = Q v := by simp only [pair]; omega
        simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]
        exact ⟨⟨share c (pair_right _ _) (pair_right _ _), fun _ => rfl⟩,
          share _ h₄ (pair_left _ _), fun h => absurd h.symm h₁⟩
    · -- the third edge at `v` is visited here or at its other end
      have tri_v {y} := mem_triangles_at (y := y) (h.ne v) (h.dart v)
      have hA {p : List (ℕ × ℕ)} (h₁ : ∀ y ∈ p, visit hw v₀ Q y = v)
          (h₂ : p.IsChain ShareEndpoint) : p.IsChain A :=
        List.isChain_iff_getElem.2 fun i hi => ⟨List.isChain_iff_getElem.1 h₂ i hi, fun h₃ =>
          absurd h₃ (ne_ac (by rwa [h₁ _ (List.getElem_mem _)]))⟩
      have mem_v (y) : B y ∧ visit hw v₀ Q y = v ↔ (y = pair (P v) (Q v) ∨ y = pair (P v) (T v) ∨
          y = pair (Q v) (T v)) ∨ y = old es (Q v) ∨
            (y = old es (T v) ∧ visit hw v₀ Q (old es (T v)) = v) := by
        rw [mem_visit, ← tri_v]
        refine or_congr_left ⟨fun h₁ => ⟨h₁.1, h₁.2.2⟩, fun h₁ => ⟨h₁.1, ?_, h₁.2⟩⟩
        rintro rfl
        exact hv (Fin.ext (h₁.2.symm.trans h₀))
      have h₃ := h.ne v
      have t₁ : pair (P v) (Q v) ≠ pair (P v) (T v) := by simp [pair_eq_pair, h₃]
      have t₂ : pair (P v) (Q v) ≠ pair (Q v) (T v) := by simp [pair_eq_pair, h₃]
      have t₃ : pair (P v) (T v) ≠ pair (Q v) (T v) := by simp [pair_eq_pair, h₃]
      have o₁ := old_ne _ (h.lt v).2.1 (tri_v.2 (.inl rfl)).1
      have o₂ := old_ne _ (h.lt v).2.1 (tri_v.2 (.inr (.inl rfl))).1
      have o₃ := old_ne _ (h.lt v).2.1 (tri_v.2 (.inr (.inr rfl))).1
      have o₄ := old_ne _ (h.lt v).2.2 (tri_v.2 (.inl rfl)).1
      have o₅ := old_ne _ (h.lt v).2.2 (tri_v.2 (.inr (.inl rfl))).1
      have o₆ := old_ne _ (h.lt v).2.2 (tri_v.2 (.inr (.inr rfl))).1
      have o₇ : old es (T v) ≠ old es (Q v) := fun h₄ => by
        rcases h.old_out ⟨(h.lt v).2.2, (h.start_eq v).2.2⟩ h₄ with ⟨h₅, -⟩ | h₅
        exacts [h₃.2.2 h₅.symm, h₃.2.1 h₅.symm]
      by_cases hT : visit hw v₀ Q (old es (T v)) = v
      · have hl : Lists (fun y => B y ∧ visit hw v₀ Q y = v) [pair (P v) (Q v), pair (P v) (T v),
            old es (T v), pair (Q v) (T v), old es (Q v)] := by
          refine ⟨by simp [t₁, t₂, t₃, o₁, o₂, o₃, o₄, o₅, o₆.symm, o₇],
            fun y => Iff.trans ?_ (mem_v y).symm⟩
          simp only [hT, and_true, List.mem_cons, List.not_mem_nil, or_false]
          simp only [or_assoc, or_left_comm, or_comm]
        refine ⟨_, hl, hA (fun y hy => ((hl.2 y).1 hy).2) ?_, by simp [hv], by simp⟩
        simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]
        exact ⟨share _ (pair_left _ _) (pair_left _ _), share _ (pair_right _ _) (pair_left _ _),
          share _ (pair_left _ _) (pair_right _ _), share _ (pair_left _ _) (pair_left _ _)⟩
      · have hl : Lists (fun y => B y ∧ visit hw v₀ Q y = v) [pair (P v) (Q v), pair (P v) (T v),
            pair (Q v) (T v), old es (Q v)] := by
          refine ⟨by simp [t₁, t₂, t₃, o₁, o₂, o₃], fun y => Iff.trans ?_ (mem_v y).symm⟩
          simp only [hT, and_false, List.mem_cons, List.not_mem_nil, or_false]
          simp only [or_left_comm, or_comm]
        refine ⟨_, hl, hA (fun y hy => ((hl.2 y).1 hy).2) ?_, by simp [hv], by simp⟩
        simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]
        exact ⟨share _ (pair_left _ _) (pair_left _ _), share _ (pair_right _ _) (pair_right _ _),
          share _ (pair_left _ _) (pair_left _ _)⟩
  · have h₁ := h.link v w hvw
    have h₂ : (old es (Q v)).1 = P w ∨ (old es (Q v)).2 = P w := by
      rw [← h₁]
      exact pair_right _ _
    by_cases hw' : w = v₀
    · subst hw'
      simp only [↓reduceIte]
      have h₃ := (hc (P w)).1 ⟨(h.lt w).1, (h.start_eq w).1⟩
      have h₄ : (pair b c).1 = P w ∨ (pair b c).2 = P w := by simp only [pair]; omega
      exact ⟨share _ h₂ h₄, fun h => absurd h ne_bc⟩
    · simp only [hw', ↓reduceIte]
      refine ⟨share (P w) h₂ (pair_left _ _), fun h₃ => (ne_ac ?_ h₃).elim⟩
      have h₄ := (mem_triangles_at (h.ne w) (h.dart w)).2 (.inl rfl)
      rwa [Fin.ext ((h.visit_tri hw v₀ h₄.1).trans h₄.2)]

-- If a simple cubic graph is Hamiltonian, then the edges of its expanded graph have an order in
-- which consecutive edges share an end.
open Classical in
public theorem IsRoot.path_of_hamiltonian (hr : IsRoot es a b r) (hw : Simple n es)
    (h3 : (edgeGraph n es).IsRegularOfDegree 3) (hG : (edgeGraph n es).IsHamiltonian) :
    ∃ l : List (ℕ × ℕ), l.Perm r ∧ l.IsChain ShareEndpoint := by
  have hab := mem_triangles.1 hr.special
  let v₀ : Fin n := ⟨start es a, start_lt hw (hab.1.trans hab.2.1)⟩
  have : Nontrivial (Fin n) := by
    have := (edgeGraph n es).degree_lt_card_verts v₀
    rw [h3 v₀, Fintype.card_fin] at this
    exact Fin.nontrivial_iff_two_le.2 (by omega)
  obtain ⟨e, he⟩ := exists_route hG
  obtain ⟨P, Q, T, h⟩ := exists_passage hw h3 he
  have h₁ := (h.ne v₀).1
  -- if needed, follow the circuit in the other direction
  by_cases h₂ : Q v₀ = b ∨ P v₀ = a
  · have h₃ : a ≠ b := hab.1.ne
    exact hr.path_of_passage hw h.swap (v₀ := v₀) rfl (by grind) (by grind)
  · exact hr.path_of_passage hw h rfl (fun h₃ => h₂ (.inl h₃)) fun h₃ => h₂ (.inr h₃)

end MetaMathlibExt.Complexity.NPComplete.HamiltonianPathFourRegularPlanar.Internal
