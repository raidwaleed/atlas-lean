/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.LineGraphHamiltonianPathDefs
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.LineGraphHamiltonianPathMemNP
import CSLibExt.Computability.Complexity.Karp.MonotoneThreeSat
import CSLibExt.Computability.Complexity.Karp.ThreeSatComplete
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists

/-!
# SAT reduces to HAMILTONIAN PATH IN LINE GRAPHS

SAT reduces to 3-SAT, and 3-SAT to MONOTONE 3-SAT, where every decodable output of the second
reduction is well-formed (`MonotoneThreeSat.exists_sat3Dec_reduction_wellFormed`). This module sends
the instances of MONOTONE 3-SAT to instances of HAMILTONIAN PATH IN LINE GRAPHS. The construction is
correct on well-formed instances. It is not a reduction from MONOTONE 3-SAT on its own, since it
does not check that its input is well-formed, but after the other two it gives a reduction from SAT
(`satDec_polyManyOneRed_lineGraphHamiltonianPath`).

A Hamiltonian path of a line graph is an ordering of the edges of the graph in which consecutive
edges share an end (`feasible_iff`). It is a trail that meets every edge once: the trail *crosses*
an edge if it goes on from the other end of the edge, and *touches* it if it goes on from the same
end. A formula with the clauses `C_0, …, C_(m-1)` is sent to the following graph.

* The *hub* is a vertex with two pendant paths of length two. The trail has one of its ends on each
  of these paths, so at every vertex outside them it crosses evenly many edges.
* A *link* joins two vertices by a path with two inner vertices. The trail crosses all three edges
  of a link: by parity it crosses all of them or none, and it has to come to the middle edge.
* Every variable `x` that occurs in the formula has a vertex with a link to the hub. Each of its two
  literals `l` has a *route* `x, l_0, …, l_m, hub`. By parity at `x`, the trail crosses the first
  edge of exactly one of the two routes.
* For every `j < m`, two links join `l_j` to the vertex of `C_j` if `l` is in `C_j`, and to the hub
  otherwise. By parity at `l_0, …, l_(m-1)`, the trail crosses all edges of the route of `l` before
  `l_m`, or none of them.

Make a literal true if the trail crosses the first edge of its route. The trail has to come to the
vertex of `C_j`, and it can do so only along the route of a literal `l` in `C_j`, over `l_j`. So the
assignment satisfies the formula.

Conversely, let an assignment satisfy the formula. For every variable that occurs in it, the link to
the hub and the route of the true literal form a closed trail. The links at the routes of the true
literals can be spliced into these trails. Then the trail has come to every clause, so the links at
the routes of the false literals can be spliced in at the clauses and at the hub. The edges that are
left are on the routes of the false literals, and each of them has an end on the trail, which can
touch it there. The trail starts on one of the pendant paths and ends on the other.

For the underlying NP-hardness result: A. A. Bertossi, *The edge Hamiltonian path problem is
NP-complete*, Information Processing Letters 13 (1981), 157-159, doi:10.1016/0020-0190(81)90048-X
(not read; unverified); recorded in M. Lampis, K. Makino, V. Mitsou and Y. Uno, *Parameterized edge
Hamiltonicity*, Discrete Applied Mathematics 248 (2018), 68-78, doi:10.1016/j.dam.2017.04.045,
Section 1 (not read; unverified).
-/

namespace MetaMathlibExt.Complexity.NPComplete.LineGraphHamiltonianPath

open MetaMathlibExt BitstringEncoding ComplexityTheory
open Cslib.Complexity.PolynomialEncoding
open Cslib.Logic.LegacyPL (CNF CNFClause)
open MonotoneThreeSat (MonotoneThreeSatInstance)
open HamiltonianPathUndirected
  (HamiltonianPathUndirectedInstance WellFormed HamiltonianPathUndirectedFeasible)

/-! ### Trails -/

section Trails

variable {V : Type}

-- The vertex `v` is an end of the edge `e`.
private abbrev On (v : V) (e : V × V) : Prop := v = e.1 ∨ v = e.2

-- Two edges meet when they share an end.
private def Meet (e f : V × V) : Prop := ∃ v, On v e ∧ On v f

-- A trail from `u` to `w`. Each step records an edge on the present vertex and the end of this
-- edge where the trail goes on: the other end when the trail crosses the edge, and the present
-- vertex when it only touches the edge.
private def Trail : V → List ((V × V) × V) → V → Prop
  | u, [], w => u = w
  | u, a :: s, w => On u a.1 ∧ On a.2 a.1 ∧ Trail a.2 s w

private theorem Trail.append {u v w : V} {s t : List ((V × V) × V)} (hs : Trail u s v)
    (ht : Trail v t w) : Trail u (s ++ t) w := by
  induction s generalizing u with
  | nil => exact (show u = v from hs) ▸ ht
  | cons a s ih => exact ⟨hs.1, hs.2.1, ih hs.2.2⟩

-- A trail can be cut at every vertex that it reaches.
private theorem Trail.split {u v w : V} {s : List ((V × V) × V)} (h : Trail u s w)
    (hv : v = u ∨ v ∈ s.map Prod.snd) :
    ∃ s₁ s₂, s = s₁ ++ s₂ ∧ Trail u s₁ v ∧ Trail v s₂ w := by
  rcases hv with rfl | hv
  · exact ⟨[], s, rfl, rfl, h⟩
  induction s generalizing u with
  | nil => simp at hv
  | cons a s ih =>
    rcases List.mem_cons.1 hv with rfl | hv
    · exact ⟨[a], s, rfl, ⟨h.1, h.2.1, rfl⟩, h.2.2⟩
    · obtain ⟨s₁, s₂, rfl, h₁, h₂⟩ := ih h.2.2 hv
      exact ⟨a :: s₁, s₂, rfl, ⟨h.1, h.2.1, h₁⟩, h₂⟩

private theorem Trail.isChain {u w : V} {s : List ((V × V) × V)} (h : Trail u s w) :
    (s.map Prod.fst).IsChain Meet := by
  induction s generalizing u with
  | nil => simp
  | cons a s ih =>
    cases s with
    | nil => simp
    | cons b s => exact List.isChain_cons_cons.2 ⟨⟨a.2, h.2.1, h.2.2.1⟩, ih h.2.2⟩

private theorem exists_trail {l : List (V × V)} (h : l.IsChain Meet) {u : V}
    (hu : ∀ e ∈ l.head?, On u e) : ∃ s w, s.map Prod.fst = l ∧ Trail u s w := by
  induction l generalizing u with
  | nil => exact ⟨[], u, rfl, rfl⟩
  | cons e l ih =>
    have hu' : On u e := hu e rfl
    cases l with
    | nil => exact ⟨[(e, u)], u, rfl, hu', hu', rfl⟩
    | cons f l =>
      obtain ⟨⟨v, hv, hv'⟩, hl⟩ := List.isChain_cons_cons.1 h
      obtain ⟨s, w, hs, hw⟩ := ih hl (u := v) (by simpa using hv')
      exact ⟨(e, v) :: s, w, by rw [List.map_cons, hs], hu', hv, hw⟩

-- `c` is the set of the edges in `E` that a trail from `u` to `w` crosses. Every vertex other than
-- the two ends of the trail is on evenly many of them. If a set of vertices does not contain `u`
-- but both ends of an edge, then the trail enters this set across an edge.
private structure Crossed [DecidableEq V] (E : List (V × V)) (u w : V) (c : Finset (V × V)) :
    Prop where
  sub : ∀ e ∈ c, e ∈ E
  even : ∀ x, Even ((c.filter (On x)).card + (if x = u then 1 else 0) + if x = w then 1 else 0)
  enter : ∀ S : V → Prop, ¬S u → ∀ e ∈ E, S e.1 → S e.2 → ∃ e ∈ c, ¬(S e.1 ↔ S e.2)

private theorem exists_crossed [DecidableEq V] {u w : V} {s : List ((V × V) × V)}
    (h : Trail u s w) (hd : (s.map Prod.fst).Nodup) (hl : ∀ e ∈ s.map Prod.fst, e.1 ≠ e.2) :
    ∃ c, Crossed (s.map Prod.fst) u w c := by
  induction s generalizing u with
  | nil =>
    obtain rfl : u = w := h
    exact ⟨∅, by simp, fun x => by by_cases hx : x = u <;> simp [hx, parity_simps], by simp⟩
  | cons a s ih =>
    obtain ⟨e, v⟩ := a
    obtain ⟨hu, hv, h⟩ := h
    simp only [List.map_cons, List.nodup_cons, List.mem_cons, forall_eq_or_imp] at hd hl hu hv h ⊢
    obtain ⟨c, hc, hp, hS⟩ := ih h hd.2 hl.2
    by_cases huv : u = v
    · subst huv
      refine ⟨c, fun e he => List.mem_cons_of_mem _ (hc e he), hp, fun S hu' =>
        List.forall_mem_cons.2 ⟨fun h₁ h₂ => ?_, hS S hu'⟩⟩
      rcases hu with rfl | rfl <;> contradiction
    · have he : e ∉ c := fun he => hd.1 (hc e he)
      have hx (x : V) : On x e ↔ x = u ∨ x = v := by
        unfold On at hu hv ⊢
        grind
      refine ⟨insert e c, fun f hf => ?_, fun x => ?_, fun S hu' => ?_⟩
      · rcases Finset.mem_insert.1 hf with rfl | hf
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (hc f hf)
      · have := hp x
        rw [Finset.filter_insert]
        rcases eq_or_ne x u with rfl | hxu
        · rw [ite_eq_left ((hx x).2 (.inl rfl)), Finset.card_insert_of_notMem (by simp [he])]
          simp only [huv, ↓reduceIte, parity_simps] at this ⊢
          tauto
        · rcases eq_or_ne x v with rfl | hxv
          · rw [ite_eq_left ((hx x).2 (.inr rfl)), Finset.card_insert_of_notMem (by simp [he])]
            simpa [hxu] using this
          · rw [ite_eq_right fun h => ((hx x).1 h).elim hxu hxv]
            simpa [hxu, hxv] using this
      · by_cases hS' : S e.1 ↔ S e.2
        · have hue : ¬S e.1 ∧ ¬S e.2 := by
            rcases hu with rfl | rfl
            · exact ⟨hu', fun h => hu' (hS'.2 h)⟩
            · exact ⟨fun h => hu' (hS'.1 h), hu'⟩
          refine List.forall_mem_cons.2 ⟨fun h => absurd h hue.1, fun f hf h₁ h₂ => ?_⟩
          obtain ⟨g, hg, hg'⟩ := hS S (by rcases hv with rfl | rfl <;> tauto) f hf h₁ h₂
          exact ⟨g, Finset.mem_insert_of_mem hg, hg'⟩
        · exact fun f _ _ _ => ⟨e, Finset.mem_insert_self e c, hS'⟩

namespace Crossed

variable [DecidableEq V] {E : List (V × V)} {u w x : V} {c : Finset (V × V)}

-- Parity at a vertex `x`, with the list `J` of all edges on `x`.
private theorem par (h : Crossed E u w c) (hx : x ≠ u ∧ x ≠ w) {J : List (V × V)} (hJ : J.Nodup)
    (h₁ : ∀ e ∈ J, On x e) (h₂ : ∀ e ∈ E, On x e → e ∈ J) : Even (J.countP (· ∈ c)) := by
  have := h.even x
  simp only [hx, ↓reduceIte, add_zero] at this
  convert this using 1
  rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup (hJ.filter _)]
  congr 1
  ext e
  simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq, Finset.mem_filter]
  exact ⟨fun h => ⟨h.2, h₁ e h.1⟩, fun h' => ⟨h₂ e (h.sub e h'.1) h'.2, h'.1⟩⟩

private theorem two (h : Crossed E u w c) (hx : x ≠ u ∧ x ≠ w) {e f : V × V} (hd : [e, f].Nodup)
    (ho : ∀ g ∈ [e, f], On x g) (h' : ∀ g ∈ E, On x g → g = e ∨ g = f) : e ∈ c ↔ f ∈ c := by
  have := h.par hx hd ho (by simpa using h')
  by_cases h₁ : e ∈ c <;> by_cases h₂ : f ∈ c <;> simp_all [parity_simps]

private theorem three (h : Crossed E u w c) (hx : x ≠ u ∧ x ≠ w) {e f g : V × V}
    (hd : [e, f, g].Nodup) (ho : ∀ k ∈ [e, f, g], On x k)
    (h' : ∀ k ∈ E, On x k → k = e ∨ k = f ∨ k = g) (he : e ∈ c) : f ∈ c ↔ g ∉ c := by
  have := h.par hx hd ho (by simpa using h')
  by_cases h₁ : f ∈ c <;> by_cases h₂ : g ∈ c <;> simp_all [parity_simps]

private theorem four (h : Crossed E u w c) (hx : x ≠ u ∧ x ≠ w) {e f g k : V × V}
    (hd : [e, f, g, k].Nodup) (ho : ∀ k' ∈ [e, f, g, k], On x k')
    (h' : ∀ k' ∈ E, On x k' → k' = e ∨ k' = f ∨ k' = g ∨ k' = k) (hg : g ∈ c) (hk : k ∈ c) :
    e ∈ c ↔ f ∈ c := by
  have := h.par hx hd ho (by simpa using h')
  by_cases h₁ : e ∈ c <;> by_cases h₂ : f ∈ c <;> simp_all [parity_simps]

private theorem near (h : Crossed E u w c) {r r' : V} (hr : r ≠ u) (hr' : r' ≠ u)
    (hm : (r, r') ∈ E) : ∃ g ∈ c, On r g ∨ On r' g := by
  obtain ⟨g, hg, hg'⟩ := h.enter (fun v => v = r ∨ v = r') (by tauto) _ hm (.inl rfl) (.inr rfl)
  exact ⟨g, hg, by unfold On; tauto⟩

-- On a pendant path `r, r', b`, the trail ends at `r` or `r'`.
private theorem tail (h : Crossed E u w c) {r r' b : V} (hm : (r, r') ∈ E) (hb : r ≠ r')
    (h₁ : ∀ g ∈ E, On r g → g = (r, r')) (h₂ : ∀ g ∈ E, On r' g → g = (r, r') ∨ g = (r', b)) :
    (r = u ∨ r' = u) ∨ r = w ∨ r' = w := by
  by_contra! hn
  obtain ⟨⟨hu, hu'⟩, hw, hw'⟩ := hn
  have p₁ := h.par ⟨hu, hw⟩ (J := [(r, r')]) (by simp) (by simp [On]) (by simpa using h₁)
  have p₂ := h.two ⟨hu', hw'⟩ (by simp [hb]) (by simp [On]) h₂
  have hn : (r, r') ∉ c := fun hn => by simp [hn] at p₁
  obtain ⟨g, hg, hg' | hg'⟩ := h.near hu hu' hm
  · exact hn (h₁ g (h.sub g hg) hg' ▸ hg)
  · rcases h₂ g (h.sub g hg) hg' with rfl | rfl
    exacts [hn hg, hn (p₂.2 hg)]

-- The trail crosses a link `a, r, r', b` if it does not end at `r` or `r'`.
private theorem link (h : Crossed E u w c) {r r' a b : V} (hr : r ≠ u ∧ r ≠ w)
    (hr' : r' ≠ u ∧ r' ≠ w) (hm : (r, r') ∈ E) (ha : a ≠ r') (hb : r ≠ r')
    (h₁ : ∀ g ∈ E, On r g → g = (r, a) ∨ g = (r, r'))
    (h₂ : ∀ g ∈ E, On r' g → g = (r, r') ∨ g = (r', b)) : (r, a) ∈ c ∧ (r', b) ∈ c := by
  have p₁ := h.two hr (by simp [ha]) (by simp [On]) h₁
  have p₂ := h.two hr' (by simp [hb]) (by simp [On]) h₂
  suffices (r, r') ∈ c from ⟨p₁.2 this, p₂.1 this⟩
  obtain ⟨g, hg, hg' | hg'⟩ := h.near hr.1 hr'.1 hm
  · rcases h₁ g (h.sub g hg) hg' with rfl | rfl
    exacts [p₁.1 hg, hg]
  · rcases h₂ g (h.sub g hg) hg' with rfl | rfl
    exacts [hg, p₂.2 hg]

end Crossed

-- `Tour z A P`: some closed trail at `z` passes exactly the edges of `A` and reaches every vertex
-- with the property `P`.
private def Tour (z : V) (A : Multiset (V × V)) (P : V → Prop) : Prop :=
  ∃ s, Trail z s z ∧ (s.map Prod.fst : Multiset (V × V)) = A ∧
    ∀ v, P v → v = z ∨ v ∈ s.map Prod.snd

private theorem Tour.splice {z x : V} {A B : Multiset (V × V)} {P Q : V → Prop}
    (h : Tour z A P) (hx : P x) (h' : Tour x B Q) : Tour z (A + B) fun v => P v ∨ Q v := by
  obtain ⟨s, hs, rfl, hP⟩ := h
  obtain ⟨t, ht, rfl, hQ⟩ := h'
  have hx' := hP x hx
  obtain ⟨s₁, s₂, rfl, h₁, h₂⟩ := hs.split hx'
  refine ⟨s₁ ++ (t ++ s₂), h₁.append (ht.append h₂), ?_, fun v hv => ?_⟩
  · simp only [List.map_append, ← Multiset.coe_add]
    abel
  · simp only [List.map_append, List.mem_append] at hP hx' ⊢
    rcases hv with hv | hv
    · have := hP v hv
      tauto
    · rcases hQ v hv with rfl | hv <;> tauto

private theorem Tour.sum {ι : Type} {z : V} {A : Multiset (V × V)} {P : V → Prop}
    (h : Tour z A P) (S : Finset ι) {B : ι → Multiset (V × V)} {Q : ι → V → Prop}
    (hS : ∀ i ∈ S, ∃ x, P x ∧ Tour x (B i) (Q i)) :
    Tour z (A + ∑ i ∈ S, B i) fun v => P v ∨ ∃ i ∈ S, Q i v := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using h
  | insert i S hi ih =>
    obtain ⟨x, hx, hB⟩ := hS i (Finset.mem_insert_self i S)
    obtain ⟨s, h₁, h₂, h₃⟩ :=
      (ih fun j hj => hS j (Finset.mem_insert_of_mem hj)).splice (.inl hx) hB
    refine ⟨s, h₁, by rw [h₂, Finset.sum_insert hi, add_comm (B i), add_assoc], fun v hv => h₃ v ?_⟩
    simp only [Finset.mem_insert, exists_eq_or_imp] at hv
    exact hv.elim (.inl ∘ .inl) fun h => h.elim .inr (.inl ∘ .inr)

private theorem Tour.touch {e : V × V} {v : V} (h : On v e) : Tour v {e} fun _ => False :=
  ⟨[(e, v)], ⟨h, h, rfl⟩, rfl, fun _ h => h.elim⟩

end Trails

/-! ### The graph -/

-- A vertex has a kind, a literal and a position. The kinds are `0` and `1` for the tips, `2` and
-- `3` for their neighbours, `6` for the variables, `11` for the clauses, `12` for the routes, `13`
-- for the hub, and `4, 5` and `7, 9` and `8, 10` for the inner vertices of the links. Edges are
-- directed so that the sum of kind and position increases.
private abbrev Vert := ℕ × (ℕ × Bool) × ℕ

private abbrev tip (i : ℕ) : Vert := (i, (0, false), 0)

private abbrev var (x : ℕ) : Vert := (6, (x, false), 0)

private abbrev clause (j : ℕ) : Vert := (11, (0, false), j)

private abbrev lit (l : ℕ × Bool) (j : ℕ) : Vert := (12, l, j)

private abbrev hub (m : ℕ) : Vert := (13, (0, false), m)

private def link (a b : ℕ) (l : ℕ × Bool) (j : ℕ) (u v : Vert) : List (Vert × Vert) :=
  [((a, l, j), u), ((a, l, j), (b, l, j)), ((b, l, j), v)]

private def tails (m : ℕ) : List (Vert × Vert) :=
  [(tip 0, tip 2), (tip 2, hub m), (tip 1, tip 3), (tip 3, hub m)]

private def stem (m x : ℕ) : List (Vert × Vert) := link 4 5 (x, false) 0 (hub m) (var x)

-- The first and the last edge of a route.
private def ends (m : ℕ) (l : ℕ × Bool) : List (Vert × Vert) :=
  [(var l.1, lit l 0), (lit l m, hub m)]

private def loops (l : ℕ × Bool) (j : ℕ) (t : Vert) : List (Vert × Vert) :=
  link 7 9 l j (lit l j) t ++ link 8 10 l j (lit l j) t

-- The two literals of each variable in a list.
private def lits (I : List ℕ) : List (ℕ × Bool) := I.flatMap fun x => [(x, false), (x, true)]

section Graph

-- The graph for the variables in `I` and `m` clauses, where the literal `l` is in the clause `j`
-- when `occ l j`.
variable (I : List ℕ) (m : ℕ) (occ : ℕ × Bool → ℕ → Prop) [∀ l j, Decidable (occ l j)]

private def target (l : ℕ × Bool) (j : ℕ) : Vert := if occ l j then clause j else hub m

private def bead (l : ℕ × Bool) (j : ℕ) : List (Vert × Vert) :=
  (lit l j, lit l (j + 1)) :: loops l j (target m occ l j)

private def edges : List (Vert × Vert) :=
  tails m ++ I.flatMap (stem m) ++ (lits I).flatMap (ends m) ++
    (lits I ×ˢ List.range m).flatMap fun p => bead m occ p.1 p.2

variable {I m occ}

private theorem mem_lits {l : ℕ × Bool} : l ∈ lits I ↔ l.1 ∈ I := by
  obtain ⟨x, _ | _⟩ := l <;> simp [lits]

private theorem forall_edges {p : Vert × Vert → Prop} : (∀ e ∈ edges I m occ, p e) ↔
    (∀ e ∈ tails m, p e) ∧ (∀ x ∈ I, ∀ e ∈ stem m x, p e) ∧ ∀ l, l.1 ∈ I →
      (∀ e ∈ ends m l, p e) ∧ ∀ j < m, ∀ e ∈ bead m occ l j, p e := by
  simp only [edges, List.forall_mem_append, List.forall_mem_flatMap, List.mem_product,
    List.mem_range, mem_lits, Prod.forall, and_imp, and_assoc, imp_and, forall_and]
  grind

private theorem rank_lt : ∀ e ∈ edges I m occ, e.1.1 + e.1.2.2 < e.2.1 + e.2.2.2 := by
  simp only [forall_edges, tails, stem, ends, bead, loops, link, target, List.cons_append,
    List.nil_append, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  refine ⟨by omega, fun _ _ => by omega, fun l _ => ⟨by omega, fun j hj => ?_⟩⟩
  split <;> dsimp only <;> omega

private theorem nodup_flatMap {α β : Type} {l : List α} {f : α → List β} (k : β → α) (hl : l.Nodup)
    (hf : ∀ a, (f a).Nodup) (hk : ∀ a, ∀ b ∈ f a, k b = a) : (l.flatMap f).Nodup :=
  List.nodup_flatMap.2 ⟨fun a _ => hf a, hl.pairwise_of_forall_ne fun a _ b _ hab e ha hb =>
    hab ((hk a e ha).symm.trans (hk b e hb))⟩

private theorem nodup_append {α : Type} {l l' : List α} (k : α → ℕ) (n : ℕ) (hl : l.Nodup)
    (hl' : l'.Nodup) (h : ∀ a ∈ l, k a < n) (h' : ∀ a ∈ l', n ≤ k a) : (l ++ l').Nodup :=
  List.nodup_append.2 ⟨hl, hl', fun a ha b hb hab => (h a ha).not_ge (hab ▸ h' b hb)⟩

private theorem nodup_lits (hI : I.Nodup) : (lits I).Nodup :=
  nodup_flatMap Prod.fst hI (by simp) (by simp)

private theorem nodup_edges (hI : I.Nodup) : (edges I m occ).Nodup := by
  -- `k` tells the four parts of the list apart
  let k (e : Vert × Vert) : ℕ :=
    if e.1.1 < 6 then e.1.1 else if e.1.1 = 6 ∨ e.1.1 = 12 ∧ e.2.1 = 13 then 6 else 7
  refine nodup_append k 7 (nodup_append k 6 (nodup_append k 4 ?_ ?_ ?_ ?_) ?_ ?_ ?_) ?_ ?_ ?_
  · simp [tails]
  · exact nodup_flatMap (fun e => e.1.2.1.1) hI (by simp [stem, link]) (by simp [stem, link])
  · simp [tails, k]
  · simp only [List.forall_mem_flatMap]
    simp [stem, link, k]
  · exact nodup_flatMap (fun e => if e.1.1 = 6 then e.2.2.1 else e.1.2.1) (nodup_lits hI)
      (by simp [ends]) (by simp [ends])
  · simp only [List.forall_mem_append, List.forall_mem_flatMap]
    simp [tails, stem, link, k]
  · simp only [List.forall_mem_flatMap]
    simp [ends, k]
  · exact nodup_flatMap (fun e => e.1.2) ((nodup_lits hI).product List.nodup_range)
      (by simp [bead, loops, link]) (by simp [bead, loops, link])
  · simp only [List.forall_mem_append, List.forall_mem_flatMap]
    simp [tails, stem, ends, link, k]
  · simp only [List.forall_mem_flatMap]
    simp [bead, loops, link, k]

/-! ### An assignment from an ordering of the edges -/

-- The edge before `l_j` on the route of `l`.
private def prev (l : ℕ × Bool) (j : ℕ) : Vert × Vert :=
  if j = 0 then (var l.1, lit l 0) else (lit l (j - 1), lit l j)

-- The edges on a vertex, by the kinds of the edges.
local macro "incidence" : tactic => `(tactic|
  (refine forall_edges.2 ⟨?_, fun x _ => ?_, fun l _ => ⟨?_, fun k _ => ?_⟩⟩ <;>
    simp only [On, tails, stem, ends, bead, loops, link, target, prev, List.cons_append,
      List.nil_append, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true,
      and_true, Prod.mk.injEq] <;> grind))

private theorem at_tip {i : ℕ} (hi : i = 0 ∨ i = 1) :
    ∀ e ∈ edges I m occ, On (tip i) e → e = (tip i, tip (i + 2)) := by
  rcases hi with rfl | rfl <;> incidence

private theorem at_tip' {i : ℕ} (hi : i = 0 ∨ i = 1) : ∀ e ∈ edges I m occ, On (tip (i + 2)) e →
    e = (tip i, tip (i + 2)) ∨ e = (tip (i + 2), hub m) := by
  rcases hi with rfl | rfl <;> incidence

private theorem at_stem {x : ℕ} : ∀ e ∈ edges I m occ, On (4, (x, false), 0) e →
    e = ((4, (x, false), 0), hub m) ∨ e = ((4, (x, false), 0), (5, (x, false), 0)) := by
  incidence

private theorem at_stem' {x : ℕ} : ∀ e ∈ edges I m occ, On (5, (x, false), 0) e →
    e = ((4, (x, false), 0), (5, (x, false), 0)) ∨ e = ((5, (x, false), 0), var x) := by
  incidence

private theorem at_loops {a : ℕ} (ha : a = 7 ∨ a = 8) {l : ℕ × Bool} {j : ℕ} :
    ∀ e ∈ edges I m occ, On (a, l, j) e →
      e = ((a, l, j), lit l j) ∨ e = ((a, l, j), (a + 2, l, j)) := by
  rcases ha with rfl | rfl <;> incidence

private theorem at_loops' {a : ℕ} (ha : a = 7 ∨ a = 8) {l : ℕ × Bool} {j : ℕ} :
    ∀ e ∈ edges I m occ, On (a + 2, l, j) e →
      e = ((a, l, j), (a + 2, l, j)) ∨ e = ((a + 2, l, j), target m occ l j) := by
  rcases ha with rfl | rfl <;> incidence

private theorem at_var {x : ℕ} : ∀ e ∈ edges I m occ, On (var x) e →
    e = ((5, (x, false), 0), var x) ∨ e = (var x, lit (x, false) 0) ∨
      e = (var x, lit (x, true) 0) := by
  have h : ∀ e ∈ edges I m occ, On (var x) e →
      e = ((5, (x, false), 0), var x) ∨ ∃ b, e = (var x, lit (x, b) 0) := by
    incidence
  simpa only [Bool.exists_bool] using h

private theorem at_lit {l : ℕ × Bool} {j : ℕ} (hj : j < m) : ∀ e ∈ edges I m occ, On (lit l j) e →
    e = prev l j ∨ e = (lit l j, lit l (j + 1)) ∨ e = ((7, l, j), lit l j) ∨
      e = ((8, l, j), lit l j) := by
  incidence

-- The vertices around the clause `j`. Only edges of the routes of its literals leave them.
private def Near (occ : ℕ × Bool → ℕ → Prop) (j : ℕ) (v : Vert) : Prop :=
  v = clause j ∨ (7 ≤ v.1 ∧ v.1 ≤ 12 ∧ v.1 ≠ 11) ∧ occ v.2.1 j ∧ v.2.2 = j

private theorem at_clause {j : ℕ} (hj : j < m) :
    ∀ e ∈ edges I m occ, ¬(Near occ j e.1 ↔ Near occ j e.2) →
      ∃ l, l.1 ∈ I ∧ occ l j ∧ (e = prev l j ∨ e = (lit l j, lit l (j + 1))) := by
  refine forall_edges.2 ⟨?_, fun x _ => ?_, fun l hl => ⟨?_, fun k _ => ?_⟩⟩
  · simp [Near, tails]
  · simp [Near, stem, link]
  · simp only [Near, ends, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true,
      and_true]
    refine ⟨fun h => ⟨l, hl, ?_⟩, fun h => ⟨l, hl, ?_⟩⟩ <;> simp [prev] at h ⊢ <;> grind
  · simp only [Near, bead, loops, link, List.cons_append, List.nil_append, List.forall_mem_cons,
      List.not_mem_nil, false_imp_iff, implies_true, and_true]
    refine ⟨fun h => ⟨l, hl, ?_⟩, ?_⟩
    · simp [prev] at h ⊢
      grind
    · simp [target]
      grind

private theorem assignment_of_chain (hI : I.Nodup) (hocc : ∀ j < m, ∃ l, l.1 ∈ I ∧ occ l j)
    {E : List (Vert × Vert)} (hE : E.Perm (edges I m occ)) (hm : E.IsChain Meet) :
    ∃ a : ℕ → Bool, ∀ j < m, ∃ x ∈ I, occ (x, a x) j := by
  obtain ⟨u, hu⟩ : ∃ u, ∀ e ∈ E.head?, On u e := by
    cases E with
    | nil => exact ⟨tip 0, by simp⟩
    | cons e E => exact ⟨e.1, by simp [On]⟩
  obtain ⟨s, w, rfl, h⟩ := exists_trail hm hu
  obtain ⟨c, hc⟩ := exists_crossed h (hE.nodup_iff.2 (nodup_edges hI)) fun e he hee => by
    have := rank_lt e (hE.mem_iff.1 he)
    rw [hee] at this
    exact this.false
  replace hc : Crossed (edges I m occ) u w c := ⟨fun e he => hE.mem_iff.1 (hc.sub e he), hc.even,
    fun S hu e he => hc.enter S hu e (hE.mem_iff.2 he)⟩
  obtain ⟨hT, hM, hL⟩ := forall_edges.1 fun e (he : e ∈ edges I m occ) => he
  -- the trail ends at the tips or next to them
  have h₀ : (u.1 = 0 ∨ u.1 = 2) ∨ w.1 = 0 ∨ w.1 = 2 := by
    rcases hc.tail (hT (tip 0, tip 2) (by simp [tails])) (by simp) (at_tip (.inl rfl))
      (at_tip' (.inl rfl)) with (rfl | rfl) | rfl | rfl <;> simp
  have h₁ : (u.1 = 1 ∨ u.1 = 3) ∨ w.1 = 1 ∨ w.1 = 3 := by
    rcases hc.tail (hT (tip 1, tip 3) (by simp [tails])) (by simp) (at_tip (.inr rfl))
      (at_tip' (.inr rfl)) with (rfl | rfl) | rfl | rfl <;> simp
  have inner {v : Vert} (hv : 4 ≤ v.1) : v ≠ u ∧ v ≠ w :=
    ⟨fun h => by subst h; omega, fun h => by subst h; omega⟩
  -- the links are crossed
  have hvar (x : ℕ) (hx : x ∈ I) : ((5, (x, false), 0), var x) ∈ c :=
    (hc.link (inner (by simp)) (inner (by simp)) (hM x hx _ (by simp [stem, link])) (by simp)
      (by simp) at_stem at_stem').2
  have hlit (a : ℕ) (ha : a = 7 ∨ a = 8) (l : ℕ × Bool) (hl : l.1 ∈ I) (j : ℕ) (hj : j < m) :
      ((a, l, j), lit l j) ∈ c :=
    (hc.link (inner (by dsimp only; omega)) (inner (by dsimp only; omega)) ((hL l hl).2 j hj _ (by
      rcases ha with rfl | rfl <;> simp [bead, loops, link])) (by simp; omega) (by simp)
        (at_loops ha) (at_loops' ha)).1
  -- the trail takes one of the two routes of each variable, and it takes the whole route
  have choose (x : ℕ) (hx : x ∈ I) :
      (var x, lit (x, false) 0) ∈ c ↔ (var x, lit (x, true) 0) ∉ c :=
    hc.three (inner (v := var x) (by simp)) (by simp) (by simp [On]) at_var (hvar x hx)
  have step (l : ℕ × Bool) (hl : l.1 ∈ I) (j : ℕ) (hj : j < m) :
      prev l j ∈ c ↔ (lit l j, lit l (j + 1)) ∈ c :=
    hc.four (inner (v := lit l j) (by simp)) (by cases j <;> simp [prev])
      (by cases j <;> simp [On, prev]) (at_lit hj) (hlit 7 (.inl rfl) l hl j hj)
      (hlit 8 (.inr rfl) l hl j hj)
  have route (l : ℕ × Bool) (hl : l.1 ∈ I) (j : ℕ) (hj : j < m) :
      prev l j ∈ c ↔ (var l.1, lit l 0) ∈ c := by
    induction j with
    | zero => rfl
    | succ j ih => exact (step l hl j (by omega)).symm.trans (ih (by omega))
  refine ⟨fun x => decide ((var x, lit (x, true) 0) ∈ c), fun j hj => ?_⟩
  obtain ⟨l, hl, ho⟩ := hocc j hj
  have hn : ¬Near occ j u := fun hn => (inner (v := u) (by
    rcases hn with rfl | ⟨⟨h, -⟩, -⟩
    · simp
    · omega)).1 rfl
  obtain ⟨g, hg, hg'⟩ := hc.enter (Near occ j) hn ((9, l, j), clause j)
    ((hL l hl).2 j hj _ (by simp [bead, loops, link, target, ho])) (.inr (by simpa using ho))
    (.inl rfl)
  obtain ⟨l, hl, ho, h⟩ := at_clause hj g (hc.sub g hg) hg'
  have hr : (var l.1, lit l 0) ∈ c := by
    rcases h with rfl | rfl
    · exact (route l hl j hj).1 hg
    · exact (route l hl j hj).1 ((step l hl j hj).2 hg)
  refine ⟨l.1, hl, ?_⟩
  obtain ⟨x, _ | _⟩ := l
  · simpa [(choose x hl).1 hr] using ho
  · simpa [hr] using ho

/-! ### An ordering of the edges from an assignment -/

private theorem coe_flatMap {α β : Type} [DecidableEq α] {l : List α} (hl : l.Nodup)
    (f : α → List β) :
    ((l.flatMap f : List β) : Multiset β) = ∑ a ∈ l.toFinset, (f a : Multiset β) := by
  rw [List.sum_toFinset _ hl, ← Multiset.coe_bind]
  rfl

private theorem sum_lits {M : Type} [AddCommMonoid M] (a : ℕ → Bool) (f : ℕ × Bool → M) :
    ∑ l ∈ (lits I).toFinset, f l =
      ∑ x ∈ I.toFinset, f (x, a x) + ∑ x ∈ I.toFinset, f (x, !a x) := by
  rw [show (lits I).toFinset = I.toFinset ×ˢ Finset.univ by ext; simp [mem_lits],
    Finset.sum_product, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  cases a x <;> simp [add_comm]

private theorem trail_route (l : ℕ × Bool) (j : ℕ) : Trail (lit l 0)
    ((List.range j).map fun i => ((lit l i, lit l (i + 1)), lit l (i + 1))) (lit l j) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [List.range_succ, List.map_append]
    exact ih.append ⟨.inl rfl, .inr rfl, rfl⟩

-- From the hub to the variable of `l`, and back along the route of `l`.
private theorem tour_route (l : ℕ × Bool) : Tour (hub m)
    (stem m l.1 + (ends m l + ∑ j ∈ Finset.range m, {(lit l j, lit l (j + 1))}))
    fun v => v = var l.1 ∨ ∃ j ≤ m, v = lit l j := by
  refine ⟨[(((4, (l.1, false), 0), hub m), (4, (l.1, false), 0)),
    (((4, (l.1, false), 0), (5, (l.1, false), 0)), (5, (l.1, false), 0)),
    (((5, (l.1, false), 0), var l.1), var l.1), ((var l.1, lit l 0), lit l 0)] ++
    ((List.range m).map fun i => ((lit l i, lit l (i + 1)), lit l (i + 1))) ++
    [((lit l m, hub m), hub m)], ?_, ?_, ?_⟩
  · exact (Trail.append (v := lit l 0) (by simp [Trail, On]) (trail_route l m)).append
      (by simp [Trail, On])
  · have h : ((List.range m).map fun i => (lit l i, lit l (i + 1)) : Multiset (Vert × Vert)) =
        ∑ j ∈ Finset.range m, {(lit l j, lit l (j + 1))} := by
      induction m with
      | zero => rfl
      | succ m ih =>
        rw [List.range_succ, List.map_append, ← Multiset.coe_add, ih, Finset.sum_range_succ]
        rfl
    simp only [List.map_append, List.map_cons, List.map_nil, List.map_map, Function.comp_def,
      ← Multiset.coe_add, h, stem, link, ends, ← Multiset.cons_coe, ← Multiset.singleton_add,
      Multiset.coe_nil]
    abel
  · rintro v (rfl | ⟨_ | j, hj, rfl⟩)
    · simp
    · simp
    · simp
      omega

private theorem tour_loops (l : ℕ × Bool) (j : ℕ) (t : Vert) :
    Tour (lit l j) (loops l j t) (· = t) ∧ Tour t (loops l j t) (· = lit l j) := by
  refine ⟨⟨[(((7, l, j), lit l j), (7, l, j)), (((7, l, j), (9, l, j)), (9, l, j)),
    (((9, l, j), t), t), (((10, l, j), t), (10, l, j)), (((8, l, j), (10, l, j)), (8, l, j)),
    (((8, l, j), lit l j), lit l j)], ?_, ?_, ?_⟩, ⟨[(((9, l, j), t), (9, l, j)),
    (((7, l, j), (9, l, j)), (7, l, j)), (((7, l, j), lit l j), lit l j),
    (((8, l, j), lit l j), (8, l, j)), (((8, l, j), (10, l, j)), (10, l, j)),
    (((10, l, j), t), t)], ?_, ?_, ?_⟩⟩
  case refine_2 | refine_5 =>
    simp only [loops, link, List.map_cons, List.map_nil, List.cons_append, List.nil_append,
      ← Multiset.cons_coe, ← Multiset.singleton_add]
    abel
  all_goals simp [Trail, On]

private theorem chain_of_assignment (hI : I.Nodup) {a : ℕ → Bool}
    (ha : ∀ j < m, ∃ x ∈ I, occ (x, a x) j) :
    ∃ E : List (Vert × Vert), E.Perm (edges I m occ) ∧ E.IsChain Meet := by
  -- the routes of the true literals
  have h₀ : Tour (hub m) 0 (· = hub m) := ⟨[], rfl, rfl, fun v hv => .inl hv⟩
  have h₁ := h₀.sum I.toFinset fun x _ => ⟨hub m, rfl, tour_route (m := m) (x, a x)⟩
  -- the links of the true literals, then those of the false ones
  have h₂ := h₁.sum (I.toFinset ×ˢ Finset.range m) fun p hp => ⟨lit (p.1, a p.1) p.2, by
    simp only [Finset.mem_product, Finset.mem_range] at hp
    exact .inr ⟨p.1, hp.1, .inr ⟨p.2, hp.2.le, rfl⟩⟩,
    (tour_loops (p.1, a p.1) p.2 (target m occ (p.1, a p.1) p.2)).1⟩
  have h₃ := h₂.sum (I.toFinset ×ˢ Finset.range m) fun p hp =>
    ⟨target m occ (p.1, !a p.1) p.2, by
      simp only [Finset.mem_product, Finset.mem_range, List.mem_toFinset] at hp
      unfold target
      split
      · obtain ⟨x, hx, ho⟩ := ha p.2 hp.2
        exact .inr ⟨(x, p.2), by simp [hx, hp], by simp [ho]⟩
      · exact .inl (.inl rfl), (tour_loops (p.1, !a p.1) p.2 _).2⟩
  -- the routes of the false literals
  have h₄ := h₃.sum (I.toFinset ×ˢ Finset.range m)
    (B := fun p => {(lit (p.1, !a p.1) p.2, lit (p.1, !a p.1) (p.2 + 1))})
    fun p hp => ⟨lit (p.1, !a p.1) p.2, .inr ⟨p, hp, rfl⟩, Tour.touch (.inl rfl)⟩
  have h₅ := h₄.sum I.toFinset (B := fun x => {(var x, lit (x, !a x) 0)})
    fun x hx => ⟨var x, .inl (.inl (.inl (.inr ⟨x, hx, .inl rfl⟩))), Tour.touch (.inl rfl)⟩
  obtain ⟨s, hs, he, -⟩ := h₅.sum I.toFinset (B := fun x => {(lit (x, !a x) m, hub m)})
    fun x hx => ⟨hub m, .inl (.inl (.inl (.inl (.inl rfl)))), Tour.touch (.inr rfl)⟩
  have ht : Trail (tip 0) ([((tip 0, tip 2), tip 2), ((tip 2, hub m), hub m)] ++ s ++
      [((tip 3, hub m), tip 3), ((tip 1, tip 3), tip 1)]) (tip 1) :=
    (Trail.append (v := hub m) (by simp [Trail, On]) hs).append (by simp [Trail, On])
  refine ⟨_, Multiset.coe_eq_coe.1 ?_, ht.isChain⟩
  have hp : (lits I ×ˢ List.range m).toFinset = (lits I).toFinset ×ˢ Finset.range m := by
    ext ⟨l, j⟩
    simp
  simp only [List.map_append, he, edges, bead, ends, tails, ← Multiset.coe_add, coe_flatMap hI,
    coe_flatMap (nodup_lits hI), coe_flatMap ((nodup_lits hI).product List.nodup_range), hp,
    Finset.sum_product, sum_lits a, List.map_cons, List.map_nil, ← Multiset.cons_coe,
    ← Multiset.singleton_add, Multiset.coe_nil, Finset.sum_add_distrib, add_zero, zero_add]
  abel

end Graph

/-! ### The instance of a formula -/

-- The number of a vertex. All of them are below `code (14, (n, true), m)` if there are `m` clauses
-- and no variable is above `n`.
private def code (v : Vert) : ℕ :=
  Nat.pair v.1 (Nat.pair (Nat.pair v.2.1.1 v.2.1.2.toNat) v.2.2)

private theorem code_injective : Function.Injective code := by
  rintro ⟨a, ⟨x, b⟩, j⟩ ⟨a', ⟨x', b'⟩, j'⟩ h
  cases b <;> cases b' <;> simp_all [code, Nat.pair_eq_pair]

private theorem code_lt {v : Vert} {n m : ℕ} (h₁ : v.1 < 14) (h₂ : v.2.1.1 ≤ n) (h₃ : v.2.2 ≤ m) :
    code v < code (14, (n, true), m) := by
  have mono {a b c d : ℕ} (h : a ≤ c) (h' : b ≤ d) : Nat.pair a b ≤ Nat.pair c d :=
    (h.eq_or_lt.elim (· ▸ le_rfl) fun h => (Nat.pair_lt_pair_left b h).le).trans
      (h'.eq_or_lt.elim (· ▸ le_rfl) fun h => (Nat.pair_lt_pair_right c h).le)
  exact (Nat.pair_lt_pair_left _ h₁).trans_le (mono le_rfl (mono (mono h₂ (Bool.toNat_le _)) h₃))

-- The variables of a formula, without repetitions.
private def vars (φ : CNF) : List ℕ := (φ.flatten.map Prod.fst).dedup

-- The literal `l` is in the clause with the index `j`.
private abbrev occurs (φ : CNF) (l : ℕ × Bool) (j : ℕ) : Prop := l ∈ φ.getD j []

private def graph (φ : CNF) : List (Vert × Vert) := edges (vars φ) φ.length (occurs φ)

-- The graph of a formula, with its vertices numbered by `code`. This preserves the answer when the
-- formula is well-formed.
private def toInstance (i : MonotoneThreeSatInstance) : HamiltonianPathUndirectedInstance :=
  (code (14, (i.1, true), i.2.length), (graph i.2).map fun e => (code e.1, code e.2))

private theorem mem_vars {φ : CNF} {x : ℕ} : x ∈ vars φ ↔ ∃ l ∈ φ.flatten, l.1 = x :=
  List.mem_dedup.trans List.mem_map

private theorem nodup_vars (φ : CNF) : (vars φ).Nodup := List.nodup_dedup _

section Correct

variable {i : MonotoneThreeSatInstance} (hw : MonotoneThreeSat.WellFormed i)

include hw

private theorem toInstance_wellFormed : WellFormed (toInstance i) := by
  have hv : ∀ x ∈ vars i.2, x ≤ i.1 := fun x hx => by
    obtain ⟨l, hl, rfl⟩ := mem_vars.1 hx
    obtain ⟨c, hc, hl⟩ := List.mem_flatten.1 hl
    exact ((hw c hc).2.1 l hl).le
  have hlt : ∀ e ∈ graph i.2, code e.1 < code (14, (i.1, true), i.2.length) ∧
      code e.2 < code (14, (i.1, true), i.2.length) := by
    refine forall_edges.2 ⟨?_, fun x hx => ?_, fun l hl => ⟨?_, fun j hj => ?_⟩⟩
    · simp [tails, code_lt]
    · simp [stem, link, code_lt, hv x hx]
    · simp [ends, code_lt, hv _ hl]
    · simp only [bead, loops, link, target]
      split <;> simp [code_lt, hv _ hl, hj.le, Nat.succ_le_of_lt hj]
  refine ⟨Nat.zero_lt_of_lt (code_lt (v := tip 0) (by simp) (by simp) (by simp)),
    (nodup_edges (nodup_vars _)).map (code_injective.prodMap code_injective), fun e he => ?_⟩
  obtain ⟨e, he', rfl⟩ := List.mem_map.1 he
  have hr := rank_lt e he'
  refine ⟨(hlt e he').1, (hlt e he').2, fun h => ?_, fun h => ?_⟩
  · rw [code_injective h] at hr
    exact hr.false
  · obtain ⟨f, hf, h⟩ := List.mem_map.1 h
    have hr' := rank_lt f hf
    rw [code_injective (Prod.ext_iff.1 h).1, code_injective (Prod.ext_iff.1 h).2] at hr'
    exact hr.asymm hr'

private theorem toInstance_feasible_iff :
    HamiltonianPathUndirectedFeasible (toLineGraphInstance (toInstance i)) ↔
      MonotoneThreeSat.MonotoneThreeSatFeasible i := by
  have hm (e f : Vert × Vert) :
      ShareEndpoint (code e.1, code e.2) (code f.1, code f.2) ↔ Meet e f := by
    simp only [ShareEndpoint, code_injective.eq_iff, Meet, On]
    constructor
    · rintro (h | h | h | h)
      exacts [⟨_, .inl rfl, .inl h⟩, ⟨_, .inl rfl, .inr h⟩, ⟨_, .inr rfl, .inl h⟩,
        ⟨_, .inr rfl, .inr h⟩]
    · rintro ⟨v, rfl | rfl, h | h⟩ <;> simp [h]
  have hg {j : ℕ} (hj : j < i.2.length) {l : ℕ × Bool} : occurs i.2 l j ↔ l ∈ i.2[j] := by
    rw [occurs, List.getD_eq_getElem _ _ hj]
  rw [feasible_iff, toInstance]
  constructor
  · rintro ⟨l, hl, hc⟩
    obtain ⟨l, rfl⟩ : l ∈ Set.range (List.map fun e : Vert × Vert => (code e.1, code e.2)) := by
      rw [Set.range_list_map]
      intro e he
      obtain ⟨f, -, rfl⟩ := List.mem_map.1 (hl.subset he)
      exact ⟨f, rfl⟩
    rw [List.isChain_map] at hc
    obtain ⟨a, ha⟩ := assignment_of_chain (I := vars i.2) (occ := occurs i.2) (nodup_vars _)
      (fun j hj => by
        have h3 := (hw _ (List.getElem_mem hj)).1
        obtain ⟨l, hl⟩ := List.exists_mem_of_length_pos (by omega : 0 < i.2[j].length)
        exact ⟨l, mem_vars.2 ⟨l, List.mem_flatten.2 ⟨_, List.getElem_mem hj, hl⟩, rfl⟩,
          (hg hj).2 hl⟩)
      ((List.map_perm_map_iff (code_injective.prodMap code_injective)).1 hl)
      (hc.imp fun e f => (hm e f).1)
    refine ⟨(List.range i.1).map a, by simp, fun c hc => ?_⟩
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hc
    obtain ⟨x, -, ho⟩ := ha j hj
    rw [hg hj] at ho
    have hx : x < i.1 := (hw _ hc).2.1 _ ho
    exact ⟨(x, a x), ho, by simp [hx]⟩
  · rintro ⟨a, -, ha⟩
    obtain ⟨E, hE, hc⟩ := chain_of_assignment (I := vars i.2) (occ := occurs i.2) (nodup_vars _)
      (a := fun x => a.getD x false) fun j hj => by
        obtain ⟨l, hl, h⟩ := ha _ (List.getElem_mem hj)
        exact ⟨l.1, mem_vars.2 ⟨l, List.mem_flatten.2 ⟨_, List.getElem_mem hj, hl⟩, rfl⟩,
          (hg hj).2 ((Prod.ext rfl h : (l.1, a.getD l.1 false) = l) ▸ hl)⟩
    exact ⟨_, hE.map _, (List.isChain_map _).2 (hc.imp fun e f => (hm e f).2)⟩

end Correct

/-! ### The reduction is polynomial-time -/

section Machine

open PolyRaw

private theorem polyCode : PolyRaw code := by
  have hb : PolyRaw fun v : Vert => v.2.1.2.toNat :=
    (ite (snd.comp (fst.comp snd)) (const 1) (const 0)).congr fun v => by cases v.2.1.2 <;> rfl
  exact natPair fst (natPair (natPair (snd.comp (fst.comp fst)) hb) (snd.comp snd))

private theorem polyVars : PolyRaw vars :=
  dedup_comp (listMap (f := fun _ => Prod.fst) flatten (snd.comp fst))

-- The bead of `l` at a clause `c.1` with the index `c.2`.
private def beadAt (m : ℕ) (l : ℕ × Bool) (c : CNFClause × ℕ) : List (Vert × Vert) :=
  (lit l c.2, lit l (c.2 + 1)) :: loops l c.2 (if l ∈ c.1 then clause c.2 else hub m)

private theorem graph_eq (φ : CNF) : graph φ =
    tails φ.length ++ (vars φ).flatMap (stem φ.length) ++
      (lits (vars φ)).flatMap (ends φ.length) ++
        (lits (vars φ)).flatMap fun l => φ.zipIdx.flatMap (beadAt φ.length l) := by
  have hz : φ.zipIdx = (List.range φ.length).map fun j => (φ.getD j [], j) :=
    List.ext_getElem (by simp) fun j h _ => by
      have : j < φ.length := by simpa using h
      simp [this]
  rw [hz, graph, edges, show lits (vars φ) ×ˢ List.range φ.length = (lits (vars φ)).flatMap fun l =>
    (List.range φ.length).map (Prod.mk l) from rfl, List.flatMap_assoc]
  simp only [List.flatMap_map]
  rfl

private theorem polyGraph : PolyRaw graph := by
  have hv {α : Type} [BitstringEncoding α] (a : ℕ) {f : α → ℕ × Bool} {g : α → ℕ}
      (hf : PolyRaw f) (hg : PolyRaw g) : PolyRaw fun x => ((a, f x, g x) : Vert) :=
    pair (const a) (pair hf hg)
  have hm : PolyRaw fun φ : CNF => φ.length := PolyRaw.length
  have hh : PolyRaw fun φ : CNF => hub φ.length := hv 13 (const _) hm
  have hl : PolyRaw fun φ : CNF => lits (vars φ) :=
    listFlatMap (f := fun _ x => [(x, false), (x, true)]) polyVars
      (cons (pair snd (const false)) (singleton (pair snd (const true))))
  have h₁ : PolyRaw fun φ : CNF => tails φ.length :=
    cons (const _) (cons (pair (const _) hh) (cons (const _) (singleton (pair (const _) hh))))
  have h₂ : PolyRaw fun φ : CNF => (vars φ).flatMap (stem φ.length) := by
    have hx {a : ℕ} : PolyRaw fun q : CNF × ℕ => ((a, (q.2, false), 0) : Vert) :=
      hv a (pair snd (const false)) (const 0)
    exact listFlatMap (f := fun φ : CNF => stem φ.length) polyVars
      (cons (pair hx (fst.comp hh)) (cons (pair hx hx) (singleton (pair hx hx))))
  have h₃ : PolyRaw fun φ : CNF => (lits (vars φ)).flatMap (ends φ.length) :=
    listFlatMap (f := fun φ : CNF => ends φ.length) hl
      (cons (pair (hv 6 (pair (snd.comp fst) (const false)) (const 0)) (hv 12 snd (const 0)))
        (singleton (pair (hv 12 snd (fst.comp hm)) (fst.comp hh))))
  have hb : PolyRaw fun q : (CNF × (ℕ × Bool)) × (CNFClause × ℕ) =>
      beadAt q.1.1.length q.1.2 q.2 := by
    have hx {a : ℕ} : PolyRaw fun q : (CNF × (ℕ × Bool)) × (CNFClause × ℕ) =>
        ((a, q.1.2, q.2.2) : Vert) := hv a (fst.comp snd) (snd.comp snd)
    have ht := ite (decide_mem (f := fun q : (CNF × (ℕ × Bool)) × (CNFClause × ℕ) => q.1.2)
      (fst.comp snd) (snd.comp fst)) (hv 11 (const (0, false)) (snd.comp snd))
      (fst.comp (fst.comp hh))
    simp only [decide_eq_true_eq] at ht
    exact cons (pair hx (hv 12 (fst.comp snd) ((snd.comp snd).comp succ))) (cons (pair hx hx)
      (cons (pair hx hx) (cons (pair hx ht) (cons (pair hx hx) (cons (pair hx hx)
        (singleton (pair hx ht)))))))
  have h₄ : PolyRaw fun φ : CNF =>
      (lits (vars φ)).flatMap fun l => φ.zipIdx.flatMap (beadAt φ.length l) :=
    listFlatMap (f := fun (φ : CNF) l => φ.zipIdx.flatMap (beadAt φ.length l)) hl
      (listFlatMapIdx (h := fun q : CNF × (ℕ × Bool) => q.1)
        (f := fun q => beadAt q.1.length q.2) fst hb)
  exact (append (append (append h₁ h₂) h₃) h₄).congr fun φ => (graph_eq φ).symm

private theorem polyToInstance : PolyRaw toInstance := by
  have hc : PolyRaw fun i : MonotoneThreeSatInstance => code (14, (i.1, true), i.2.length) :=
    (pair (const 14) (pair (pair fst (const true)) (snd.comp PolyRaw.length))).comp polyCode
  have h₁ : PolyRaw fun q : MonotoneThreeSatInstance × (Vert × Vert) => q.2.1 := snd.comp fst
  have h₂ : PolyRaw fun q : MonotoneThreeSatInstance × (Vert × Vert) => q.2.2 := snd.comp snd
  exact pair hc (listMap (h := fun i : MonotoneThreeSatInstance => graph i.2)
    (f := fun _ e => (code e.1, code e.2)) (snd.comp polyGraph)
      (pair (h₁.comp polyCode) (h₂.comp polyCode)))

end Machine

/-- **SAT reduces to HAMILTONIAN PATH IN LINE GRAPHS.** The reduction is polynomial-time and
preserves the decision on every bit string.

For the underlying NP-hardness result: Bertossi (1981). -/
public theorem satDec_polyManyOneRed_lineGraphHamiltonianPath :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec lineGraphHamiltonianPathDec := by
  have hc : PolyCanonical MonotoneThreeSatInstance :=
    polyCanonical_prod polyCanonical_nat (polyCanonical_list (polyCanonical_list
      (polyCanonical_prod polyCanonical_nat polyCanonical_bool)))
  have hd : FrameLoop.PolyDecodable MonotoneThreeSatInstance :=
    FrameLoop.polyDecodable_prod FrameLoop.polyDecodable_nat (FrameLoop.polyDecodable_list
      (FrameLoop.polyDecodable_list (FrameLoop.polyDecodable_prod FrameLoop.polyDecodable_nat
        FrameLoop.polyDecodable_bool)))
  obtain ⟨f, hf, hs, hw⟩ := MonotoneThreeSat.exists_sat3Dec_reduction_wellFormed
  refine Cslib.Complexity.Karp.satDec_polyManyOneRed_sat3Dec.trans
    ⟨fun x => bitEncode ((bitDecode (α := MonotoneThreeSatInstance) (f x)).elim (0, []) toInstance),
      (hf.comp (PolyRaw.decodeElim hc hd polyToInstance (0, []))).comp
        MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyEncode, fun x => ?_⟩
  rw [hs x]
  unfold MonotoneThreeSat.monotoneThreeSatDec lineGraphHamiltonianPathDec
  rw [bitDecode_bitEncode]
  cases hx : bitDecode (α := MonotoneThreeSatInstance) (f x) with
  | none => simp [show ¬WellFormed (0, []) from fun h => h.1.false]
  | some i =>
    have hi := hw x i hx
    exact decide_eq_decide.2 (and_congr (iff_of_true hi (toInstance_wellFormed hi))
      (toInstance_feasible_iff hi).symm)

end MetaMathlibExt.Complexity.NPComplete.LineGraphHamiltonianPath
