/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.GridGraphHamiltonianCircuitDecision
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph
import Mathlib.Tactic
import MathlibExt.GraphTheory.HamiltonCyclePacking.Basic

/-!
# Tours of grid graphs

A Hamiltonian circuit of a grid graph uses two edges at every point, and the used edges join all
points. Conversely, a choice of edges with these two properties, here called a tour, is a
Hamiltonian circuit. This module proves both directions for points with positive coordinates
(`exists_tour` and `feasible_of_tour`); a tour says for every point whether the edges to the right
of it and below it are used.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.GridGraphHamiltonianCircuit

open SimpleGraph
open MathlibExt.GraphTheory.HamiltonCyclePacking (isHamiltonian_of_connected)
open MetaMathlibExt.Complexity.NPComplete.HamiltonianCycleUndirected
  (HamiltonianCycleUndirectedFeasible Graph)

/-- The condition on the used edges at one position of a grid. Here `p` says whether the position
is a point and `q` whether the position below it is one, and `l`, `u`, `r` and `d` say whether the
edges to the left, above, to the right and below are used. At a point exactly two of them are used,
the one below only if there is a point below; elsewhere none is used. -/
def okCell (p q l u r d : Bool) : Bool :=
  bif p then (l.toNat + u.toNat + r.toNat + d.toNat == 2) && (q || !d) else !(l || u || r || d)

/-- A tour of a set `P` of positions `(r, c)`, where `r` is the row and `c` the column: `R r c` says
whether the edge from `(r, c)` to `(r, c + 1)` is used, and `D r c` whether the edge from `(r, c)`
to `(r + 1, c)` is. The used edges satisfy `okCell` at every position, and they join all points:
a set `A` that contains both or none of the ends of every used edge contains all points or none.
Row `0` and column `0`, where `r - 1` and `c - 1` are `0`, are meant to be without points. -/
structure Tour (P R D : ℕ → ℕ → Bool) : Prop where
  cell (r c : ℕ) :
    okCell (P r c) (P (r + 1) c) (R r (c - 1)) (D (r - 1) c) (R r c) (D r c) = true
  joined (A : ℕ → ℕ → Prop) (hR : ∀ r c, R r c = true → (A r c ↔ A r (c + 1)))
    (hD : ∀ r c, D r c = true → (A r c ↔ A (r + 1) c)) (r c r' c' : ℕ) (h : P r c = true)
    (h' : P r' c' = true) : A r c ↔ A r' c'

/- The position in row `p.1` and column `p.2` as an entry of an instance: a coordinate `a` is
written as the pair `(a, 0)`, which stands for the integer `a - 0`. -/
def enc (p : ℕ × ℕ) : (ℕ × ℕ) × (ℕ × ℕ) := ((p.1, 0), (p.2, 0))

variable {l : List (ℕ × ℕ)}

/- The point of the vertex `v`: the entry of the list `l` at the place `v`. -/
def pt (v : Fin (l.map enc).length) : ℕ × ℕ := l[v.1]'(by simpa using v.2)

/- The point of a vertex of the grid graph on the points `l` is one of the points `l`. -/
theorem pt_mem (v : Fin (l.map enc).length) : pt v ∈ l := List.getElem_mem _

/- Each of the points `l` is the point of some vertex of the grid graph on them. -/
theorem exists_pt {p : ℕ × ℕ} (h : p ∈ l) : ∃ v : Fin (l.map enc).length, pt v = p := by
  obtain ⟨n, hn, rfl⟩ := List.getElem_of_mem h
  exact ⟨⟨n, by simpa using hn⟩, rfl⟩

/- If `l` has no repetition, different vertices of its grid graph have different points. -/
theorem pt_injective (hl : l.Nodup) : Function.Injective (pt (l := l)) := fun _ _ h =>
  Fin.ext ((List.Nodup.getElem_inj_iff hl).mp h)

/- The position `q` is directly to the right of `p` or directly below it. -/
def Near (p q : ℕ × ℕ) : Prop := q = (p.1, p.2 + 1) ∨ q = (p.1 + 1, p.2)

private theorem mem_gridEdges {u v : Fin (l.map enc).length} :
    (u.1, v.1) ∈ gridEdges (l.map enc) ↔ u < v ∧ (Near (pt u) (pt v) ∨ Near (pt v) (pt u)) := by
  have hu : u.1 < l.length := by simpa using u.2
  have hv : v.1 < l.length := by simpa using v.2
  simp only [gridEdges, List.mem_flatMap, List.mem_range, List.mem_map, List.mem_filter,
    decide_eq_true_eq, Prod.mk.injEq, exists_eq_right_right, List.length_map]
  constructor
  · rintro ⟨-, -, hlt, h⟩
    refine ⟨hlt, ?_⟩
    rw [List.getD_eq_getElem _ _ u.2, List.getD_eq_getElem _ _ v.2] at h
    simp only [StatMech.Lattice.hypercubicLattice_adj, Fin.sum_univ_two, List.getElem_map, site,
      enc] at h
    simp only [Near, pt, Prod.ext_iff]
    simp at h
    omega
  · rintro ⟨hlt, h⟩
    refine ⟨hu, hv, hlt, ?_⟩
    rw [List.getD_eq_getElem _ _ u.2, List.getD_eq_getElem _ _ v.2]
    simp only [StatMech.Lattice.hypercubicLattice_adj, Fin.sum_univ_two, List.getElem_map, site,
      enc]
    simp only [Near, pt, Prod.ext_iff] at h
    simp
    omega

/- Two vertices are adjacent exactly when their points are `Near` each other, in either order. -/
theorem adj_iff {u v : Fin (l.map enc).length} :
    (Graph ((l.map enc).length, gridEdges (l.map enc))).Adj u v ↔
      Near (pt u) (pt v) ∨ Near (pt v) (pt u) := by
  change (SimpleGraph.fromRel _).Adj u v ↔ _
  rw [SimpleGraph.fromRel_adj]
  simp only [mem_gridEdges]
  constructor
  · rintro ⟨-, ⟨-, h⟩ | ⟨-, h⟩⟩
    · exact h
    · exact h.symm
  · intro h
    have hne : u ≠ v := by
      rintro rfl
      simp [Near, Prod.ext_iff] at h
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact ⟨hne, .inl ⟨hlt, h⟩⟩
    · exact ⟨hne, .inr ⟨hlt, h.symm⟩⟩

/- The positions `p` and `q` are the two ends of a used edge. -/
def Linked (R D : ℕ → ℕ → Bool) (p q : ℕ × ℕ) : Prop :=
  (R p.1 p.2 = true ∧ q = (p.1, p.2 + 1)) ∨ (D p.1 p.2 = true ∧ q = (p.1 + 1, p.2)) ∨
    (R q.1 q.2 = true ∧ p = (q.1, q.2 + 1)) ∨ (D q.1 q.2 = true ∧ p = (q.1 + 1, q.2))

variable {R D : ℕ → ℕ → Bool} {H : SimpleGraph (Fin (l.map enc).length)}

private theorem ncard_neighborSet (hl : l.Nodup) (hH : ∀ u v, H.Adj u v ↔ Linked R D (pt u) (pt v))
    (hR : ∀ r c, R r c = true → (r, c) ∈ l ∧ (r, c + 1) ∈ l)
    (hD : ∀ r c, D r c = true → (r, c) ∈ l ∧ (r + 1, c) ∈ l)
    {v : Fin (l.map enc).length} {r c : ℕ} (hv : pt v = (r + 1, c + 1)) :
    (H.neighborSet v).ncard = (R (r + 1) c).toNat + (D r (c + 1)).toNat +
      (R (r + 1) (c + 1)).toNat + (D (r + 1) (c + 1)).toNat := by
  classical
  have e : pt '' H.neighborSet v =
      ↑(({(r + 1, c), (r, c + 1), (r + 1, c + 2), (r + 2, c + 1)} : Finset (ℕ × ℕ)).filter
        fun q => Linked R D (r + 1, c + 1) q) := by
    ext q
    simp only [Set.mem_image, mem_neighborSet, hH, hv, Finset.coe_filter, Finset.mem_insert,
      Finset.mem_singleton, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨u, hu, rfl⟩
      refine ⟨?_, hu⟩
      rcases hu with ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ <;> simp only [Prod.ext_iff] at h ⊢ <;> omega
    · rintro ⟨-, h⟩
      have hq : q ∈ l := by
        rcases h with ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, -⟩ | ⟨h, -⟩
        exacts [(hR _ _ h).2, (hD _ _ h).2, (hR _ _ h).1, (hD _ _ h).1]
      obtain ⟨u, rfl⟩ := exists_pt hq
      exact ⟨u, h, rfl⟩
  have h₁ : Linked R D (r + 1, c + 1) (r + 1, c) ↔ R (r + 1) c = true := by
    simp [Linked, Prod.ext_iff]; omega
  have h₂ : Linked R D (r + 1, c + 1) (r, c + 1) ↔ D r (c + 1) = true := by
    simp [Linked, Prod.ext_iff]; omega
  have h₃ : Linked R D (r + 1, c + 1) (r + 1, c + 2) ↔ R (r + 1) (c + 1) = true := by
    simp [Linked, Prod.ext_iff]
  have h₄ : Linked R D (r + 1, c + 1) (r + 2, c + 1) ↔ D (r + 1) (c + 1) = true := by
    simp [Linked, Prod.ext_iff]
  rw [← Set.ncard_image_of_injective _ (pt_injective hl), e, Set.ncard_coe_finset,
    Finset.card_filter, Finset.sum_insert (by simp), Finset.sum_insert (by simp),
    Finset.sum_insert (by simp), Finset.sum_singleton]
  simp only [h₁, h₂, h₃, h₄, Bool.toNat, Bool.cond_eq_ite]
  omega

private theorem walk_closed {V : Type*} {G : SimpleGraph V} {B : V → Prop} {a b : V}
    (w : G.Walk a b) (h : ∀ u v, w.toSubgraph.Adj u v → (B u ↔ B v)) :
    ∀ x ∈ w.support, (B a ↔ B x) := by
  induction w with
  | nil => intro x hx; rw [Walk.support_nil, List.mem_singleton] at hx; rw [hx]
  | cons hadj q ih =>
    intro x hx
    rw [Walk.support_cons, List.mem_cons] at hx
    rcases hx with rfl | hx
    · rfl
    · refine (h _ _ (by simp [Walk.toSubgraph])).trans (ih (fun u v huv => h u v ?_) x hx)
      simp [Walk.toSubgraph, huv]

variable {P : ℕ → ℕ → Bool}

/-- **From a Hamiltonian circuit to a tour.** If the grid graph on a list `l` of distinct points
with positive coordinates has a Hamiltonian circuit, then the set `P` of these points has a tour. -/
theorem exists_tour (hl : l.Nodup) (hP : ∀ r c, P r c = true ↔ (r, c) ∈ l)
    (h₀ : ∀ c, P 0 c = false) (h₀' : ∀ r, P r 0 = false)
    (h : HamiltonianCycleUndirectedFeasible ((l.map enc).length, gridEdges (l.map enc))) :
    ∃ R D, Tour P R D := by
  classical
  obtain ⟨h3, hG⟩ := h
  obtain ⟨a, p, hp⟩ := hG (by simp at h3 ⊢; omega)
  let H := p.toSubgraph.spanningCoe
  let R := fun r c => decide (∃ u v, pt u = (r, c) ∧ pt v = (r, c + 1) ∧ H.Adj u v)
  let D := fun r c => decide (∃ u v, pt u = (r, c) ∧ pt v = (r + 1, c) ∧ H.Adj u v)
  have hR (r c : ℕ) (h : R r c = true) : (r, c) ∈ l ∧ (r, c + 1) ∈ l := by
    obtain ⟨u, v, hu, hv, -⟩ := of_decide_eq_true h
    exact ⟨hu ▸ pt_mem u, hv ▸ pt_mem v⟩
  have hD (r c : ℕ) (h : D r c = true) : (r, c) ∈ l ∧ (r + 1, c) ∈ l := by
    obtain ⟨u, v, hu, hv, -⟩ := of_decide_eq_true h
    exact ⟨hu ▸ pt_mem u, hv ▸ pt_mem v⟩
  have hH (u v) : H.Adj u v ↔ Linked R D (pt u) (pt v) := by
    constructor
    · intro h
      have hr (u v) (h : H.Adj u v) (e : pt v = ((pt u).1, (pt u).2 + 1)) :
          R (pt u).1 (pt u).2 = true := decide_eq_true ⟨u, v, rfl, e, h⟩
      have hd (u v) (h : H.Adj u v) (e : pt v = ((pt u).1 + 1, (pt u).2)) :
          D (pt u).1 (pt u).2 = true := decide_eq_true ⟨u, v, rfl, e, h⟩
      rcases adj_iff.mp (p.toSubgraph.adj_sub h) with (e | e) | (e | e)
      · exact .inl ⟨hr u v h e, e⟩
      · exact .inr (.inl ⟨hd u v h e, e⟩)
      · exact .inr (.inr (.inl ⟨hr v u h.symm e, e⟩))
      · exact .inr (.inr (.inr ⟨hd v u h.symm e, e⟩))
    · have inj := pt_injective hl
      rintro (⟨h', e⟩ | ⟨h', e⟩ | ⟨h', e⟩ | ⟨h', e⟩) <;>
        obtain ⟨u', v', hu, hv, h⟩ := of_decide_eq_true h' <;>
        rw [← e] at hv <;> obtain rfl := inj hu <;> obtain rfl := inj hv
      exacts [h, h, h.symm, h.symm]
  refine ⟨R, D, fun r c => ?_, fun A hA hA' r c r' c' h h' => ?_⟩
  · cases hc : P r c with
    | false =>
      have hr' (h : R r (c - 1) = true) : False := by
        cases c with
        | zero => simpa [h₀'] using (hP _ _).mpr (hR _ _ h).1
        | succ c => simpa [hc] using (hP _ _).mpr (hR _ _ h).2
      have hd' (h : D (r - 1) c = true) : False := by
        cases r with
        | zero => simpa [h₀] using (hP _ _).mpr (hD _ _ h).1
        | succ r => simpa [hc] using (hP _ _).mpr (hD _ _ h).2
      have hr (h : R r c = true) : False := by simp [(hP _ _).mpr (hR _ _ h).1] at hc
      have hd (h : D r c = true) : False := by simp [(hP _ _).mpr (hD _ _ h).1] at hc
      simp only [Bool.eq_false_iff.mpr hr', Bool.eq_false_iff.mpr hd', Bool.eq_false_iff.mpr hr,
        Bool.eq_false_iff.mpr hd]
      rfl
    | true =>
      cases r with
      | zero => simp [h₀] at hc
      | succ r =>
        cases c with
        | zero => simp [h₀'] at hc
        | succ c =>
          obtain ⟨v, hv⟩ := exists_pt ((hP _ _).mp hc)
          have e : (H.neighborSet v).ncard = 2 :=
            hp.isCycle.ncard_neighborSet_toSubgraph_eq_two (hp.mem_support v)
          rw [ncard_neighborSet hl hH hR hD hv] at e
          simp only [okCell, Bool.cond_true, Bool.and_eq_true, beq_iff_eq, Nat.add_sub_cancel]
          refine ⟨e, ?_⟩
          cases hd : D (r + 1) (c + 1) with
          | false => simp
          | true => simp [(hP _ _).mpr (hD _ _ hd).2]
  · obtain ⟨u, hu⟩ := exists_pt ((hP _ _).mp h)
    obtain ⟨v, hv⟩ := exists_pt ((hP _ _).mp h')
    have key := walk_closed (B := fun v => A (pt v).1 (pt v).2) p (fun u v huv => by
      rcases (hH u v).mp huv with ⟨h, e⟩ | ⟨h, e⟩ | ⟨h, e⟩ | ⟨h, e⟩
      · rw [e]; exact hA _ _ h
      · rw [e]; exact hA' _ _ h
      · rw [e]; exact (hA _ _ h).symm
      · rw [e]; exact (hA' _ _ h).symm)
    have k₁ := key u (hp.mem_support u)
    have k₂ := key v (hp.mem_support v)
    simp only [hu, hv] at k₁ k₂
    exact k₁.symm.trans k₂

/-- **From a tour to a Hamiltonian circuit.** If the set `P` of the points of a nonempty list `l` of
distinct points with positive coordinates has a tour, then the grid graph on `l` has a Hamiltonian
circuit. -/
theorem feasible_of_tour {R D : ℕ → ℕ → Bool} (hl : l.Nodup)
    (hP : ∀ r c, P r c = true ↔ (r, c) ∈ l) (h₀ : ∀ c, P 0 c = false) (h₀' : ∀ r, P r 0 = false)
    (hne : l ≠ []) (h : Tour P R D) :
    HamiltonianCycleUndirectedFeasible ((l.map enc).length, gridEdges (l.map enc)) := by
  classical
  have mem {r c : ℕ} (hu : R r (c - 1) || D (r - 1) c || R r c || D r c) : (r, c) ∈ l := by
    by_contra hm
    have hc := h.cell r c
    rw [Bool.eq_false_iff.mpr fun e => hm ((hP r c).mp e), okCell, Bool.cond_false, hu] at hc
    cases hc
  have hR (r c : ℕ) (hr : R r c = true) : (r, c) ∈ l ∧ (r, c + 1) ∈ l :=
    ⟨mem (by simp [hr]), mem (by simp [hr])⟩
  have hD (r c : ℕ) (hd : D r c = true) : (r, c) ∈ l ∧ (r + 1, c) ∈ l :=
    ⟨mem (by simp [hd]), mem (by simp [hd])⟩
  let H : SimpleGraph (Fin (l.map enc).length) :=
    { Adj := fun u v => Linked R D (pt u) (pt v)
      symm := ⟨fun u v h => by
        rcases h with h | h | h | h
        exacts [.inr (.inr (.inl h)), .inr (.inr (.inr h)), .inl h, .inr (.inl h)]⟩
      loopless := ⟨fun u h => by simp [Linked, Prod.ext_iff] at h⟩ }
  have hH (u v) : H.Adj u v ↔ Linked R D (pt u) (pt v) := Iff.rfl
  have hle : H ≤ Graph ((l.map enc).length, gridEdges (l.map enc)) := by
    intro u v h
    rw [adj_iff]
    rcases h with ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩
    exacts [.inl (.inl h), .inl (.inr h), .inr (.inl h), .inr (.inr h)]
  have h2 (v) : (H.neighborSet v).ncard = 2 := by
    obtain ⟨r, c, hv⟩ : ∃ r c, pt v = (r + 1, c + 1) := by
      have hm : P (pt v).1 (pt v).2 = true := (hP _ _).mpr (pt_mem v)
      rcases e : pt v with ⟨_ | r, _ | c⟩ <;> simp_all
    have hc : P (r + 1) (c + 1) = true := (hP _ _).mpr (hv ▸ pt_mem v)
    have := h.cell (r + 1) (c + 1)
    rw [ncard_neighborSet hl hH hR hD hv]
    simp only [okCell, hc, Bool.cond_true, Bool.and_eq_true, beq_iff_eq, Nat.add_sub_cancel] at this
    exact this.1
  obtain ⟨p₀, hp₀⟩ := List.exists_mem_of_ne_nil l hne
  obtain ⟨v₀, -⟩ := exists_pt hp₀
  have reach (v) : H.Reachable v₀ v := by
    have step {p q : ℕ × ℕ} (hp : p ∈ l) (hq : q ∈ l) (h : Linked R D p q) :
        (∃ w, pt w = p ∧ H.Reachable v₀ w) ↔ ∃ w, pt w = q ∧ H.Reachable v₀ w := by
      obtain ⟨a, rfl⟩ := exists_pt hp
      obtain ⟨b, rfl⟩ := exists_pt hq
      have hab : H.Adj a b := h
      simp only [(pt_injective hl).eq_iff, exists_eq_left]
      exact ⟨fun h => h.trans hab.reachable, fun h => h.trans hab.symm.reachable⟩
    obtain ⟨w, hw, h⟩ := (h.joined (fun r c => ∃ w, pt w = (r, c) ∧ H.Reachable v₀ w)
      (fun r c hr => step (hR r c hr).1 (hR r c hr).2 (.inl ⟨hr, rfl⟩))
      (fun r c hd => step (hD r c hd).1 (hD r c hd).2 (.inr (.inl ⟨hd, rfl⟩)))
      _ _ _ _ ((hP _ _).mpr (pt_mem v₀)) ((hP _ _).mpr (pt_mem v))).mp ⟨v₀, rfl, .refl _⟩
    exact pt_injective hl hw ▸ h
  have : Nonempty (Fin (l.map enc).length) := ⟨v₀⟩
  have hc : H.Connected := ⟨fun u v => (reach u).symm.trans (reach v)⟩
  refine ⟨?_, (isHamiltonian_of_connected hc h2).mono hle⟩
  have h3 := H.degree_lt_card_verts v₀
  rwa [← H.ncard_neighborSet, h2, Fintype.card_fin] at h3

end MetaMathlibExt.Complexity.NPComplete.GridGraphHamiltonianCircuit
