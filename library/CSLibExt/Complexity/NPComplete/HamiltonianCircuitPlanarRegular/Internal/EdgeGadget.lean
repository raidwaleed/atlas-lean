/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.HamiltonianCircuitPlanarRegular.Internal.ThreeOrders
import Mathlib.Basic.Finite.Sigma
import Mathlib.Basic.Finite.Sum
import Mathlib.Order.Prod.Lex.Basic

/-!
# Gadgets on the edges of a graph

Let `s e` and `t e` be the ends of an edge `e` of a graph, for every `e` in some family of edges.
`addGadgets` puts a gadget `D e` on each of these edges. Its vertices are `0, …, n - 1`, where `n`
is its size. They carry a graph of their own (`Gadget.adj`), and some of them are joined to `s e`
(`Gadget.left`) or to `t e` (`Gadget.right`).

If the old graph has three vertex orders and every gadget has three vertex orders that fit its edge
(`Gadget.IsOrdered`), then the new graph is planar (`isPlanar_addGadgets`).
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.HamiltonianCircuitPlanarRegular.Internal

/- A gadget with two ends. Its vertices are the natural numbers below `size`. Two different vertices
`i` and `j` are joined if `adj i j` or `adj j i`. The vertices with `left` are joined to the first
end, and those with `right` to the second end. -/
structure Gadget where
  size : ℕ
  adj : ℕ → ℕ → Prop
  left : ℕ → Prop
  right : ℕ → Prop

variable {V E : Type*} (K : SimpleGraph V) (s t : E → V) (D : E → Gadget)

/- The adjacency relation of `addGadgets`. -/
inductive GadgetAdj : V ⊕ (Σ e, Fin (D e).size) → V ⊕ (Σ e, Fin (D e).size) → Prop
  | base {u v} (h : K.Adj u v) : GadgetAdj (.inl u) (.inl v)
  | left {u e} {i : Fin (D e).size} (hu : u = s e) (h : (D e).left i) :
      GadgetAdj (.inl u) (.inr ⟨e, i⟩)
  | left' {u e} {i : Fin (D e).size} (hu : u = s e) (h : (D e).left i) :
      GadgetAdj (.inr ⟨e, i⟩) (.inl u)
  | right {u e} {i : Fin (D e).size} (hu : u = t e) (h : (D e).right i) :
      GadgetAdj (.inl u) (.inr ⟨e, i⟩)
  | right' {u e} {i : Fin (D e).size} (hu : u = t e) (h : (D e).right i) :
      GadgetAdj (.inr ⟨e, i⟩) (.inl u)
  | inner {e} {i j : Fin (D e).size} (hij : i ≠ j) (h : (D e).adj i j ∨ (D e).adj j i) :
      GadgetAdj (.inr ⟨e, i⟩) (.inr ⟨e, j⟩)

/- The graph `K` on `V`, together with a copy of the gadget `D e` for every `e`. The first end of
this copy is `s e` and its second end is `t e`. The edge between `s e` and `t e` is present only if
it belongs to `K`. -/
def addGadgets : SimpleGraph (V ⊕ Σ e, Fin (D e).size) where
  Adj := GadgetAdj K s t D
  symm := ⟨fun _ _ h => by
    cases h with
    | base h => exact .base h.symm
    | left hu h => exact .left' hu h
    | left' hu h => exact .left hu h
    | right hu h => exact .right' hu h
    | right' hu h => exact .right hu h
    | inner hij h => exact .inner hij.symm h.symm⟩
  loopless := ⟨fun x h => by
    cases x with
    | inl u => cases h with | base h => exact h.ne rfl
    | inr p => cases h with | inner hij _ => exact hij rfl⟩

/-! ### Planarity -/

/- Three vertex orders of a gadget. They satisfy the two conditions of `IsThreeOrder` inside the
gadget. Moreover, a vertex that is joined to the first end is below each other vertex in one of the
orders `0` and `1`, and one that is joined to the second end in one of the orders `1` and `2`. -/
structure Gadget.IsOrdered (D : Gadget) (q : Fin 3 → ℕ → ℕ) : Prop where
  incomparable : ∀ i < D.size, ∀ j < D.size, i ≠ j → ∃ l, q l i < q l j
  separated : ∀ i < D.size, ∀ j < D.size, D.adj i j → ∀ k < D.size, k ≠ i → k ≠ j →
    ∃ l, q l i < q l k ∧ q l j < q l k
  left : ∀ i < D.size, D.left i → ∀ k < D.size, k ≠ i → q 0 i < q 0 k ∨ q 1 i < q 1 k
  right : ∀ i < D.size, D.right i → ∀ k < D.size, k ≠ i → q 1 i < q 1 k ∨ q 2 i < q 2 k

section Planar

variable {K s t D} {G : SimpleGraph V} {r : Fin 3 → V → ℕ}

/- Where the vertices of a gadget are placed: just below the second end in an order `a` in which
this is the higher one, just below the first end in an order `c` in which this is the higher one,
and just above both in the third order `b`. -/
private structure Place (r : Fin 3 → V → ℕ) (u v : V) where
  a : Fin 3
  b : Fin 3
  c : Fin 3
  cover : ∀ l, l = a ∨ l = b ∨ l = c
  hab : a ≠ b
  hac : a ≠ c
  hbc : b ≠ c
  ha : r a u < r a v
  hc : r c v < r c u

private theorem exists_place (h : IsThreeOrder G r) {u v : V} (huv : u ≠ v) :
    Nonempty (Place r u v) := by
  obtain ⟨a, ha⟩ := h.incomparable huv
  obtain ⟨c, hc⟩ := h.incomparable huv.symm
  have hac : a ≠ c := by rintro rfl; exact lt_asymm ha hc
  obtain ⟨b, hb⟩ : ∃ b : Fin 3, a ≠ b ∧ b ≠ c ∧ ∀ l, l = a ∨ l = b ∨ l = c := by
    clear ha hc; revert a c; decide
  exact ⟨⟨a, b, c, hb.2.2, hb.1, hac, hb.2.1, ha, hc⟩⟩

namespace Place

variable {u v w : V}

/- The position of the vertices of the gadget; a vertex `w` of the graph is at `3 * r l w + 1`. -/
private def pos (p : Place r u v) (l : Fin 3) : ℕ :=
  if l = p.a then 3 * r l v else if l = p.c then 3 * r l u else 3 * max (r l u) (r l v) + 2

/- The number of an order from the point of view of the gadget. -/
private def idx (p : Place r u v) (l : Fin 3) : Fin 3 :=
  if l = p.a then 0 else if l = p.c then 2 else 1

private theorem pos_a (p : Place r u v) : p.pos p.a = 3 * r p.a v := by simp [pos]
private theorem pos_c (p : Place r u v) : p.pos p.c = 3 * r p.c u := by simp [pos, p.hac.symm]
private theorem pos_b (p : Place r u v) : p.pos p.b = 3 * max (r p.b u) (r p.b v) + 2 := by
  simp [pos, p.hab.symm, p.hbc]
private theorem idx_a (p : Place r u v) : p.idx p.a = 0 := by simp [idx]
private theorem idx_c (p : Place r u v) : p.idx p.c = 2 := by simp [idx, p.hac.symm]
private theorem idx_b (p : Place r u v) : p.idx p.b = 1 := by simp [idx, p.hab.symm, p.hbc]

private theorem exists_idx (p : Place r u v) (m : Fin 3) : ∃ l, p.idx l = m := by
  match m with
  | 0 => exact ⟨_, p.idx_a⟩
  | 1 => exact ⟨_, p.idx_b⟩
  | 2 => exact ⟨_, p.idx_c⟩

private theorem pos_bounds (p : Place r u v) (l : Fin 3) :
    3 * max (r l u) (r l v) ≤ p.pos l ∧ p.pos l ≤ 3 * max (r l u) (r l v) + 2 := by
  have ha := p.ha
  have hc := p.hc
  rcases p.cover l with rfl | rfl | rfl
  · rw [pos_a]; omega
  · rw [pos_b]; omega
  · rw [pos_c]; omega

end Place

/- Gadgets on edges of `G`, at most one on each edge, keep the graph planar, also if some edges of
`G` are left out. -/
theorem isPlanar_addGadgets [Finite V] (hr : IsThreeOrder G r) (hK : K ≤ G)
    (hst : ∀ e, G.Adj (s e) (t e)) (hinj : Function.Injective fun e => s(s e, t e))
    (hD : ∀ e, ∃ q, (D e).IsOrdered q) : (addGadgets K s t D).IsPlanar := by
  have : Finite E := Finite.of_injective _ hinj
  choose q hq using hD
  let p e : Place r (s e) (t e) := (exists_place hr (hst e).ne).some
  let ρ : Fin 3 → (V ⊕ Σ e, Fin (D e).size) → ℕ ×ₗ ℕ := fun l => Sum.elim
    (fun v => toLex (3 * r l v + 1, 0)) fun x => toLex ((p x.1).pos l, q x.1 ((p x.1).idx l) x.2)
  -- a vertex away from an edge is above both ends in some order
  have far {e : E} {w : V} (hs : w ≠ s e) (ht : w ≠ t e) :
      ∃ l, max (r l (s e)) (r l (t e)) < r l w :=
    (hr.separated (hst e) hs ht).imp fun _ h => max_lt h.1 h.2
  -- and so is a gadget on another edge
  have far' {e e' : E} (h : e' ≠ e) :
      ∃ l, max (r l (s e)) (r l (t e)) < max (r l (s e')) (r l (t e')) := by
    by_cases h₁ : s e' = s e ∨ s e' = t e
    · have h₂ : ¬(t e' = s e ∨ t e' = t e) := fun h₂ =>
        h (hinj (Sym2.eq_of_ne_mem (hst e').ne (by simp) (by simp) (by simpa) (by simpa)))
      push Not at h₂
      exact (far h₂.1 h₂.2).imp fun _ => lt_max_of_lt_right
    · push Not at h₁
      exact (far h₁.1 h₁.2).imp fun _ => lt_max_of_lt_left
  have b e l := (p e).pos_bounds l
  have ll {l x y} : ρ l x < ρ l y ↔ (ofLex (ρ l x)).1 < (ofLex (ρ l y)).1 ∨
      (ofLex (ρ l x)).1 = (ofLex (ρ l y)).1 ∧ (ofLex (ρ l x)).2 < (ofLex (ρ l y)).2 :=
    Prod.Lex.lt_iff
  have hv l v : (ofLex (ρ l (.inl v))) = (3 * r l v + 1, 0) := rfl
  have hg l e i : (ofLex (ρ l (.inr ⟨e, i⟩))) = ((p e).pos l, q e ((p e).idx l) i) := rfl
  -- above and below the ends
  have sa e : 3 * r (p e).a (s e) + 1 < (p e).pos (p e).a := by
    rw [Place.pos_a]; have := (p e).ha; omega
  have sb e : 3 * r (p e).b (s e) + 1 < (p e).pos (p e).b := by rw [Place.pos_b]; omega
  have sc e : (p e).pos (p e).c < 3 * r (p e).c (s e) + 1 := by rw [Place.pos_c]; omega
  have ta e : (p e).pos (p e).a < 3 * r (p e).a (t e) + 1 := by rw [Place.pos_a]; omega
  have tb e : 3 * r (p e).b (t e) + 1 < (p e).pos (p e).b := by rw [Place.pos_b]; omega
  have tc e : 3 * r (p e).c (t e) + 1 < (p e).pos (p e).c := by
    rw [Place.pos_c]; have := (p e).hc; omega
  refine IsThreeOrder.isPlanar (r := ρ) ⟨?_, ?_⟩
  · rintro (u | ⟨e, i⟩) (v | ⟨e', j⟩) h <;> simp only [ll, hv, hg]
    · obtain ⟨l, hl⟩ := hr.incomparable (fun e => h (congrArg _ e) : u ≠ v)
      exact ⟨l, .inl (by omega)⟩
    · by_cases hs : u = s e'
      · subst hs; exact ⟨_, .inl (sa e')⟩
      · obtain ⟨l, hl⟩ := hr.incomparable hs
        have := b e' l
        exact ⟨l, .inl (by omega)⟩
    · by_cases hs : v = s e
      · subst hs; exact ⟨_, .inl (sc e)⟩
      by_cases ht : v = t e
      · subst ht; exact ⟨_, .inl (ta e)⟩
      obtain ⟨l, hl⟩ := far hs ht
      have := b e l
      exact ⟨l, .inl (by omega)⟩
    · by_cases he : e' = e
      · subst he
        obtain ⟨m, hm⟩ := (hq e').incomparable i i.2 j j.2 fun hij => h (by rw [Fin.ext hij])
        obtain ⟨l, rfl⟩ := (p e').exists_idx m
        exact ⟨l, .inr ⟨rfl, hm⟩⟩
      · obtain ⟨l, hl⟩ := far' he
        have := b e l
        have := b e' l
        exact ⟨l, .inl (by omega)⟩
  · -- one direction of each edge suffices
    have key {x y z} (h : GadgetAdj K s t D x y) (hx : z ≠ x) (hy : z ≠ y)
        (hs : ∀ e i u, ¬(x = .inr ⟨e, i⟩ ∧ y = .inl u)) : ∃ l, ρ l x < ρ l z ∧ ρ l y < ρ l z := by
      simp only [ll]
      cases h with
      | @base u v h =>
        rcases z with w | ⟨e, i⟩
        · obtain ⟨l, h₁, h₂⟩ := hr.separated (hK h) (fun e => hx (congrArg _ e) : w ≠ u)
            (fun e => hy (congrArg _ e) : w ≠ v)
          simp only [hv]
          exact ⟨l, .inl (by omega), .inl (by omega)⟩
        · simp only [hv, hg]
          by_cases h₁ : s e = u ∨ s e = v
          · by_cases h₂ : t e = u ∨ t e = v
            · refine ⟨(p e).b, .inl ?_, .inl ?_⟩ <;>
                have := (hst e).ne <;> have := sb e <;> have := tb e <;> grind
            · push Not at h₂
              obtain ⟨l, h₁, h₂⟩ := hr.separated (hK h) h₂.1 h₂.2
              have := b e l
              exact ⟨l, .inl (by omega), .inl (by omega)⟩
          · push Not at h₁
            obtain ⟨l, h₁, h₂⟩ := hr.separated (hK h) h₁.1 h₁.2
            have := b e l
            exact ⟨l, .inl (by omega), .inl (by omega)⟩
      | @left u e i hu hi =>
        subst hu
        rcases z with w | ⟨e', j⟩ <;> simp only [hv, hg]
        · by_cases ht : w = t e
          · subst ht
            have := (p e).ha
            exact ⟨(p e).a, .inl (by omega), .inl (ta e)⟩
          · obtain ⟨l, hl⟩ := far (fun e => hx (congrArg _ e)) ht
            have := b e l
            exact ⟨l, .inl (by omega), .inl (by omega)⟩
        · by_cases he : e' = e
          · subst he
            rcases (hq e').left i i.2 hi j j.2 fun hij => hy (by rw [Fin.ext hij]) with h | h
            · exact ⟨_, .inl (sa e'), .inr ⟨rfl, by rwa [Place.idx_a]⟩⟩
            · exact ⟨_, .inl (sb e'), .inr ⟨rfl, by rwa [Place.idx_b]⟩⟩
          · obtain ⟨l, hl⟩ := far' he
            have := b e l
            have := b e' l
            exact ⟨l, .inl (by omega), .inl (by omega)⟩
      | @right u e i hu hi =>
        subst hu
        rcases z with w | ⟨e', j⟩ <;> simp only [hv, hg]
        · by_cases hs : w = s e
          · subst hs
            have := (p e).hc
            exact ⟨(p e).c, .inl (by omega), .inl (sc e)⟩
          · obtain ⟨l, hl⟩ := far hs (fun e => hx (congrArg _ e))
            have := b e l
            exact ⟨l, .inl (by omega), .inl (by omega)⟩
        · by_cases he : e' = e
          · subst he
            rcases (hq e').right i i.2 hi j j.2 fun hij => hy (by rw [Fin.ext hij]) with h | h
            · exact ⟨_, .inl (tb e'), .inr ⟨rfl, by rwa [Place.idx_b]⟩⟩
            · exact ⟨_, .inl (tc e'), .inr ⟨rfl, by rwa [Place.idx_c]⟩⟩
          · obtain ⟨l, hl⟩ := far' he
            have := b e l
            have := b e' l
            exact ⟨l, .inl (by omega), .inl (by omega)⟩
      | @inner e i j hij h =>
        rcases z with w | ⟨e', k⟩ <;> simp only [hv, hg]
        · by_cases hs : w = s e
          · subst hs; exact ⟨_, .inl (sc e), .inl (sc e)⟩
          by_cases ht : w = t e
          · subst ht; exact ⟨_, .inl (ta e), .inl (ta e)⟩
          obtain ⟨l, hl⟩ := far hs ht
          have := b e l
          exact ⟨l, .inl (by omega), .inl (by omega)⟩
        · by_cases he : e' = e
          · subst he
            have hki : (k : ℕ) ≠ i := fun h => hx (by rw [Fin.ext h])
            have hkj : (k : ℕ) ≠ j := fun h => hy (by rw [Fin.ext h])
            obtain ⟨m, h₁, h₂⟩ : ∃ m, q e' m i < q e' m k ∧ q e' m j < q e' m k := by
              rcases h with h | h
              · exact (hq e').separated i i.2 j j.2 h k k.2 hki hkj
              · exact ((hq e').separated j j.2 i i.2 h k k.2 hkj hki).imp fun _ => And.symm
            obtain ⟨l, rfl⟩ := (p e').exists_idx m
            exact ⟨l, .inr ⟨rfl, h₁⟩, .inr ⟨rfl, h₂⟩⟩
          · obtain ⟨l, hl⟩ := far' he
            have := b e l
            have := b e' l
            exact ⟨l, .inl (by omega), .inl (by omega)⟩
      | @left' u e i hu _ => exact absurd ⟨rfl, rfl⟩ (hs e i u)
      | @right' u e i hu _ => exact absurd ⟨rfl, rfl⟩ (hs e i u)
    intro x y z h hx hy
    by_cases hs : ∃ e i u, x = .inr ⟨e, i⟩ ∧ y = .inl u
    · obtain ⟨e, i, u, rfl, rfl⟩ := hs
      exact (key (SimpleGraph.Adj.symm h) hy hx (by simp)).imp fun _ => And.symm
    · push Not at hs
      exact key h hx hy fun e i u h => hs e i u h.1 h.2

end Planar

end MetaMathlibExt.Complexity.NPComplete.HamiltonianCircuitPlanarRegular.Internal
