/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.SimpleGraph.Ends.Defs
public import MathlibExt.Combinatorics.Digraph.HighlyArcTransitive
import Mathlib.Data.Fin.VecNotation
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Data.Int.Interval

/-!
# Two-ended highly arc-transitive digraphs with noncomplete tiles

Construction 2 of DeVos, Mohar and Šámal uses a bipartite template independently at each
boundary between consecutive levels. Its two coordinates track the left and right parts of the
template. A sequence of template symmetries therefore acts independently on successive arcs.
For finite nonempty parts without isolates, removing a sufficiently wide band leaves a positive
and a negative tail. These tails give precisely the two compatible sections defining the ends.

Source: M. DeVos, B. Mohar and R. Šámal, *Highly arc-transitive digraphs – structure and
counterexamples*, [arXiv:1110.2945v2, §3, pp. 6–9](https://arxiv.org/pdf/1110.2945v2#page=6).
The two-ends argument (the positive and negative tails giving the two ends) is proved here.
-/

@[expose] public section

namespace MathlibExt.Combinatorics.DigraphTemplate

open MathlibExt.GraphTheory.UniversalHighlyArcTransitiveOpenGardenProblem677Wanted

variable {A B : Type}

/-- **Integer-layer digraph of a bipartite template.** A vertex has the form $(i,a,b)$, where
$i$ is an integer and $a,b$ belong to the left and right parts. There is an arc to $(j,c,d)$
exactly when $j=i+1$ and $a$ is joined to $d$ in the template.

Source: DeVos, Mohar and Šámal, *Highly arc-transitive digraphs – structure and counterexamples*,
[arXiv:1110.2945v2, Construction 2, p. 7](https://arxiv.org/pdf/1110.2945v2#page=7). -/
def layerDigraph (R : A → B → Prop) : Digraph (ℤ × A × B) :=
  ⟨fun u v ↦ v.1 = u.1 + 1 ∧ R u.2.1 v.2.2⟩

variable (R : A → B → Prop)

-- The permutation at the boundary k acts on left coordinates at k and right coordinates at k+1.
private def changeCoords (d : ℤ) (l : ℤ → Equiv.Perm A) (r : ℤ → Equiv.Perm B) :
    Equiv.Perm (ℤ × A × B) where
  toFun v := (v.1 + d, l v.1 v.2.1, r (v.1 - 1) v.2.2)
  invFun v := (v.1 - d, (l (v.1 - d)).symm v.2.1, (r (v.1 - d - 1)).symm v.2.2)
  left_inv := by rintro ⟨i, a, b⟩; simp
  right_inv := by rintro ⟨i, a, b⟩; simp

private theorem changeCoords_aut (d : ℤ) (l : ℤ → Equiv.Perm A) (r : ℤ → Equiv.Perm B)
    (h : ∀ k a b, R (l k a) (r k b) ↔ R a b) :
    IsAutomorphism (layerDigraph R) (changeCoords d l r) := by
  rintro ⟨i, a, b⟩ ⟨j, c, e⟩
  change (j + d = i + d + 1 ∧ R (l i a) (r (j - 1) e)) ↔ j = i + 1 ∧ R a e
  by_cases eq : j = i + 1
  · subst j; simp [add_right_comm, h]
  · have hn : j + d ≠ i + d + 1 := by omega
    simp [eq, hn]

private theorem arc_height {s : ℕ} {x : ℕ → ℤ × A × B} (hx : IsSArc (layerDigraph R) s x)
    {i : ℕ} (hi : i ≤ s) : (x i).1 = (x 0).1 + i := by
  induction i with
  | zero => simp
  | succ i ih => rw [(hx.1 i (by omega)).1, ih (by omega)]; omega

/-- Suppose every left template vertex has an outgoing arc and every right one an incoming arc,
and `x` is an `s`-arc of the integer-layer digraph. For every integer `k` some template arc
starts at the left coordinate of `x i` whenever `i ≤ s` and `i = k`, and ends at the right
coordinate of `x i` whenever `i ≤ s` and `i = k + 1`. -/
private theorem exists_boundary_arc (outgoing : ∀ a, ∃ b, R a b) (incoming : ∀ b, ∃ a, R a b)
    {s : ℕ} {x : ℕ → ℤ × A × B} (hx : IsSArc (layerDigraph R) s x) (k : ℤ) :
    ∃ a b, R a b ∧ (∀ i ≤ s, (i : ℤ) = k → a = (x i).2.1) ∧
      ∀ i ≤ s, (i : ℤ) = k + 1 → b = (x i).2.2 := by
  by_cases hk : k < 0
  · obtain ⟨a, h⟩ := incoming (x 0).2.2
    exact ⟨a, _, h, fun i _ e ↦ by omega, fun i _ e ↦ by rw [show i = 0 by omega]⟩
  lift k to ℕ using not_lt.mp hk
  by_cases hs : k < s
  · exact ⟨_, _, (hx.1 k hs).2, fun i _ e ↦ by rw [show i = k by omega],
      fun i _ e ↦ by rw [show i = k + 1 by omega]⟩
  · obtain ⟨b, h⟩ := outgoing (x k).2.1
    exact ⟨_, b, h, fun i _ e ↦ by rw [show i = k by omega], fun i _ e ↦ by omega⟩

/-- **High arc transitivity of the two-layer template construction.** Suppose each template
vertex belongs to an arc and part-preserving template automorphisms act transitively on arcs.
Then any two directed $s$-arcs in the integer-layer digraph can be matched pointwise by a
digraph automorphism, for every $s\ge 0$, including the one-vertex arcs.

Source: DeVos, Mohar and Šámal, *Highly arc-transitive digraphs – structure and counterexamples*,
[arXiv:1110.2945v2, Construction 2 and Theorem 3.2, pp. 7–9](https://arxiv.org/pdf/1110.2945v2#page=7),
for the two-part case. -/
theorem layerDigraph_highlyArcTransitive (outgoing : ∀ a, ∃ b, R a b)
    (incoming : ∀ b, ∃ a, R a b)
    (trans : ∀ a b c d, R a b → R c d → ∃ (p : Equiv.Perm A) (q : Equiv.Perm B),
      (∀ x y, R (p x) (q y) ↔ R x y) ∧ p a = c ∧ q b = d) :
    IsHighlyArcTransitive (layerDigraph R) := by
  intro s x y hx hy
  choose a b hab left right using exists_boundary_arc R outgoing incoming hx
  choose c e hce left' right' using exists_boundary_arc R outgoing incoming hy
  choose l r compat hl hr using fun k ↦ trans _ _ _ _ (hab k) (hce k)
  refine ⟨changeCoords ((y 0).1 - (x 0).1) (fun j ↦ l (j - (x 0).1)) fun j ↦ r (j - (x 0).1),
    changeCoords_aut R _ _ _ fun j ↦ compat _, fun i hi ↦ ?_⟩
  have hx' := arc_height R hx hi
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · change (x i).1 + ((y 0).1 - (x 0).1) = (y i).1
    rw [hx', arc_height R hy hi]; omega
  · change l ((x i).1 - (x 0).1) (x i).2.1 = (y i).2.1
    rw [← left ((x i).1 - (x 0).1) i hi (by omega), hl, left' _ i hi (by omega)]
  · change r ((x i).1 - 1 - (x 0).1) (x i).2.2 = (y i).2.2
    rw [← right ((x i).1 - 1 - (x 0).1) i hi (by omega), hr, right' _ i hi (by omega)]

/-! ## Components outside finite sets -/

open SimpleGraph

private abbrev underlying := SimpleGraph.fromRel (layerDigraph R).Adj

private theorem undirected_step {u v : ℤ × A × B} (h : (layerDigraph R).Adj u v) :
    (underlying R).Adj u v := by
  apply (SimpleGraph.fromRel_adj _ _ _).mpr
  refine ⟨?_, Or.inl h⟩; intro e; have h₁ := h.1; rw [e] at h₁; omega

/-- Suppose every left template vertex has an outgoing arc and every right one an incoming arc.
Let `I` be an order-connected set of levels, all of whose vertices avoid `K`, such that each
`i ∈ I` has `i + 2 ∈ I` or `i - 2 ∈ I`. Then any two vertices with levels in `I` lie in the same
component of the complement of `K`. -/
private theorem component_eq (outgoing : ∀ a, ∃ b, R a b) (incoming : ∀ b, ∃ a, R a b)
    (K : Set (ℤ × A × B)) (I : Set ℤ) (conv : I.OrdConnected)
    (room : ∀ i ∈ I, i + 2 ∈ I ∨ i - 2 ∈ I) (clear : ∀ w : ℤ × A × B, w.1 ∈ I → w ∉ K)
    {u v : ℤ × A × B} (hu : u.1 ∈ I) (hv : v.1 ∈ I) :
    (underlying R).componentComplMk (clear u hu) =
      (underlying R).componentComplMk (clear v hv) := by
  have two_steps {p q : ℤ × A × B} (h : q.1 = p.1 + 2) (hp : p.1 ∈ I) (hq : q.1 ∈ I) :
      (underlying R).componentComplMk (clear p hp) =
        (underlying R).componentComplMk (clear q hq) := by
    obtain ⟨d, hd⟩ := outgoing p.2.1; obtain ⟨c, hc⟩ := incoming q.2.2
    have hw := clear (p.1 + 1, c, d) (conv.out hp hq ⟨by dsimp; omega, by dsimp; omega⟩)
    exact ((underlying R).componentComplMk_eq_of_adj _ hw (undirected_step R ⟨rfl, hd⟩)).trans
      ((underlying R).componentComplMk_eq_of_adj hw _ (undirected_step R ⟨by dsimp; omega, hc⟩))
  wlog le : u.1 ≤ v.1 generalizing u v
  · exact (this hv hu (by omega)).symm
  obtain ⟨n, hn⟩ := Int.le.dest le
  induction n generalizing v with
  | zero =>
    rcases room _ hu with h | h
    · exact (two_steps (q := (u.1 + 2, u.2)) rfl hu h).trans
        (two_steps (by dsimp; omega) hv h).symm
    · exact (two_steps (p := (u.1 - 2, u.2)) (by dsimp; omega) h hu).symm.trans
        (two_steps (by dsimp; omega) h hv)
  | succ n ih =>
    obtain ⟨a, ha⟩ := incoming v.2.2
    have hw : v.1 - 1 ∈ I := conv.out hu hv ⟨by omega, by omega⟩
    exact (ih (v := (v.1 - 1, a, v.2.2)) hw (by dsimp; omega) (by dsimp; omega)).trans
      ((underlying R).componentComplMk_eq_of_adj _ _ (undirected_step R ⟨by dsimp; omega, ha⟩))

private theorem connected_lift [Nonempty A] (outgoing : ∀ a, ∃ b, R a b)
    (incoming : ∀ b, ∃ a, R a b) : (underlying R).Connected := by
  obtain ⟨a⟩ := ‹Nonempty A›; obtain ⟨b, _⟩ := outgoing a
  let _ : Nonempty (ℤ × A × B) := ⟨(0, a, b)⟩
  constructor; intro u v
  have eq := component_eq R outgoing incoming ∅ Set.univ Set.ordConnected_univ
    (fun _ _ ↦ Or.inl trivial) (fun _ _ ↦ Set.notMem_empty _) (Set.mem_univ u.1) (Set.mem_univ v.1)
  exact (SimpleGraph.ConnectedComponent.eq.mp eq).map
    (SimpleGraph.Embedding.induce (G := underlying R) ∅ᶜ).toHom

private def radius (K : Finset (ℤ × A × B)) : ℕ := K.sup fun w ↦ w.1.natAbs

/-- A vertex whose level exceeds the radius of `K` in absolute value does not lie in `K`. -/
private theorem clear_of_radius (K : Finset (ℤ × A × B)) (w : ℤ × A × B)
    (h : radius K < w.1.natAbs) : w ∉ (K : Set (ℤ × A × B)) :=
  fun hw ↦ (Finset.le_sup (f := fun w : ℤ × A × B ↦ w.1.natAbs) hw).not_gt h

/-- Suppose every left template vertex has an outgoing arc and every right one an incoming arc.
Two vertices whose levels exceed the radius of `K` in absolute value, and are both positive or
both not positive, lie in the same component of the complement of `K`. -/
private theorem tail_eq (outgoing : ∀ a, ∃ b, R a b) (incoming : ∀ b, ∃ a, R a b)
    (K : Finset (ℤ × A × B)) {u v : ℤ × A × B} (hu : radius K < u.1.natAbs)
    (hv : radius K < v.1.natAbs) (side : 0 < v.1 ↔ 0 < u.1) :
    (underlying R).componentComplMk (clear_of_radius K u hu) =
      (underlying R).componentComplMk (clear_of_radius K v hv) :=
  component_eq R outgoing incoming K {i | radius K < i.natAbs ∧ (0 < i ↔ 0 < u.1)}
    ⟨fun _ _ _ _ _ _ ↦ by simp_all only [Set.mem_ofPred_eq, Set.mem_Icc]; omega⟩
    (fun _ _ ↦ by simp_all only [Set.mem_ofPred_eq]; omega)
    (fun w hw ↦ clear_of_radius K w hw.1) ⟨hu, Iff.rfl⟩ ⟨hv, side⟩

/-- The vertex with coordinates `a` and `b` at level `n + 1` if `d` is true, else `-n - 1`. -/
private def tailVertex (a : A) (b : B) (d : Bool) (n : ℕ) : ℤ × A × B :=
  (if d then n + 1 else -n - 1, a, b)

/-- The level of `tailVertex a b d n` exceeds `n` in absolute value and is positive exactly
when `d` is true. -/
private theorem tailVertex_spec (a : A) (b : B) (d : Bool) (n : ℕ) :
    n < (tailVertex a b d n).1.natAbs ∧ (0 < (tailVertex a b d n).1 ↔ d = true) := by
  cases d <;> simp [tailVertex] <;> omega

/-- Suppose every left template vertex has an outgoing arc and every right one an incoming arc.
This is the end that assigns to each finite `K` the component of `tailVertex a b d (radius K)`. -/
private def tailEnd (outgoing : ∀ a, ∃ b, R a b) (incoming : ∀ b, ∃ a, R a b) (a : A) (b : B)
    (d : Bool) : (underlying R).end :=
  ⟨fun K ↦ (underlying R).componentComplMk
      (clear_of_radius K.unop _ (tailVertex_spec a b d (radius K.unop)).1), fun {_ K} h ↦
    tail_eq R outgoing incoming K.unop
      ((Finset.sup_mono (CategoryTheory.le_of_op_hom h)).trans_lt (tailVertex_spec a b d _).1)
      (tailVertex_spec a b d _).1
      ((tailVertex_spec a b d _).2.trans (tailVertex_spec a b d _).2.symm)⟩

section Bands

variable [Fintype A] [Fintype B]

private def band (r : ℕ) : Finset (ℤ × A × B) :=
  (Finset.Icc (-(r : ℤ)) (r : ℤ)) ×ˢ (Finset.univ : Finset (A × B))

private theorem mem_band {v : ℤ × A × B} {r : ℕ} :
    v ∈ band (A := A) (B := B) r ↔ v.1.natAbs ≤ r := by simp [band]; omega

private theorem not_in_zero {v : ℤ × A × B}
    (h : v ∉ (↑(band (A := A) (B := B) 0) : Set (ℤ × A × B))) :
    v.1 ≠ 0 := by intro e; exact h (mem_band.mpr (by simp [e]))

-- After removing the zero layer, every surviving edge has its two ends on the same side.
private def positiveSide : (underlying R).ComponentCompl (band (A := A) (B := B) 0) → Bool :=
  ComponentCompl.lift (fun {v} _ ↦ decide (0 < v.1)) (by
    intro v w hv hw e
    have hv' := not_in_zero hv; have hw' := not_in_zero hw
    rcases (SimpleGraph.fromRel_adj _ _ _).mp e with ⟨_, edge | edge⟩
    · have step := edge.1; exact decide_eq_decide.mpr (by omega)
    · have step := edge.1; exact decide_eq_decide.mpr (by omega))

-- Test an end on a band containing both K and the zero layer. Its representative there
-- determines a single direction, and compatibility carries that choice back to both cuts.
private theorem section_value (outgoing : ∀ a, ∃ b, R a b) (incoming : ∀ b, ∃ a, R a b)
    (a : A) (b : B) (e : (underlying R).end) (K : Finset (ℤ × A × B)) :
    (tailEnd R outgoing incoming a b (positiveSide R (e.1 (Opposite.op (band 0))))).1
      (Opposite.op K) = e.1 (Opposite.op K) := by
  let C := band (A := A) (B := B) (radius K)
  have sub : K ⊆ C := fun _ h ↦
    mem_band.mpr (Finset.le_sup (f := fun w : ℤ × A × B ↦ w.1.natAbs) h)
  have sub₀ : band 0 ⊆ C := fun _ h ↦ mem_band.mpr ((mem_band.mp h).trans (Nat.zero_le _))
  obtain ⟨v, out, rep⟩ := (e.1 (Opposite.op C)).exists_eq_mk
  have image {T : Finset (ℤ × A × B)} (h : T ⊆ C) : e.1 (Opposite.op T) =
      (underlying R).componentComplMk (Set.notMem_subset (show (T : Set _) ⊆ C from h) out) :=
    (underlying R).end_hom_mk_of_mk e.2 (CategoryTheory.opHomOfLE h) out rep.symm
  have sign : positiveSide R (e.1 (Opposite.op (band 0))) = decide (0 < v.1) := by
    rw [image sub₀]; rfl
  rw [image sub, sign]
  exact tail_eq R outgoing incoming K (tailVertex_spec a b _ _).1
    (not_le.mp fun mem ↦ out (mem_band.mpr mem))
    ((tailVertex_spec a b _ _).2.trans decide_eq_true_iff).symm

end Bands

/-- **Connectedness and the two ends of the integer-layer digraph.** For a finite bipartite
template with a nonempty left part and no isolated vertices on either side, the underlying
undirected graph is connected and has exactly two ends. Template connectivity and arc
transitivity are not required here.

Source: DeVos, Mohar and Šámal, *Highly arc-transitive digraphs – structure and counterexamples*,
[arXiv:1110.2945v2, §3, Construction 2 and Theorem 3.2, pp. 6–8](https://arxiv.org/pdf/1110.2945v2#page=7),
for the lift and its connectedness under the arc-transitivity hypothesis of Theorem 3.2.
The classification of ends and connectedness without template transitivity are proved here. -/
theorem layerDigraph_connected_two_ends [Finite A] [Finite B] [Nonempty A]
    (outgoing : ∀ a, ∃ b, R a b)
    (incoming : ∀ b, ∃ a, R a b) : (SimpleGraph.fromRel (layerDigraph R).Adj).Connected ∧
      (SimpleGraph.fromRel (layerDigraph R).Adj).end.ncard = 2 := by
  let _ := Fintype.ofFinite A
  let _ := Fintype.ofFinite B
  obtain ⟨a⟩ := ‹Nonempty A›; obtain ⟨b, _⟩ := outgoing a
  let _ : Nonempty A := ⟨a⟩
  refine ⟨connected_lift R outgoing incoming, ?_⟩
  let equiv : (underlying R).end ≃ Bool :=
    { toFun := fun e ↦ positiveSide R (e.1 (Opposite.op (band 0)))
      invFun := tailEnd R outgoing incoming a b
      right_inv := fun d ↦ Bool.eq_iff_iff.mpr
        (decide_eq_true_iff.trans (tailVertex_spec a b d _).2)
      left_inv := fun e ↦ Subtype.ext (funext fun K ↦
        section_value R outgoing incoming a b e K.unop) }
  exact (Nat.card_congr equiv).trans (by simp)

/-- **Three corners in a tile force the fourth exactly when they do in the template.**
Fix a level $i$. For two vertices in level $i$ and two in level $i+1$, the implication
from three cross-arcs to the fourth holds for all choices exactly when the same implication
holds for all choices of two left and two right template vertices.

Source: DeVos, Mohar and Šámal, *Highly arc-transitive digraphs – structure and counterexamples*,
[arXiv:1110.2945v2, Construction 2, p. 7](https://arxiv.org/pdf/1110.2945v2#page=7), for the
description of a tile by duplicating vertices and replacing each template arc by all cross-arcs.
The equivalent four-entry criterion is stated explicitly here. -/
theorem layerDigraph_tile_iff (z : ℤ) :
    (∀ u u' v v' : A × B, (layerDigraph R).Adj (z, u) (z + 1, v) →
      (layerDigraph R).Adj (z, u') (z + 1, v) → (layerDigraph R).Adj (z, u) (z + 1, v') →
      (layerDigraph R).Adj (z, u') (z + 1, v')) ↔
    ∀ a a' b b', R a b → R a' b → R a b' → R a' b' := by
  constructor
  · intro tiles a c b d ab cb ad
    exact (tiles (a, b) (c, b) (a, b) (a, d) ⟨rfl, ab⟩ ⟨rfl, cb⟩ ⟨rfl, ad⟩).2
  · intro template u u' v v' h₁ h₂ h₃
    exact ⟨rfl, template _ _ _ _ h₁.2 h₂.2 h₃.2⟩

private theorem ne_trans {q : ℕ} (a b c d : Fin q) (ab : a ≠ b) (cd : c ≠ d) :
    ∃ (p : Equiv.Perm (Fin q)) (r : Equiv.Perm (Fin q)),
      (∀ x y, p x ≠ r y ↔ x ≠ y) ∧ p a = c ∧ r b = d := by
  obtain ⟨p, hp⟩ := Equiv.Perm.exists_extending_pair _ _
    (Matrix.injective_pair_iff_ne.mpr ab) (Matrix.injective_pair_iff_ne.mpr cd)
  exact ⟨p, p, fun _ _ ↦ p.injective.ne_iff, hp 0, hp 1⟩

private theorem level_fiber (q : ℕ) (i : ℤ) :
    let F := {v : ℤ × Fin q × Fin q | v.1 = i}
    F.Finite ∧ F.ncard = q ^ 2 := by
  intro F
  have eq : F = {i} ×ˢ (Set.univ : Set (Fin q × Fin q)) := by ext v; simp [F]
  rw [eq]; exact ⟨(Set.finite_singleton i).prod Set.finite_univ, by simp [Set.ncard_prod, sq]⟩

private theorem ne_rectangle (q : ℕ) (hq : 2 ≤ q) :
    (∀ a c b d : Fin q, a ≠ b → c ≠ b → a ≠ d → c ≠ d) ↔ q = 2 := by
  constructor
  · intro rule; by_contra! no
    let a : Fin q := ⟨0, by omega⟩; let c : Fin q := ⟨1, by omega⟩; let b : Fin q := ⟨2, by omega⟩
    exact rule a c b c (by simp [a, b]) (by simp [c, b]) (by simp [a, c]) rfl
  · rintro rfl; decide

/-- **Two-ended crown-template digraphs and the sharp tile-size distinction.**
For $q\ge2$, take the template $K_{q,q}$ with a perfect matching removed. Its integer-layer
digraph is connected and highly arc-transitive, has exactly two ends, and has $q^2$ vertices
per level. In any tile three cross-arcs always force the fourth precisely for $q=2$;
for $q\ge3$ there is an incomplete rectangle in every tile.

Source: DeVos, Mohar and Šámal, *Highly arc-transitive digraphs – structure and counterexamples*,
[arXiv:1110.2945v2, Construction 2 and Theorem 3.2, p. 7](https://arxiv.org/pdf/1110.2945v2#page=7),
for the lift and the explicit $q=3$ counterexample. Its nine vertices per level come from
their coordinates. The $q^2$ count and the sharp $q=2$ cutoff across the family are derived here. -/
theorem crown_layer_properties (q : ℕ) (hq : 2 ≤ q) :
    let D := layerDigraph (fun a b : Fin q ↦ a ≠ b)
    (SimpleGraph.fromRel D.Adj).Connected ∧ (SimpleGraph.fromRel D.Adj).end.ncard = 2 ∧
    IsHighlyArcTransitive D ∧ ∀ z : ℤ,
      {v : ℤ × Fin q × Fin q | v.1 = z}.Finite ∧ {v : ℤ × Fin q × Fin q | v.1 = z}.ncard = q ^ 2 ∧
      ((∀ u u' v v' : Fin q × Fin q, D.Adj (z, u) (z + 1, v) → D.Adj (z, u') (z + 1, v) →
        D.Adj (z, u) (z + 1, v') → D.Adj (z, u') (z + 1, v')) ↔ q = 2) := by
  let _ : Nontrivial (Fin q) := Fin.nontrivial_iff_two_le.mpr hq
  have out (a : Fin q) : ∃ b, a ≠ b := by obtain ⟨b, hb⟩ := exists_ne a; exact ⟨b, hb.symm⟩
  obtain ⟨connected, ends⟩ := layerDigraph_connected_two_ends (· ≠ ·) out (fun b ↦ exists_ne b)
  refine ⟨connected, ends, ?_, ?_⟩
  · exact layerDigraph_highlyArcTransitive _ out (fun b ↦ exists_ne b) ne_trans
  intro z
  exact ⟨(level_fiber q z).1, (level_fiber q z).2,
    (layerDigraph_tile_iff _ z).trans (ne_rectangle q hq)⟩

/-- **Integer level maps on a connected digraph differ by a translation.** If $f$ and $g$
each increase by one along every arc, then $g(v)=f(v)+c$ at every vertex for one integer
$c$. This statement concerns the level maps themselves, not arbitrary block systems.

Source: DeVos, Mohar and Šámal, *Highly arc-transitive digraphs – structure and counterexamples*,
[arXiv:1110.2945v2, §4, Proposition 4.1 and preceding paragraph, p. 10](https://arxiv.org/pdf/1110.2945v2#page=10),
for indexing the blocks of an integer system. Proposition 4.1 gives a unique such system
with finite blocks for a connected two-ended $2$-arc-transitive digraph. The translation
formula for unit-step maps with only connectedness assumed is derived here. -/
theorem level_maps_translate {W : Type*} (D : Digraph W)
    (hc : (SimpleGraph.fromRel D.Adj).Connected)
    (f g : W → ℤ) (hf : ∀ u v, D.Adj u v → f v = f u + 1)
    (hg : ∀ u v, D.Adj u v → g v = g u + 1) : ∃ c : ℤ, ∀ v, g v = f v + c := by
  have along {u v : W} (h : (SimpleGraph.fromRel D.Adj).Adj u v) : g u - f u = g v - f v := by
    rcases ((SimpleGraph.fromRel_adj _ _ _).mp h).2 with h | h
    · rw [hf _ _ h, hg _ _ h]; omega
    · rw [hf _ _ h, hg _ _ h]; omega
  obtain ⟨o⟩ := hc.nonempty
  refine ⟨g o - f o, ?_⟩; intro v
  have hr := (SimpleGraph.reachable_iff_reflTransGen o v).mp (hc.preconnected o v)
  have he : Relation.ReflTransGen Eq (g o - f o) (g v - f v) :=
    Relation.ReflTransGen.lift (fun x ↦ g x - f x) (p := Eq) (fun _ _ ↦ along) o v hr
  rw [Relation.reflTransGen_eq_self] at he
  omega

end MathlibExt.Combinatorics.DigraphTemplate

namespace MathlibExt.GraphTheory.TwoEndedHighlyArcTransitiveTilesOpenGardenProblem691Wanted

/-!
Source: Open Problem Garden, Highly arc transitive two ended digraphs (node 691; P. J. Cameron, C.
E. Praeger and N. C. Wormald),
http://www.openproblemgarden.org/op/highly_arc_transitive_two_ended_digraphs. UnsolvedMath record
UM-00003305 (`OPG-691`), dataset ulamai/UnsolvedMath v1.8.0, CC BY 4.0.

Digraphs, `s`-arcs and high arc transitivity are the source page's, from
`MathlibExt.Combinatorics.Digraph.HighlyArcTransitive`, imported; a digraph with a level map as
below has no 2-cycles, and on such digraphs these `s`-arcs are DeVos-Mohar-Šámal's directed walks
(Section 1). As on the source page the digraph is
connected (its underlying undirected graph is, and the page's tiles come from Dunwoody's theorem for
connected graphs) and has two ends (Mathlib's `SimpleGraph.end` of the underlying graph has two
elements). The page's system of imprimitivity `{X_i}` with every edge between consecutive blocks is
encoded by a level map `b : V → ℤ` with finite levels and every arc from level `i` to level `i + 1`;
DeVos–Mohar–Šámal, Proposition 4.1, gives a unique `ℤ`-system with finite blocks for a connected
two-ended 2-arc-transitive digraph. Separately, any two unit-step level maps on a connected
digraph differ by a translation. The tile at `i` is the
bipartite digraph of arcs from level `i` to level `i + 1`; it is a disjoint union of complete
bipartite graphs exactly when it has no induced path `u' → v ← u → v'`, i.e. when `u → v`, `u' → v`
and `u → v'` force `u' → v'`.
-/

open MathlibExt.GraphTheory.UniversalHighlyArcTransitiveOpenGardenProblem677Wanted

/-- **The Cameron–Praeger–Wormald conjecture on two-ended digraph tiles.** The conjecture
asserts that in a connected highly arc-transitive digraph with two ends, every tile is a
disjoint union of complete bipartite digraphs. Connectivity and ends refer to the underlying
undirected graph. For any integer level map with finite fibers that increases by one along
every arc, the tile condition says that $u\to v$, $u'\to v$ and $u\to v'$ force $u'\to v'$
when $u,u'$ lie in one level and $v,v'$ in the next.

Source: Cameron, Praeger and Wormald’s conjecture as stated in Open Problem Garden, problem 691,
[*Highly arc transitive two ended digraphs*](https://www.openproblemgarden.org/op/highly_arc_transitive_two_ended_digraphs). -/
def twoEndedTilesCompleteBipartite : Prop :=
  ∀ (V : Type) (D : Digraph V), (SimpleGraph.fromRel D.Adj).Connected →
    (SimpleGraph.fromRel D.Adj).end.ncard = 2 → IsHighlyArcTransitive D →
    ∀ b : V → ℤ, (∀ u v, D.Adj u v → b v = b u + 1) → (∀ i, {v | b v = i}.Finite) →
      ∀ (i : ℤ) (u u' v v' : V), b u = i → b u' = i → b v = i + 1 → b v' = i + 1 →
        D.Adj u v → D.Adj u' v → D.Adj u v' → D.Adj u' v'

/-- **Two-ended highly arc-transitive digraphs can have noncomplete tile components.**
There is a connected highly arc-transitive digraph with two ends whose tile is not a disjoint
union of complete bipartite digraphs. In the counterexample, each integer level has nine
vertices and two consecutive levels contain three corners of a rectangle but not the fourth.

Sources:
- Open Problem Garden, problem 691, [*Highly arc transitive two ended digraphs*](https://www.openproblemgarden.org/op/highly_arc_transitive_two_ended_digraphs),
  for the conjecture of Cameron, Praeger and Wormald in terms of tiles.
- DeVos, Mohar and Šámal, *Highly arc-transitive digraphs – structure and counterexamples*,
  [§3, Conjecture 3.1, Construction 2 and Theorem 3.2, pp. 6–9](https://arxiv.org/pdf/1110.2945v2#page=7).
  Construction 2 on p. 7 explicitly uses the alternately oriented six-cycle; nine vertices per
  level is the size of the product of its two three-element parts. -/
public theorem twoEndedTilesCompleteBipartite_refuted : ¬ twoEndedTilesCompleteBipartite := by
  let D := MathlibExt.Combinatorics.DigraphTemplate.layerDigraph (fun a b : Fin 3 ↦ a ≠ b)
  obtain ⟨conn, ends, trans, levels⟩ :=
    MathlibExt.Combinatorics.DigraphTemplate.crown_layer_properties 3 (by decide)
  intro hypothesis
  have all := hypothesis _ D conn ends trans Prod.fst (fun _ _ h ↦ h.1) (fun i ↦ (levels i).1)
  apply (by decide : (3 : ℕ) ≠ 2)
  apply (levels 0).2.2.mp
  intro u u' v v'
  exact all 0 (0, u) (0, u') (0 + 1, v) (0 + 1, v') rfl rfl rfl rfl

end MathlibExt.GraphTheory.TwoEndedHighlyArcTransitiveTilesOpenGardenProblem691Wanted
