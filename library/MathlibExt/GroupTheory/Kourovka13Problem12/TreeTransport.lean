/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.SimpleGraph.GraphAction
import Mathlib.Tactic.Group

/-!
# Comparing trees with matching quotient data
-/

@[expose] public section

namespace MathlibExt.GroupTheory.Kourovka13Problem12Wanted.Internal

open SimpleGraph MulAction CerednikDrinfeld.Mumford

universe u v w

variable {G : Type u} [Group G] {X : Type v} {Y : Type w}
    {T : SimpleGraph X} {U : SimpleGraph Y}

/- Every group-valued reversible labeling of the edges of a tree integrates to a
vertex potential, normalized at a prescribed root. -/
theorem tree_potential (hT : T.IsTree) (r : X) (w : X → X → G)
    (hw : ∀ x y, T.Adj x y → w y x = (w x y)⁻¹) :
    ∃ p : X → G, p r = 1 ∧ ∀ x y, T.Adj x y → p y = p x * w x y := by
  choose path hp using fun x => hT.connected.exists_isPath r x
  let v (x) := ((path x).darts.map fun d => w d.fst d.snd).prod
  have hc (x y : X) (h : T.Adj x y) (he : path y = (path x).concat h) :
      v y = v x * w x y := by
    unfold v
    rw [he, Walk.darts_concat, List.concat_eq_append, List.map_append, List.prod_append]
    simp
  refine ⟨fun x => (v r)⁻¹ * v x, inv_mul_cancel _, fun x y h => ?_⟩
  change (v r)⁻¹ * v y = (v r)⁻¹ * v x * w x y
  rw [mul_assoc, mul_right_inj]
  by_cases hy : y ∈ (path x).support
  · have he := hc y x h.symm (hT.isAcyclic.path_concat (hp y) (hp x) h.symm hy)
    rw [he, hw x y h, inv_mul_cancel_right]
  have hx := hT.isAcyclic.mem_support_of_ne_mem_support_of_adj_of_isPath (hp y) (hp x) h.symm hy
  exact hc x y h (hT.isAcyclic.path_concat (hp x) (hp y) h hx)

/- The quotient graph with vertex groups and the graphs of the identifications of
incident subgroups. Each unoriented edge has one index in `D`. -/
structure TreePattern (G : Type u) [Group G] (I D : Type*) where
  /- Vertex subgroups, with chosen representatives. -/
  V : I → Subgroup G
  /- Initial vertex. -/
  src : D → I
  /- Final vertex. -/
  dst : D → I
  /- The subgroup relation at an edge, expressed in the two endpoint subgroups. -/
  slide : D → Set (G × G)

namespace TreePattern

variable {I D : Type*} {P : TreePattern G I D} [MulAction G X] [MulAction G Y]

/- Representatives realizing a quotient pattern with disjoint source and destination orbits.
Each edge runs from a source to a destination and has a unique edge index. -/
structure Chart (P : TreePattern G I D) (T : SimpleGraph X) [MulAction G X] where
  /- Vertex representatives. -/
  q : I → X
  /- Transporters between the chosen representatives. -/
  t : D → G
  /- The representatives cover the vertex set. -/
  cover : ∀ x : X, ∃ i, ∃ g : G, x = g • q i
  /- Distinct representatives belong to different orbits. -/
  distinct : ∀ i j (g h : G), g • q i = h • q j → i = j
  /- The chosen vertex groups are exactly the stabilizers. -/
  stab : ∀ i, stabilizer G (q i) = P.V i
  /- Every transported pair is an edge. -/
  edge : ∀ d (g : G), T.Adj (g • q (P.src d)) ((g * t d) • q (P.dst d))
  /- Every edge is a translate of one of the displayed edges, up to reversal. -/
  edges : ∀ x y, T.Adj x y → ∃ d, ∃ g : G,
    (x = g • q (P.src d) ∧ y = (g * t d) • q (P.dst d)) ∨
    (y = g • q (P.src d) ∧ x = (g * t d) • q (P.dst d))
  /- No source vertex belongs to any destination orbit. -/
  oriented : ∀ d e (g h : G), g • q (P.src d) ≠ (h * t e) • q (P.dst e)
  /- The edge index is unique. -/
  unique : ∀ d e (g h : G), g • q (P.src d) = h • q (P.src e) →
    (g * t d) • q (P.dst d) = (h * t e) • q (P.dst e) → d = e
  /- The relation records precisely which pairs conjugate across each edge. -/
  sliding : ∀ d x y, (x, y) ∈ P.slide d ↔ x ∈ P.V (P.src d) ∧ y ∈ P.V (P.dst d) ∧
    x * t d = t d * y

namespace Chart

variable (A : P.Chart T) (B : P.Chart U)

private lemma same (i : I) (g h : G) : g • A.q i = h • A.q i ↔ g⁻¹ * h ∈ P.V i := by
  rw [← A.stab, mem_stabilizer_iff, mul_smul, inv_smul_eq_iff, eq_comm]

private def Forward (x y : X) (v : G) : Prop :=
  ∃ (d : D) (g : G), x = g • A.q (P.src d) ∧ y = (g * A.t d) • A.q (P.dst d) ∧
    v * (g * A.t d) = g * B.t d

private lemma forward_unique {x y : X} {v w : G} (hv : A.Forward B x y v)
    (hw : A.Forward B x y w) : v = w := by
  obtain ⟨d, g, rfl, rfl, hv⟩ := hv
  obtain ⟨e, h, hx, hy, hw⟩ := hw
  obtain rfl := A.unique d e g h hx hy
  let a := g⁻¹ * h
  let b := (g * A.t d)⁻¹ * (h * A.t d)
  have hs : (a, b) ∈ P.slide d := by
    refine (A.sliding d a b).mpr ⟨(A.same _ _ _).mp hx, (A.same _ _ _).mp hy, ?_⟩
    unfold a b
    group
  have eq := ((B.sliding d a b).mp hs).2.2
  apply mul_right_cancel (b := h * A.t d)
  calc v * (h * A.t d) = v * (g * A.t d) * b := by unfold b; group
    _ = g * (a * B.t d) := by rw [hv, mul_assoc, eq]
    _ = w * (h * A.t d) := by rw [hw]; unfold a; group

private lemma forward_excludes_reverse {x y : X} {v w : G} (hv : A.Forward B x y v)
    (hw : A.Forward B y x w) : False := by
  obtain ⟨d, g, rfl, rfl, -⟩ := hv
  obtain ⟨e, h, -, hh, -⟩ := hw
  exact A.oriented d e g h hh

private lemma weights : ∃ w : X → X → G,
    (∀ x y, T.Adj x y → w y x = (w x y)⁻¹) ∧ ∀ d (g : G),
      w (g • A.q (P.src d)) ((g * A.t d) • A.q (P.dst d)) * (g * A.t d) = g * B.t d := by
  classical
  let W (x y : X) (v : G) := A.Forward B x y v ∨ A.Forward B y x v⁻¹
  have huniq {x y : X} {v w : G} (hv : W x y v) (hw : W x y w) : v = w := by
    rcases hv with h | h <;> rcases hw with k | k
    · exact A.forward_unique B h k
    · exact (A.forward_excludes_reverse B h k).elim
    · exact (A.forward_excludes_reverse B k h).elim
    · exact inv_injective (A.forward_unique B h k)
  have hex (x y : X) : ∃ v, T.Adj x y → W x y v := by
    by_cases h : T.Adj x y
    · obtain ⟨d, g, hxy⟩ := A.edges x y h
      let v := g * B.t d * (g * A.t d)⁻¹
      have hv : v * (g * A.t d) = g * B.t d := inv_mul_cancel_right _ _
      rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨v, fun _ => Or.inl ⟨d, g, rfl, rfl, hv⟩⟩
      · exact ⟨v⁻¹, fun _ => Or.inr ⟨d, g, rfl, rfl, by rw [inv_inv]; exact hv⟩⟩
    exact ⟨1, fun he => (h he).elim⟩
  choose w hw using hex
  refine ⟨w, ?_, ?_⟩
  · intro x y h
    apply huniq (hw _ _ h.symm)
    rcases hw _ _ h with hv | hv
    · right; rw [inv_inv]; exact hv
    · exact Or.inl hv
  intro d g
  have hh := hw _ _ (A.edge d g)
  have he := huniq hh (v := w _ _) (w := g * B.t d * (g * A.t d)⁻¹)
    (Or.inl ⟨d, g, rfl, rfl, inv_mul_cancel_right _ _⟩)
  rw [he, inv_mul_cancel_right]

private structure Frame (i₀ : I) where
  val : I → G → G
  init : val i₀ 1 = 1
  vertex : ∀ i g h, h ∈ P.V i → val i (g * h) = val i g * h
  transport : ∀ d g, val (P.dst d) (g * A.t d) = val (P.src d) g * B.t d

private lemma hasFrame (ht : T.IsTree) (i₀ : I) : Nonempty (A.Frame B i₀) := by
  obtain ⟨w, hw, he⟩ := A.weights B
  obtain ⟨p, hp, hstep⟩ := tree_potential ht (A.q i₀) w hw
  refine ⟨⟨fun i g => p (g • A.q i) * g, by simp [hp], ?_, ?_⟩⟩
  · intro i g h hh
    have hfix : h • A.q i = A.q i := mem_stabilizer_iff.mp (by rwa [A.stab])
    rw [mul_smul, hfix, mul_assoc]
  · intro d g
    rw [hstep _ _ (A.edge d g), mul_assoc, he, mul_assoc]

private lemma induction (ht : T.IsTree) (i₀ : I) (C : I → G → Prop) (h0 : C i₀ 1)
    (hv : ∀ i g h, h ∈ P.V i → (C i g ↔ C i (g * h)))
    (he : ∀ d g, C (P.src d) g ↔ C (P.dst d) (g * A.t d)) (i : I) (g : G) : C i g := by
  let R (x : X) := ∀ j (h : G), x = h • A.q j → C j h
  have hr (j : I) (h : G) (k : C j h) : R (h • A.q j) := by
    intro l t hl
    obtain rfl := A.distinct j l h t hl
    simpa using (hv j h _ ((A.same j h t).mp hl)).mp k
  have hs : R (A.q i₀) := by simpa using hr i₀ 1 h0
  have step (x y : X) (hxy : T.Adj x y) (hx : R x) : R y := by
    obtain ⟨d, a, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := A.edges x y hxy
    · exact hr _ _ ((he d a).mp (hx _ _ rfl))
    · exact hr _ _ ((he d a).mpr (hx _ _ rfl))
  have all (x : X) : R x := by
    have h := (reachable_iff_reflTransGen _ _).mp (ht.connected (A.q i₀) x)
    induction h with
    | refl => exact hs
    | tail _ h ih => exact step _ _ h ih
  exact all _ i g rfl

namespace Frame

variable {A B} {i₀ : I}

private lemma mul (F : Frame A B i₀) (ht : T.IsTree) (g : G) (i : I) (h : G) :
    F.val i (g * h) = F.val i₀ g * F.val i h := by
  refine A.induction ht i₀ (fun i h => F.val i (g * h) = F.val i₀ g * F.val i h)
    (by simp [F.init]) ?_ ?_ i h
  · intro j k u hu
    rw [← mul_assoc, F.vertex _ _ _ hu, F.vertex _ _ _ hu, ← mul_assoc, mul_right_cancel_iff]
  intro d k
  rw [← mul_assoc, F.transport, F.transport, ← mul_assoc, mul_right_cancel_iff]

private lemma inverse (F : Frame A B i₀) (ht : T.IsTree) (L : B.Frame A i₀) (i : I) (g : G) :
    L.val i (F.val i g) = g := by
  refine A.induction ht i₀ (fun j h => L.val j (F.val j h) = h) (by rw [F.init, L.init]) ?_ ?_ i g
  · intro j h u hu
    rw [F.vertex _ _ _ hu, L.vertex _ _ _ hu, mul_right_cancel_iff]
  intro d h
  rw [F.transport, L.transport, mul_right_cancel_iff]

private lemma descends (F : Frame A B i₀) :
    ∃ f : X → Y, ∀ i (g : G), f (g • A.q i) = F.val i g • B.q i := by
  choose idx r hr using A.cover
  let f (x : X) := F.val (idx x) (r x) • B.q (idx x)
  refine ⟨f, ?_⟩
  intro i g
  generalize h : g • A.q i = x
  have hi := A.distinct i (idx x) g (r x) (h.trans (hr x))
  subst i
  have he := (A.same _ _ _).mp (h.trans (hr x))
  have hs := F.vertex _ g _ he
  rw [mul_inv_cancel_left] at hs
  unfold f
  rw [hs, mul_smul]
  have hx : (g⁻¹ * r x) • B.q (idx x) = B.q (idx x) :=
    mem_stabilizer_iff.mp (by rwa [B.stab])
  rw [hx]

end Frame

include A B in
/- Trees with the same quotient data admit an equivariant isomorphism after changing
the action by an automorphism of the group. -/
theorem transport (ht : T.IsTree) (hu : U.IsTree) :
    ∃ (φ : MulAut G) (f : X → Y), Function.Bijective f ∧
      (∀ (g : G) (x : X), f (g • x) = φ g • f x) ∧
      ∀ x y, T.Adj x y → U.Adj (f x) (f y) := by
  obtain ⟨x⟩ := ht.connected.nonempty
  obtain ⟨i₀, _, _⟩ := A.cover x
  obtain ⟨F⟩ := A.hasFrame B ht i₀
  obtain ⟨L⟩ := B.hasFrame A hu i₀
  let φ : MulAut G :=
    { toFun := F.val i₀
      invFun := L.val i₀
      left_inv := F.inverse ht L i₀
      right_inv := L.inverse hu F i₀
      map_mul' := fun g h => F.mul ht g i₀ h }
  obtain ⟨f, hf⟩ := F.descends
  obtain ⟨l, hl⟩ := L.descends
  refine ⟨φ, f, Function.bijective_iff_has_inverse.mpr ⟨l, ?_, ?_⟩, ?_, ?_⟩
  · intro x
    obtain ⟨i, g, rfl⟩ := A.cover x
    rw [hf, hl, F.inverse ht L]
  · intro y
    obtain ⟨i, g, rfl⟩ := B.cover y
    rw [hl, hf, L.inverse hu F]
  · intro g x
    obtain ⟨i, h, rfl⟩ := A.cover x
    rw [← mul_smul, hf, hf, F.mul ht, mul_smul]
    rfl
  intro x y hxy
  obtain ⟨d, g, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := A.edges x y hxy
  · rw [hf, hf, F.transport]; exact B.edge _ _
  · rw [hf, hf, F.transport]; exact (B.edge _ _).symm

end Chart

end TreePattern

end MathlibExt.GroupTheory.Kourovka13Problem12Wanted.Internal
