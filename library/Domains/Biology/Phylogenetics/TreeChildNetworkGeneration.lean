/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Phylogenetics.TreeChildNetworkGrowth

/-!
# Rotation after reticulation insertion

The parent and sibling of the largest leaf identify a unique local case. Suppression recovers
an input adjacency relation from its marked extension. For a rotation at a pair of edges we
characterize all resulting paths between old vertices and identify exactly which reticulate arcs
obstruct parent incomparability. Here strict ancestry excludes paths of length zero.

The operation specifications follow the ATLAS roadmap, which attributes the generation theorems
to Zhang. For a rotation of the old head $a$, the changed old-vertex ancestry is $x < y$ or
$(x < b \land a \le y)$ in the original graph.

Source: [ATLAS, *Unique generation of tree-child and normal networks by leaf and reticulation
insertion* (Operations and both generation theorems)][atlasTreeChildGeneration].

Source: [L. Zhang, *Generating normal networks via leaf insertion and nearest neighbor interchange*
(Theorems 1 and 2) (not read; unverified)][zhang2019generating].
-/

@[expose] public section

namespace Domains.Biology.Phylogenetics.TreeChildNetworkGeneration

open Relation

/-- **Vertices after straddling two edges.** The enlarged vertex set is the disjoint union
$V \sqcup \{w_1,w_2,r,\ell\}$ of the old vertices, the two subdivision points, the new
reticulation and the new leaf.

Source: [ATLAS, *Unique generation of tree-child and normal networks by leaf and reticulation
insertion* (Theorem (normal networks))][atlasTreeChildGeneration]. -/
inductive Straddle (V : Type*) where
  /-- **Retained vertex.** The inclusion sends $v\in V$ to its old copy.

Source: [ATLAS, *Unique generation of tree-child and normal networks by leaf and reticulation
insertion* (Operations)][atlasTreeChildGeneration]. -/
  | old (v : V)
  /-- **First subdivision.** The new vertex is $w_1$.

Source: [ATLAS, *Unique generation of tree-child and normal networks by leaf and reticulation
insertion* (Operations)][atlasTreeChildGeneration]. -/
  | first
  /-- **Second subdivision.** The new vertex is $w_2$.

Source: [ATLAS, *Unique generation of tree-child and normal networks by leaf and reticulation
insertion* (Operations)][atlasTreeChildGeneration]. -/
  | second
  /-- **New reticulation.** The new vertex is $r$.

Source: [ATLAS, *Unique generation of tree-child and normal networks by leaf and reticulation
insertion* (Operations)][atlasTreeChildGeneration]. -/
  | hybrid
  /-- **New leaf.** The new vertex is $\ell$.

Source: [ATLAS, *Unique generation of tree-child and normal networks by leaf and reticulation
insertion* (Operations)][atlasTreeChildGeneration]. -/
  | leaf
  deriving DecidableEq

open Straddle

/-- **Rotation onto the first edge.** Let $E$ be the old arc set, $P_z=\{x:(x,z)\in E\}$, and
$B=\{(x,y)\in E:y\notin\{a,b\}\}\cup(P_a\times\{w_1\})\cup(P_b\times\{w_2\})$.
Rotating the first old child $a$ below $r$ gives
$E'=B\cup\{(w_1,\ell),(w_1,r),(w_2,b),(w_2,r),(r,a)\}$.

Source: [ATLAS, *Unique generation of tree-child and normal networks by leaf and reticulation
insertion* (Theorem (tree-child networks))][atlasTreeChildGeneration]. -/
def rotated {V : Type*} (G : Digraph V) (a b : V) : Digraph (Straddle V) where
  Adj
    | old x, old y => G.Adj x y ∧ y ≠ a ∧ y ≠ b
    | old x, first => G.Adj x a
    | old x, second => G.Adj x b
    | first, hybrid | first, leaf | second, hybrid => True
    | second, old y => y = b
    | hybrid, old y => y = a
    | _, _ => False

/-- **Straddling insertion.** For old heads $a,b$, set $P_z=\{x:(x,z)\in E\}$ and
$B=\{(x,y)\in E:y\notin\{a,b\}\}\cup(P_a\times\{w_1\})\cup(P_b\times\{w_2\})$.
The new reticulation has parents $w_1,w_2$ and child $\ell$:
$E'=B\cup\{(w_1,a),(w_2,b),(w_1,r),(w_2,r),(r,\ell)\}$.

Source: [ATLAS, *Unique generation of tree-child and normal networks by leaf and reticulation
insertion* (Operations)][atlasTreeChildGeneration]. -/
def retInsertPair {V : Type*} (G : Digraph V) (a b : V) : Digraph (Straddle V) where
  Adj
    | old x, old y => G.Adj x y ∧ y ≠ a ∧ y ≠ b
    | old x, first => G.Adj x a
    | old x, second => G.Adj x b
    | first, old y => y = a
    | second, old y => y = b
    | first, hybrid | second, hybrid | hybrid, leaf => True
    | _, _ => False

/-- **Exchange of children with unique incoming arcs.** For two children $a,b$ of indegree one,
exchange the heads of the two arcs entering them: $E'(x,y)=E(x,(a\ b)y)$, where $(a\ b)$
is the transposition. A child rotation exchanges the unique child of the reticulation and the
nonreticulate child of the chosen parent, when that parent is not above the opposite parent.

Source: [ATLAS, *Unique generation of tree-child and normal networks by leaf and reticulation
insertion* (Operations)][atlasTreeChildGeneration]. -/
def exchangeChildren {V : Type*} (G : Digraph V) (a b : V) : Digraph V where
  Adj x y := (y = a ∧ G.Adj x b) ∨ (y = b ∧ G.Adj x a) ∨ (y ≠ a ∧ y ≠ b ∧ G.Adj x y)

/-- **Subdivision and pendant leaf.** Write $E$ for the old arcs and $P_a=\{x:(x,a)\in E\}$ for
the parents of the old head $a$. With subdivision vertex $w$ and new leaf $\ell$, the arc set is
$E'=\{(x,y)\in E:y\ne a\}\cup(P_a\times\{w\})\cup\{(w,a),(w,\ell)\}$.

Source: [ATLAS, *Unique generation of tree-child and normal networks by leaf and reticulation
insertion* (Operations)][atlasTreeChildGeneration]. -/
def leafInsert {V : Type*} (G : Digraph V) (a : V) : Digraph (Option (Option V)) where
  Adj
    | some (some x), some (some y) => G.Adj x y ∧ y ≠ a
    | some (some x), some none => G.Adj x a
    | some none, some (some y) => y = a
    | some none, none => True
    | _, _ => False

/-- **Reticulation on one edge.** For old head $a$ with parent set $P_a$, two successive
subdivision points $w_1,w_2$ both feed the new reticulation $r$. Set
$B=\{(x,y)\in E:y\ne a\}\cup(P_a\times\{w_1\})$. The resulting arc set is
$E'=B\cup\{(w_1,w_2),(w_2,a),(w_1,r),(w_2,r),(r,\ell)\}$.

Source: [ATLAS, *Unique generation of tree-child and normal networks by leaf and reticulation
insertion* (Operations)][atlasTreeChildGeneration]. -/
def retInsertOne {V : Type*} (G : Digraph V) (a : V) : Digraph (Straddle V) where
  Adj
    | old x, old y => G.Adj x y ∧ y ≠ a
    | old x, first => G.Adj x a
    | first, second | first, hybrid | second, hybrid | hybrid, leaf => True
    | second, old y => y = a
    | _, _ => False

/-- **Suppress a marked leaf insertion.**
Delete $w,\ell$. For old endpoints $x,y$, the reduced adjacency
relation is $E'(x,y)\iff H(x,y)\lor(H(x,w)\land H(w,y))$: a path through the suppressed fork
becomes a single arc.

Source: [ATLAS, *Unique generation of tree-child and normal networks by leaf and reticulation
insertion* (Expansion)][atlasTreeChildGeneration]. -/
def suppressFork {V : Type*} (H : Digraph (Option (Option V))) : Digraph V where
  Adj x y := H.Adj (some (some x)) (some (some y)) ∨
    H.Adj (some (some x)) (some none) ∧ H.Adj (some none) (some (some y))

/-- **Suppress the marked reticulation neighborhood.**
Delete $w_1,w_2,r,\ell$. For a retained vertex $y$, put
$C_i(y)\iff H(w_i,y)\lor(H(w_i,\ell)\land H(r,y))$. This recovers the old child even after a
rotation. For retained $x,y$, the reduced adjacency is
$E'(x,y)\iff H(x,y)\lor\bigvee_{(i,j)\in\{(1,2),(2,1)\}}
\bigl(H(x,w_i)\land(C_i(y)\lor(H(w_i,w_j)\land C_j(y)))\bigr)$.
The last term splices both subdivision points when they lie on one edge.

Source: [ATLAS, *Unique generation of tree-child and normal networks by leaf and reticulation
insertion* (Expansion)][atlasTreeChildGeneration]. -/
def suppressReticulation {V : Type*} (H : Digraph (Straddle V)) : Digraph V where
  Adj x y :=
    let child (w : Straddle V) := H.Adj w (old y) ∨ H.Adj w leaf ∧ H.Adj hybrid (old y)
    H.Adj (old x) (old y) ∨
      H.Adj (old x) first ∧ (child first ∨ H.Adj first second ∧ child second) ∨
      H.Adj (old x) second ∧ (child second ∨ H.Adj second first ∧ child first)

variable {V : Type*} {G : Digraph V} {a b : V}

/-- **Leaf insertion has a left inverse.** Suppressing its marked fork gives exactly the
original adjacency relation: $D(L(G,a))=G$.

Source: [ATLAS, *Unique generation of tree-child and normal networks by leaf and reticulation
insertion* (Theorem (tree-child networks))][atlasTreeChildGeneration]. -/
theorem suppress_leafInsert : suppressFork (leafInsert G a) = G := by
  ext x y
  by_cases he : y = a <;> simp_all [suppressFork, leafInsert]

/-- **Reticulation insertion has a left inverse on marked graphs.** With the new vertices
marked, the same suppression map recovers $G$ from a single-edge insertion, with or without its
rotation, and from a straddling insertion, with or without rotation onto the first head.

Source: [ATLAS, *Unique generation of tree-child and normal networks by leaf and reticulation
insertion* (Theorem (tree-child networks))][atlasTreeChildGeneration]. -/
theorem suppress_retInsert (a b : V) :
    suppressReticulation (retInsertOne G a) = G ∧
    suppressReticulation (exchangeChildren (retInsertOne G a) (old a) leaf) = G ∧
    suppressReticulation (retInsertPair G a b) = G ∧ suppressReticulation (rotated G a b) = G := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ext x y <;> by_cases h₁ : y = a <;> by_cases h₂ : y = b <;>
    simp_all [suppressReticulation, retInsertOne, exchangeChildren, retInsertPair,
      rotated]

/-- **Straddling insertion followed by rotation.** Exchanging $a$ and the new leaf after
insertion on distinct heads is exactly the graph with $r\to a$ and $w_1\to\ell$.

Source: [ATLAS, *Unique generation of tree-child and normal networks by leaf and reticulation
insertion* (Theorem (tree-child networks))][atlasTreeChildGeneration]. -/
theorem exchange_retInsertPair (hne : a ≠ b) :
    exchangeChildren (retInsertPair G a b) (old a) leaf = rotated G a b := by
  ext u v
  cases u <;> cases v <;> simp_all [rotated, retInsertPair, exchangeChildren]
  grind

private def fromFirst (G : Digraph V) (a b : V) : Straddle V → Prop
  | old y => ReflTransGen G.Adj a y
  | first => TransGen G.Adj a a
  | second => TransGen G.Adj a b
  | hybrid | leaf => True

private theorem fromFirst_step {s t : Straddle V} (h : fromFirst G a b s)
    (he : (retInsertPair G a b).Adj s t) : fromFirst G a b t := by
  cases s <;> cases t <;> simp_all [fromFirst, retInsertPair] <;>
    grind [TransGen.tail', TransGen.to_reflTransGen]

private theorem fromFirst_path {t : Straddle V} (h : TransGen (retInsertPair G a b).Adj first t) :
    fromFirst G a b t := by
  induction h with
  | @single t he =>
    cases t <;> simp_all [fromFirst, retInsertPair, ReflTransGen.refl]
  | tail _ he ih => exact fromFirst_step ih he

private theorem liftPairEdge {x y : V} (h : G.Adj x y) :
    TransGen (retInsertPair G a b).Adj (old x) (old y) := by
  by_cases h₁ : y = a
  · subst y
    exact (TransGen.single (r := (retInsertPair G a b).Adj) (a := old x) (b := first) h).tail rfl
  by_cases h₂ : y = b
  · subst y
    exact (TransGen.single (r := (retInsertPair G a b).Adj) (a := old x) (b := second) h).tail rfl
  exact .single ⟨h, h₁, h₂⟩

private theorem liftPairWalk {x y : V} (h : ReflTransGen G.Adj x y) :
    ReflTransGen (retInsertPair G a b).Adj (old x) (old y) := by
  induction h with
  | refl => exact .refl
  | tail _ he ih => exact ih.trans (liftPairEdge he).to_reflTransGen

/-- **Rotation uses the heads of the original edges.** After straddling insertion,
$w_1<w_2$ holds precisely when $a<b$ holds before insertion. Thus the parent at $a$ is eligible
for rotation precisely when $a$ is not a strict ancestor of $b$.

Source: [ATLAS, *Unique generation of tree-child and normal networks by leaf and reticulation
insertion* (Theorem (tree-child networks))][atlasTreeChildGeneration]. -/
theorem subdivision_ancestry_iff :
    TransGen (retInsertPair G a b).Adj first second ↔ TransGen G.Adj a b := by
  refine ⟨fun hp => fromFirst_path hp, ?_⟩
  intro hp
  obtain ⟨u, hau, hub⟩ := TransGen.tail'_iff.mp hp
  have hwa : (retInsertPair G a b).Adj first (old a) := rfl
  have hu₂ : (retInsertPair G a b).Adj (old u) second := hub
  exact (TransGen.head' hwa (liftPairWalk hau)).tail hu₂

private theorem liftEdge {x y : V} (h : G.Adj x y) :
    TransGen (rotated G a b).Adj (old x) (old y) := by
  by_cases h₁ : y = a
  · subst y
    exact ((TransGen.single (b := first) h).tail (show (rotated G a b).Adj first hybrid from
      trivial)).tail rfl
  by_cases h₂ : y = b
  · subst y
    exact (TransGen.single (r := (rotated G a b).Adj) (a := old x) (b := second) h).tail rfl
  exact .single ⟨h, h₁, h₂⟩

private def endpoint (G : Digraph V) (a b x : V) : Straddle V → Prop
  | old y => TransGen G.Adj x y ∨ TransGen G.Adj x b ∧ ReflTransGen G.Adj a y
  | first | leaf => TransGen G.Adj x a
  | second => TransGen G.Adj x b
  | hybrid => TransGen G.Adj x a ∨ TransGen G.Adj x b

private theorem endpoint_of_step {x : V} {z : Straddle V} (h : (rotated G a b).Adj (old x) z) :
    endpoint G a b x z := by
  cases z <;> simp_all [endpoint, rotated, TransGen.single]

private theorem endpoint_step (hacy : ¬ TransGen G.Adj a a) {x : V} {z t : Straddle V}
    (hp : endpoint G a b x z) (he : (rotated G a b).Adj z t) : endpoint G a b x t := by
  cases z <;> cases t <;> simp_all [endpoint, rotated] <;>
    grind [TransGen.tail']

private theorem endpoint_of_path (hacy : ¬ TransGen G.Adj a a) {x : V} {z : Straddle V}
    (hp : TransGen (rotated G a b).Adj (old x) z) : endpoint G a b x z := by
  induction hp with
  | single he => exact endpoint_of_step he
  | tail _ he ih => exact endpoint_step hacy ih he

private theorem liftPath {x y : V} (hp : TransGen G.Adj x y) :
    TransGen (rotated G a b).Adj (old x) (old y) := by
  induction hp with
  | single he => exact liftEdge he
  | tail _ he ih => exact ih.trans (liftEdge he)

private theorem liftWalk {x y : V} (hp : ReflTransGen G.Adj x y) :
    ReflTransGen (rotated G a b).Adj (old x) (old y) := by
  obtain he | hp := reflTransGen_iff_eq_or_transGen.mp hp
  · rw [he]
  exact (liftPath hp).to_reflTransGen

private theorem newRoute {x y : V} (hb : TransGen G.Adj x b) (ha : ReflTransGen G.Adj a y) :
    TransGen (rotated G a b).Adj (old x) (old y) := by
  obtain ⟨p, hxp, hpb⟩ := TransGen.tail'_iff.mp hb
  have h₂ : (rotated G a b).Adj (old p) second := hpb
  have hr : (rotated G a b).Adj second hybrid := trivial
  have h₁ : (rotated G a b).Adj hybrid (old a) := rfl
  exact (((TransGen.tail' (liftWalk hxp) h₂).tail hr).tail h₁).trans_left (liftWalk ha)

/-- **Ancestry after a rotation.** Write $<$ and $\leq$ for positive-length and reflexive
reachability in the original graph. When $a$ lies on no directed cycle, the rotated graph has
$x<'y$ between old vertices exactly when $x<y$ or $x<b$ and $a\leq y$.

Source: [ATLAS, *Unique generation of tree-child and normal networks by leaf and reticulation
insertion* (Theorem (normal networks))][atlasTreeChildGeneration]. -/
theorem rotated_ancestry_iff (hacy : ¬ TransGen G.Adj a a) {x y : V} :
    TransGen (rotated G a b).Adj (old x) (old y) ↔
      TransGen G.Adj x y ∨ TransGen G.Adj x b ∧ ReflTransGen G.Adj a y :=
  ⟨fun h => endpoint_of_path hacy h, fun h => h.elim liftPath (fun p => newRoute p.1 p.2)⟩

private theorem fresh_walk_to_site {s t : Straddle V} (ht : t = first ∨ t = second)
    (ha : ¬ ReflTransGen (rotated G a b).Adj (old a) t)
    (hb : ¬ ReflTransGen (rotated G a b).Adj (old b) t)
    (h : ReflTransGen (rotated G a b).Adj s t) : s = t ∨ ∃ x, s = old x := by
  induction h using ReflTransGen.head_induction_on with
  | refl => exact Or.inl rfl
  | @head s u he hu ih =>
    cases s <;> cases u <;> simp_all [rotated] <;> grind

private theorem separated_sites (hac : ∀ x, ¬ TransGen G.Adj x x)
    (hab : ¬ TransGen G.Adj a b) (hba : ¬ TransGen G.Adj b a) :
    (¬ TransGen (rotated G a b).Adj first second) ∧
      ¬ TransGen (rotated G a b).Adj second first := by
  have ban {x : V} {t : Straddle V} (hx : x = a ∨ x = b) (ht : t = first ∨ t = second) :
      ¬ ReflTransGen (rotated G a b).Adj (old x) t := by
    intro hw
    obtain he | hp := reflTransGen_iff_eq_or_transGen.mp hw
    · grind
    have hend := endpoint_of_path (hac a) hp
    rcases ht with rfl | rfl <;> simp [endpoint] at hend <;> grind
  constructor <;> intro hp
  · have hor := fresh_walk_to_site (Or.inr rfl) (ban (.inl rfl) (.inr rfl))
      (ban (.inr rfl) (.inr rfl)) hp.to_reflTransGen
    simp at hor
  · have hor := fresh_walk_to_site (Or.inl rfl) (ban (.inl rfl) (.inl rfl))
      (ban (.inr rfl) (.inl rfl)) hp.to_reflTransGen
    simp at hor

/-- **Incomparability of parents.** Write $x<z$ for a path of positive length. The condition is
$\operatorname{Sep}(G)\iff\forall x,z,y,\ (G(x,y)\land G(z,y)\land x\ne z)\Rightarrow x\not<z$.
Both orders of the parents are tested. On tree-child networks this is normality.

Source: [ATLAS, *Unique generation of tree-child and normal networks by leaf and reticulation
insertion* (Theorem (normal networks))][atlasTreeChildGeneration]. -/
def Separated (G : Digraph V) : Prop :=
  ∀ x z y, G.Adj x y → G.Adj z y → x ≠ z → ¬ TransGen G.Adj x z

/-- **Obstructing reticulate edge.**
With $<$ denoting strict ancestry, the forbidden configuration is
$O_G(a,b)\iff\exists x,y,z,\ G(x,y)\land G(z,y)\land x\ne z\land a<y\land x\not<a\land x<b$.
Here $(x,y)$ is the reticulate arc and $z$ its other parent in a binary network.

Source: [ATLAS, *Unique generation of tree-child and normal networks by leaf and reticulation
insertion* (Theorem (normal networks))][atlasTreeChildGeneration]. -/
def Obstructed (G : Digraph V) (a b : V) : Prop :=
  ∃ x y z, G.Adj x y ∧ G.Adj z y ∧ x ≠ z ∧ TransGen G.Adj a y ∧
    ¬ TransGen G.Adj x a ∧ TransGen G.Adj x b

private theorem oldParent {p : Straddle V} {t : V} (hp : (rotated G a b).Adj p (old t)) :
    (p = hybrid ∧ t = a) ∨ (p = second ∧ t = b) ∨
      ∃ x, p = old x ∧ G.Adj x t ∧ t ≠ a ∧ t ≠ b := by
  cases p <;> simp_all [rotated]

private theorem firstParent {p : Straddle V} (hp : (rotated G a b).Adj p first) :
    ∃ x, p = old x ∧ G.Adj x a := by
  cases p <;> simp_all [rotated]

private theorem secondParent {p : Straddle V} (hp : (rotated G a b).Adj p second) :
    ∃ x, p = old x ∧ G.Adj x b := by
  cases p <;> simp_all [rotated]

private theorem classifyParents (ha : ∀ x z, G.Adj x a → G.Adj z a → x = z)
    (hb : ∀ x z, G.Adj x b → G.Adj z b → x = z) (hne : a ≠ b) {p q y : Straddle V}
    (hp : (rotated G a b).Adj p y) (hq : (rotated G a b).Adj q y) (hpq : p ≠ q) :
    (p = first ∧ q = second) ∨ (p = second ∧ q = first) ∨
      ∃ x z t, p = old x ∧ q = old z ∧ y = old t ∧ G.Adj x t ∧ G.Adj z t := by
  cases y with
  | old t =>
    have pp := oldParent hp
    have pq := oldParent hq
    grind
  | first =>
    obtain ⟨x, rfl, hx⟩ := firstParent hp
    obtain ⟨z, rfl, hz⟩ := firstParent hq
    exact (hpq (congrArg old (ha x z hx hz))).elim
  | second =>
    obtain ⟨x, rfl, hx⟩ := secondParent hp
    obtain ⟨z, rfl, hz⟩ := secondParent hq
    exact (hpq (congrArg old (hb x z hx hz))).elim
  | hybrid => cases p <;> cases q <;> simp_all [rotated]
  | leaf => cases p <;> cases q <;> simp_all [rotated]

/-- **Forbidden rotation criterion.** Suppose the original digraph is acyclic, distinct parents
of any vertex are incomparable, and the two distinct heads $a,b$ are incomparable and each has
at most one parent. After insertion across these heads and rotation of $a$ below the new
reticulation, distinct parents remain incomparable if and only if no reticulate arc
$x\to y$ has $a<y$, $x\not<a$, and $x<b$.

Source: [ATLAS, *Unique generation of tree-child and normal networks by leaf and reticulation
insertion* (Theorem (normal networks))][atlasTreeChildGeneration]. -/
theorem rotated_separated_iff (hacy : ∀ x, ¬ TransGen G.Adj x x) (hn : Separated G)
    (ha : ∀ x z, G.Adj x a → G.Adj z a → x = z) (hb : ∀ x z, G.Adj x b → G.Adj z b → x = z)
    (hne : a ≠ b) (hab : ¬ TransGen G.Adj a b) (hba : ¬ TransGen G.Adj b a) :
    Separated (rotated G a b) ↔ ¬ Obstructed G a b := by
  constructor
  · rintro h ⟨x, y, z, hxy, hzy, hxz, hay, _, hxb⟩
    have hya : y ≠ a := fun he => hxz (ha x z (he ▸ hxy) (he ▸ hzy))
    have hyb : y ≠ b := fun he => hxz (hb x z (he ▸ hxy) (he ▸ hzy))
    obtain ⟨w, haw, hwy⟩ := TransGen.tail'_iff.mp hay
    have hxw : x ≠ w := fun he => hab (TransGen.trans_right haw (he ▸ hxb))
    exact h (old x) (old w) (old y) ⟨hxy, hya, hyb⟩ ⟨hwy, hya, hyb⟩ (by simpa using hxw)
      (newRoute hxb haw)
  · intro h p q y hp hq hpq hpath
    obtain hs | hs | ⟨x, z, t, rfl, rfl, rfl, hxt, hzt⟩ := classifyParents ha hb hne hp hq hpq
    · obtain ⟨rfl, rfl⟩ := hs
      exact (separated_sites hacy hab hba).1 hpath
    · obtain ⟨rfl, rfl⟩ := hs
      exact (separated_sites hacy hab hba).2 hpath
    · have hxz : x ≠ z := by simpa using hpq
      have hnot := hn x z t hxt hzt hxz
      obtain hprior | ⟨hxb, haz⟩ := (rotated_ancestry_iff (hacy a)).mp hpath
      · exact hnot hprior
      · exact h ⟨x, t, z, hxt, hzt, hxz, TransGen.tail' haz hzt,
          fun hxa => hnot (hxa.trans_left haz), hxb⟩

open WantedExt.Biology.TreeChildNetworkGrowthWanted

/-- **Local forms at the new leaf.** The set of cases is
$\mathcal F=\{\mathrm{fork},\mathrm{direct},\mathrm{single},\mathrm{straddling}\}$.
The last two distinguish a reticulate sibling with adjacent or nonadjacent parents.

Source: [ATLAS, *Unique generation of tree-child and normal networks by leaf and reticulation
insertion* (Theorem (tree-child networks))][atlasTreeChildGeneration]. -/
inductive LocalForm where
  /-- **Ordinary fork.** The leaf and its sibling both have indegree $1$.

Source: [ATLAS, *Unique generation of tree-child and normal networks by leaf and reticulation
insertion* (Theorem (tree-child networks))][atlasTreeChildGeneration]. -/
  | fork
  /-- **Reticulation child.** The parent has indegree $2$.

Source: [ATLAS, *Unique generation of tree-child and normal networks by leaf and reticulation
insertion* (Theorem (tree-child networks))][atlasTreeChildGeneration]. -/
  | direct
  /-- **Single edge.** A side leaf has a sibling reticulation with adjacent parents $p\to w$.

Source: [ATLAS, *Unique generation of tree-child and normal networks by leaf and reticulation
insertion* (Theorem (tree-child networks))][atlasTreeChildGeneration]. -/
  | single
  /-- **Two edges.** A side leaf has a sibling reticulation with nonadjacent parents.

Source: [ATLAS, *Unique generation of tree-child and normal networks by leaf and reticulation
insertion* (Theorem (tree-child networks))][atlasTreeChildGeneration]. -/
  | straddling

/-- **Recognition at a leaf.** Let $d^-$ denote indegree. For a parent $w$ of $f$ and its other
child $s$, put $B(w,s)\iff G(w,f)\land d^-(w)=1\land G(w,s)\land s\ne f$ and
$R(w,s,p)\iff B(w,s)\land d^-(s)=2\land G(p,s)\land p\ne w$. The four predicates are:

- $F_{\rm fork}\iff\exists w,s,\ B(w,s)\land d^-(s)=1$;
- $F_{\rm direct}\iff\exists w,\ G(w,f)\land d^-(w)=2$;
- $F_{\rm single}\iff\exists w,s,p,\ R(w,s,p)\land G(p,w)$;
- $F_{\rm straddling}\iff\exists w,s,p,\ R(w,s,p)\land\neg G(p,w)$.

Source: [ATLAS, *Unique generation of tree-child and normal networks by leaf and reticulation
insertion* (Theorem (tree-child networks))][atlasTreeChildGeneration]. -/
def Fits {V : Type*} [Fintype V] (G : Digraph V) (f : V) : LocalForm → Prop
  | .fork => ∃ w s, G.Adj w f ∧ inDegree G w = 1 ∧ G.Adj w s ∧ s ≠ f ∧ inDegree G s = 1
  | .direct => ∃ w, G.Adj w f ∧ inDegree G w = 2
  | .single => ∃ w s p, G.Adj w f ∧ inDegree G w = 1 ∧ G.Adj w s ∧ s ≠ f ∧
      inDegree G s = 2 ∧ G.Adj p s ∧ p ≠ w ∧ G.Adj p w
  | .straddling => ∃ w s p, G.Adj w f ∧ inDegree G w = 1 ∧ G.Adj w s ∧ s ≠ f ∧
      inDegree G s = 2 ∧ G.Adj p s ∧ p ≠ w ∧ ¬ G.Adj p w

private theorem unique_mem {V : Type*} {s : Finset V} (h : s.card = 1) :
    ∃! v, v ∈ s := by
  classical
  obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp h
  exact ⟨x, Finset.mem_singleton_self _, fun _ => Finset.mem_singleton.mp⟩

private theorem other_mem {V : Type*} {s : Finset V} {v : V}
    (h : s.card = 2) (hv : v ∈ s) : ∃! w, w ∈ s ∧ w ≠ v := by
  classical
  have hc : (s.erase v).card = 1 := by simp [Finset.card_erase_of_mem hv, h]
  simpa [Finset.mem_erase, and_comm] using unique_mem hc

private theorem hasParent {V : Type*} [Fintype V] {G : Digraph V} {f : V}
    (h : inDegree G f = 1) : ∃! w, G.Adj w f := by
  classical
  simpa [Digraph.mem_parentsOf] using unique_mem (s := G.parentsOf f) h

private theorem otherParent {V : Type*} [Fintype V] {G : Digraph V} {s w : V}
    (h : inDegree G s = 2) (hw : G.Adj w s) : ∃! p, G.Adj p s ∧ p ≠ w := by
  classical
  simpa [Digraph.mem_parentsOf] using
    other_mem (s := G.parentsOf s) h (Digraph.mem_parentsOf.mpr hw)

private theorem childCard {V : Type*} [Fintype V] {G : Digraph V} {w : V}
    [DecidablePred (G.Adj w)] :
    (Finset.univ.filter (G.Adj w)).card = outDegree G w := by
  rw [outDegree, Nat.card_eq_fintype_card, Fintype.card_subtype]

private theorem otherChild {V : Type*} [Fintype V] {G : Digraph V} {f w : V}
    (h : outDegree G w = 2) (hw : G.Adj w f) : ∃! s, G.Adj w s ∧ s ≠ f := by
  classical
  simpa using other_mem (childCard.trans h) (Finset.mem_filter.mpr ⟨Finset.mem_univ f, hw⟩)

private theorem leaf_sink {V : Type*} [Fintype V] {G : Digraph V} {f v : V}
    (h : outDegree G f = 0) : ¬ G.Adj f v := by
  classical
  have he : Finset.univ.filter (G.Adj f) = ∅ := Finset.card_eq_zero.mp (childCard.trans h)
  intro hv
  have hm : v ∈ Finset.univ.filter (G.Adj f) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩
  simp [he] at hm

private theorem not_root_parent {N : ℕ} {G : Digraph (Option (Fin N))} (h : IsTreeChild N G)
    {f : Option (Fin N)} (hf : outDegree G f = 0) (hif : inDegree G f = 1)
    (hk : 0 < reticulationCount G) : ¬ G.Adj none f := by
  classical
  intro hrf
  obtain ⟨c, hc, hu⟩ := unique_mem (childCard.trans h.2.2.1)
  have huniq (x : Option (Fin N)) (hx : G.Adj none x) : x = f :=
    (hu x (by simpa using hx)).trans (hu f (by simpa using hrf)).symm
  have cover (v : Option (Fin N)) : v = none ∨ v = f := by
    induction h.2.2.2.1 v with
    | refl => exact Or.inl rfl
    | @tail u t _ he ih =>
      obtain rfl | rfl := ih
      · exact Or.inr (huniq t he)
      · exact (leaf_sink hf he).elim
  have empty : IsEmpty {x // inDegree G x = 2} := ⟨fun ⟨x, hx⟩ => by
    obtain rfl | rfl := cover x
    · have hr := h.2.1
      omega
    · omega⟩
  simp [reticulationCount] at hk

private theorem exclusive_forms {V : Type*} [Fintype V] {G : Digraph V} {f : V}
    (hpar : ∀ u v, G.Adj u f → G.Adj v f → u = v)
    (hsib : ∀ w s t, G.Adj w f → inDegree G w = 1 → G.Adj w s → s ≠ f →
      G.Adj w t → t ≠ f → s = t)
    (hcop : ∀ s w p q, inDegree G s = 2 → G.Adj w s → G.Adj p s → p ≠ w →
      G.Adj q s → q ≠ w → p = q) {i j : LocalForm}
    (hi : Fits G f i) (hj : Fits G f j) : i = j := by
  cases i <;> cases j <;> first | rfl | (simp only [Fits] at hi hj; grind)

/-- **Unique local case of a distinguished leaf.** In every rooted binary tree-child network
with $n+1$ labelled leaves and $k+1$ reticulations, the neighborhood of leaf $n+1$ matches
exactly one of the four local forms. The classification needs neither vertex names for the
inserted nodes nor a generation history.

Source: [ATLAS, *Unique generation of tree-child and normal networks by leaf and reticulation
insertion* (Theorem (tree-child networks))][atlasTreeChildGeneration]. -/
theorem existsUnique_localForm {n k : ℕ} (M : LeafLabelledPresentation (n + 1) (k + 1)) :
    ∃! i, Fits M.val.1 (M.val.2 (Fin.last n)) i := by
  classical
  let G := M.val.1
  let f := M.val.2 (Fin.last n)
  change ∃! i, Fits G f i
  have hN := M.property.1
  have hf : outDegree G f = 0 := (M.property.2.2 f).2 ⟨Fin.last n, rfl⟩
  have hr : outDegree G none = 1 := hN.2.2.1
  have hnroot : f ≠ none := fun he => by simp [he, hr] at hf
  have hdeg := hN.2.2.2.2.1 f hnroot
  have hif : inDegree G f = 1 := by
    change outDegree M.val.1 f = 0 at hf
    grind
  have hk : 0 < reticulationCount G := by
    rw [show reticulationCount G = k + 1 from M.property.2.1]
    omega
  obtain ⟨w, hw, hwu⟩ := hasParent hif
  have hwroot : w ≠ none := fun he => not_root_parent hN hf hif hk (he ▸ hw)
  have hwd : (inDegree G w = 1 ∧ (outDegree G w = 0 ∨ outDegree G w = 2)) ∨
      (inDegree G w = 2 ∧ outDegree G w = 1) := hN.2.2.2.2.1 w hwroot
  have htwo (h : inDegree G w = 1) : outDegree G w = 2 := by
    have hpos : outDegree G w ≠ 0 := fun he => leaf_sink he hw
    omega
  have anyForm : ∃ i, Fits G f i := by
    rcases hwd with ⟨h1, _⟩ | ⟨h2, _⟩
    · obtain ⟨s, ⟨hws, hsf⟩, _⟩ := otherChild (htwo h1) hw
      have hsroot : s ≠ none := by
        intro he
        have hc := hN.2.1
        change inDegree G none = 0 at hc
        rw [inDegree, Finset.card_eq_zero] at hc
        have hm : w ∈ G.parentsOf none := Digraph.mem_parentsOf.mpr (he ▸ hws)
        simp [hc] at hm
      rcases hN.2.2.2.2.1 s hsroot with ⟨hs, _⟩ | ⟨hs, _⟩
      · exact ⟨.fork, w, s, hw, h1, hws, hsf, hs⟩
      · obtain ⟨p, ⟨hps, hpw⟩, _⟩ := otherParent hs hws
        by_cases hp : G.Adj p w
        · exact ⟨.single, w, s, p, hw, h1, hws, hsf, hs, hps, hpw, hp⟩
        · exact ⟨.straddling, w, s, p, hw, h1, hws, hsf, hs, hps, hpw, hp⟩
    · exact ⟨.direct, w, hw, h2⟩
  obtain ⟨i, hi⟩ := anyForm
  refine ⟨i, hi, fun j hj => exclusive_forms (fun p q hp hq => (hwu p hp).trans (hwu q hq).symm)
    ?_ ?_ hj hi⟩
  · intro u s t hu hdu hs hsf ht htf
    obtain rfl := hwu u hu
    obtain ⟨v, _, unique⟩ := otherChild (htwo hdu) hw
    exact (unique s ⟨hs, hsf⟩).trans (unique t ⟨ht, htf⟩).symm
  · intro s u p q hds hus hps hpu hqs hqu
    obtain ⟨v, _, unique⟩ := otherParent hds hus
    exact (unique p ⟨hps, hpu⟩).trans (unique q ⟨hqs, hqu⟩).symm

attribute [inherit_doc leafInsert] leafInsert.eq_1
attribute [inherit_doc suppressFork] suppressFork.eq_1
attribute [inherit_doc retInsertOne] retInsertOne.eq_1
attribute [inherit_doc retInsertPair] retInsertPair.eq_1
attribute [inherit_doc suppressReticulation] suppressReticulation.eq_1
attribute [inherit_doc exchangeChildren] exchangeChildren.eq_1
attribute [inherit_doc rotated] rotated.eq_1
attribute [inherit_doc Fits] Fits.eq_1 Fits.eq_2 Fits.eq_3 Fits.eq_4

end Domains.Biology.Phylogenetics.TreeChildNetworkGeneration
