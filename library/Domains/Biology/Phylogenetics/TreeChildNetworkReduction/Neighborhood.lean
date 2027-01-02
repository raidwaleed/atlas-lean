/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Phylogenetics.TreeChildNetworkGeneration

/-!
# Recognizing the insertion neighborhood

The last leaf $f$ identifies a fork, an inserted reticulation with child $f$, or a rotation
beside a reticulation. The local incidence table determines the move uniquely, with an
unrotated pair of edges unordered.

Source: [ATLAS, *Unique generation of tree-child and normal networks by leaf and reticulation
insertion* (tree-child and normal generation)][atlasTreeChildGeneration].
-/

@[expose] public section

namespace Domains.Biology.Phylogenetics.TreeChildNetworkReduction

open WantedExt.Biology.TreeChildNetworkGrowthWanted
open Domains.Biology.Phylogenetics.TreeChildNetworkGeneration Relation

variable {V : Type*} [Fintype V]

/-- **Named tree-child presentation.** Write $d(v)=(d^-(v),d^+(v))$ for indegree and outdegree,
$E^+$ for positive-length reachability, and $E^*$ for reflexive reachability. A presentation
$(G,\rho,\ell,k)$, with $\ell:[n]\hookrightarrow V$, satisfies the conjunction

- $\forall v,\ \neg E^+(v,v)$, $d(\rho)=(0,1)$, and $\forall v,\ E^*(\rho,v)$;
- $\forall v\ne\rho,\ d(v)\in\{(1,0),(1,2),(2,1)\}$;
- $\forall v,\ d^+(v)\ne0\Rightarrow\exists w,\ E(v,w)\land d^-(w)=1$;
- $|\{v:d^-(v)=2\}|=k$ and $\{v:d^+(v)=0\}=\ell([n])$.

Source: [ATLAS, *Unique generation of tree-child and normal networks by leaf and reticulation
insertion* (Theorem (tree-child networks))][atlasTreeChildGeneration]. -/
def Presents {n : ℕ} (G : Digraph V) (root : V) (label : Fin n ↪ V) (k : ℕ) : Prop :=
  G.IsAcyclic ∧ inDegree G root = 0 ∧ outDegree G root = 1 ∧
    (∀ v, ReflTransGen G.Adj root v) ∧
    (∀ v, v ≠ root → (inDegree G v = 1 ∧ (outDegree G v = 0 ∨ outDegree G v = 2)) ∨
      (inDegree G v = 2 ∧ outDegree G v = 1)) ∧
    (∀ v, outDegree G v ≠ 0 → ∃ w, G.Adj v w ∧ inDegree G w = 1) ∧
    reticulationCount G = k ∧ ∀ v, outDegree G v = 0 ↔ ∃ i, label i = v

/-- **Canonical presentations satisfy the degree and labelling axioms.** For a presentation of an
$n$-leaf network with $k$ reticulations, the adjacency relation, planted root and leaf
embedding satisfy the named presentation predicate with parameters $(n,k)$.

Source: [ATLAS, *Unique generation of tree-child and normal networks by leaf and reticulation
insertion* (Theorem (tree-child networks))][atlasTreeChildGeneration]. -/
theorem presents_canonical {n k : ℕ} (M : LeafLabelledPresentation n k) :
    Presents M.val.1 none M.val.2 k := by
  obtain ⟨⟨hc, h₀, h₁, hr, ht, htc⟩, hk, hl⟩ := M.property
  exact ⟨hc, h₀, h₁, hr, ht, htc, hk, hl⟩

/-- **Fresh-vertex descriptions of insertion.**
As a set of raw choices on $V$, before checking distinctness,
$\mathcal M(V)=V^3\sqcup(V^5\times\{0,1\})\sqcup(V^7\times\{0,1\})$.
The summands encode a fork $L(u,a;w)$, a single edge $S(u,a;p,q,r;t)$, and two edges
$P(u,a,v,b;p,q,r;t)$. The flag $t=1$ rotates the indicated old child below $r$; for $P$ it is
always the first head $a$.

Source: [ATLAS, *Unique generation of tree-child and normal networks by leaf and reticulation
insertion* (Theorem (tree-child networks))][atlasTreeChildGeneration]. -/
inductive Move (V : Type*) where
  /-- **Leaf fork.** $L(u,a;w)$ adds a leaf at $w$ on $u\to a$.

Source: [ATLAS, *Unique generation of tree-child and normal networks by leaf and reticulation
insertion* (Operations)][atlasTreeChildGeneration]. -/
  | fork (tail head w : V)
  /-- **Single-edge reticulation.** $S(u,a;p,q,r;t)$ inserts $p,q$ consecutively and rotates
precisely when $t$ is true.

Source: [ATLAS, *Unique generation of tree-child and normal networks by leaf and reticulation
insertion* (Operations)][atlasTreeChildGeneration]. -/
  | one (tail head p q r : V) (turn : Bool)
  /-- **Two-edge reticulation.** $P(u,a,v,b;p,q,r;t)$ inserts across $u\to a,v\to b$ and rotates $a$
below $r$ precisely when $t$ is true.

Source: [ATLAS, *Unique generation of tree-child and normal networks by leaf and reticulation
insertion* (Operations)][atlasTreeChildGeneration]. -/
  | pair (u a v b p q r : V) (turn : Bool)

namespace Move

variable {V : Type*}

open Classical in
/-- **Vertices removed by the inverse move.**
For new leaf $f$, the deleted set is $D_f(L)=\{w,f\}$ for a
fork and $D_f(S)=D_f(P)=\{p,q,r,f\}$ for either reticulation move.

Source: [ATLAS, *Unique generation of tree-child and normal networks by leaf and reticulation
insertion* (Theorem (tree-child networks))][atlasTreeChildGeneration]. -/
noncomputable def deleted (f : V) : Move V → Finset V
  | .fork _ _ w => {w, f}
  | .one _ _ p q r _ | .pair _ _ _ _ p q r _ => {p, q, r, f}

open Classical in
/-- **Insertion sites.** For a fork or a single-edge insertion the site set is
$S_L=S_S=\{(u,a)\}$; for a straddling insertion it is $S_P=\{(u,a),(v,b)\}$.

Source: [ATLAS, *Unique generation of tree-child and normal networks by leaf and reticulation
insertion* (Theorem (tree-child networks))][atlasTreeChildGeneration]. -/
noncomputable def sites : Move V → Finset (V × V)
  | .fork u a _ | .one u a _ _ _ _ => {(u, a)}
  | .pair u a v b _ _ _ _ => {(u, a), (v, b)}

open Classical in
/-- **Distinctness of the local vertices.** For a tuple $X=(x_1,\ldots,x_m)$, let
$Q(X)\iff\forall\,1\le i<j\le m,\ x_i\ne x_j$. For a fork, one edge and two edges, respectively,
let $X=(w,f,a)$, $X=(p,q,r,f,a)$ and $X=(p,q,r,f,a,b)$. Let $T$ be the set of old tails:
$T=\{u\}$ for the first two cases and $T=\{u,v\}$ for the third. Then
$\operatorname{Distinct}_f(s)\iff Q(X)\land T\cap D_f(s)=\varnothing$.
This does not require the two old tails to differ, or forbid consecutive insertion sites.

Source: [ATLAS, *Unique generation of tree-child and normal networks by leaf and reticulation
insertion* (Theorem (tree-child networks))][atlasTreeChildGeneration]. -/
def Distinct (f : V) : Move V → Prop
  | .fork u a w => [w, f, a].Nodup ∧ u ∉ ({w, f} : Finset V)
  | .one u a p q r _ => [p, q, r, f, a].Nodup ∧ u ∉ ({p, q, r, f} : Finset V)
  | .pair u a v b p q r _ => [p, q, r, f, a, b].Nodup ∧
      u ∉ ({p, q, r, f} : Finset V) ∧ v ∉ ({p, q, r, f} : Finset V)

open Classical in
/-- **Arc sets of the three insertion operations.**
For a fork, $A_L=\{(u,w),(w,a),(w,f)\}$. For a reticulation
move let $(c,d)=(a,f)$ without rotation and $(c,d)=(f,a)$ with rotation. The added arcs are
$A_S=\{(u,p),(p,q),(p,r),(q,r),(q,c),(r,d)\}$ on one edge and
$A_P=\{(u,p),(v,q),(p,r),(q,r),(p,c),(q,b),(r,d)\}$ on two edges. Thus rotation exchanges
only the two incoming arcs to $a$ and $f$.

Source: [ATLAS, *Unique generation of tree-child and normal networks by leaf and reticulation
insertion* (Theorem (tree-child networks))][atlasTreeChildGeneration]. -/
noncomputable def arcs (f : V) : Move V → Finset (V × V)
  | .fork u a w => {(u, w), (w, a), (w, f)}
  | .one u a p q r t =>
    {(u, p), (p, q), (p, r), (q, r), (q, if t then f else a), (r, if t then a else f)}
  | .pair u a v b p q r t =>
    {(u, p), (v, q), (p, r), (q, r), (p, if t then f else a), (q, b), (r, if t then a else f)}

open Classical in
/-- **Switch of incoming heads.** In transposition notation the head permutations are
$\sigma_L=(a\;w)$, $\sigma_S=(a\;p)$ and $\sigma_P=(b\;q)\circ(a\;p)$.
The two transpositions in the last case are disjoint on a proper description.

Source: [ATLAS, *Unique generation of tree-child and normal networks by leaf and reticulation
insertion* (Theorem (tree-child networks))][atlasTreeChildGeneration]. -/
noncomputable def perm : Move V → Equiv.Perm V
  | .fork _ a w | .one _ a w _ _ _ => Equiv.swap a w
  | .pair _ a _ b p q _ _ => (Equiv.swap a p).trans (Equiv.swap b q)

/-- **Reticulation distinguished by a description.**
Adjoin an absence symbol $\bot$ to $V$. The mark is
$R(L)=\bot$ and $R(S)=R(P)=r$; only reticulation insertions mark a vertex.

Source: [ATLAS, *Unique generation of tree-child and normal networks by leaf and reticulation
insertion* (Theorem (tree-child networks))][atlasTreeChildGeneration]. -/
def ret : Move V → Option V
  | .fork .. => none
  | .one _ _ _ _ r _ | .pair _ _ _ _ _ _ r _ => some r

/-- **Recognition by local incidence.** Let $D=D_f(s)$ be the fresh set, $S_s$ the old sites,
$A=A_s(f)$ the added arcs, and $H=\{y:\exists u,\ (u,y)\in S_s\}$ the old heads. The test is
$\operatorname{Distinct}_f(s)\land\forall x,y,\ (x\in D\lor y\in D\cup H)\Rightarrow
(G(x,y)\iff(x,y)\in A)$. It imposes no arc condition away from this neighborhood.

Source: [ATLAS, *Unique generation of tree-child and normal networks by leaf and reticulation
insertion* (Theorem (tree-child networks))][atlasTreeChildGeneration]. -/
def Matches (G : Digraph V) (f : V) (s : Move V) : Prop :=
  s.Distinct f ∧ ∀ x y, x ∈ s.deleted f ∨ y ∈ s.deleted f ∨ (∃ u, (u, y) ∈ s.sites) →
    (G.Adj x y ↔ (x, y) ∈ s.arcs f)

/-- **Expansion on named vertices.** For a graph $M$ on $V\setminus D$, the expanded arc set is
$(E(M)\setminus S)\cup A$, where $S$ is the set of insertion sites and $A$ is the local set of
new arcs.

Source: [ATLAS, *Unique generation of tree-child and normal networks by leaf and reticulation
insertion* (Theorem (tree-child networks))][atlasTreeChildGeneration]. -/
def expand (f : V) (s : Move V) (M : Digraph {v // v ∉ s.deleted f}) : Digraph V where
  Adj x y := (x, y) ∈ s.arcs f ∨
    ∃ (hx : x ∉ s.deleted f) (hy : y ∉ s.deleted f), M.Adj ⟨x, hx⟩ ⟨y, hy⟩ ∧ (x, y) ∉ s.sites

end Move

namespace Move
open Classical in
private structure Marked (G : Digraph V) (f : V) (s : Move V) : Prop where
  pattern : Matches G f s
  oldHead : ∀ z, (∃ u, (u, z) ∈ s.sites) → inDegree G z = 1
  degree : ∀ z ∈ s.deleted f, inDegree G z = if s.ret = some z then 2 else 1
  inner : ∀ z ∈ s.deleted f, outDegree G z = 0 → z = f

end Move

private def pin (G : Digraph V) (y u : V) := ∀ x, G.Adj x y ↔ x = u
private def pout (G : Digraph V) (x y : V) := ∀ t, G.Adj x t ↔ t = y
private def sons (G : Digraph V) (x a b : V) := ∀ t, G.Adj x t ↔ t = a ∨ t = b
private def dads (G : Digraph V) (y p q : V) := ∀ x, G.Adj x y ↔ x = p ∨ x = q

open Classical in
private theorem child_count (G : Digraph V) (x : V) :
    (Finset.univ.filter (G.Adj x)).card = outDegree G x := by
  rw [outDegree, Nat.card_eq_fintype_card, Fintype.card_subtype]

open Classical in
private theorem parent_count (G : Digraph V) (y : V) :
    (Finset.univ.filter (fun x => G.Adj x y)).card = inDegree G y := by
  rfl

open Classical in
private theorem singleton_of_one {p : V → Prop} (h : (Finset.univ.filter p).card = 1) :
    ∃ a, ∀ x, p x ↔ x = a := by
  obtain ⟨a, ha⟩ := Finset.card_eq_one.mp h
  exact ⟨a, fun x => by simpa using Finset.ext_iff.mp ha x⟩

open Classical in
private theorem double_of_two {p : V → Prop} {a : V} (h : (Finset.univ.filter p).card = 2)
    (ha : p a) : ∃ b, b ≠ a ∧ ∀ x, p x ↔ x = a ∨ x = b := by
  obtain ⟨b, c, hbc, he⟩ := Finset.card_eq_two.mp h
  have pair (x : V) : p x ↔ x = b ∨ x = c := by simpa using Finset.ext_iff.mp he x
  rcases (pair a).mp ha with rfl | rfl
  · exact ⟨c, hbc.symm, pair⟩
  · exact ⟨b, hbc, fun x => (pair x).trans or_comm⟩

private theorem indeg_pin {G : Digraph V} {v p : V} (hv : inDegree G v = 1) (he : G.Adj p v) :
    pin G v p := by
  obtain ⟨w, hw⟩ := singleton_of_one ((parent_count G v).trans hv)
  rwa [← (hw p).mp he] at hw

open Classical in
private theorem zero_sink {G : Digraph V} {v : V} (hv : outDegree G v = 0)
    (x : V) : ¬ G.Adj v x := by
  have hem := Finset.card_eq_zero.mp ((child_count G v).trans hv)
  have hn : x ∉ Finset.univ.filter (G.Adj v) := by rw [hem]; simp
  simpa using hn

private theorem parent_tree {G : Digraph V} {n k : ℕ} {root r p : V} {l : Fin n ↪ V}
    (h : Presents G root l k) (hr : inDegree G r = 2) (hp : G.Adj p r) :
    inDegree G p = 1 ∧ outDegree G p = 2 := by
  obtain ⟨_, _, hroot, _, typ, child, _, _⟩ := h
  have pos : outDegree G p ≠ 0 := fun he => zero_sink he _ hp
  have many : outDegree G p ≠ 1 := by
    intro h1
    obtain ⟨a, ha⟩ := singleton_of_one ((child_count G p).trans h1)
    obtain ⟨u, hu, hdu⟩ := child p pos
    have he := ((ha u).mp hu).trans ((ha r).mp hp).symm
    grind
  have ht := typ p (fun he => many (he ▸ hroot))
  omega

private structure Fan (G : Digraph V) (r p q u v a b c : V) : Prop where
  different : p ≠ q
  dp : inDegree G p = 1
  dq : inDegree G q = 1
  dr : inDegree G r = 2
  da : inDegree G a = 1
  db : inDegree G b = 1
  dc : inDegree G c = 1
  inP : pin G p u
  inQ : pin G q v
  inR : dads G r p q
  inA : pin G a p
  inB : pin G b q
  inC : pin G c r
  outP : sons G p a r
  outQ : sons G q b r
  outR : pout G r c

private theorem side_child {G : Digraph V} {n k : ℕ} {root r p : V} {l : Fin n ↪ V}
    (h : Presents G root l k) (hr : inDegree G r = 2) (hp : G.Adj p r) :
    ∃ a, inDegree G a = 1 ∧ pin G a p ∧ sons G p a r := by
  have hdeg := (parent_tree h hr hp).2
  obtain ⟨a, _, ha⟩ := double_of_two ((child_count G p).trans hdeg) hp
  obtain ⟨s, hs, hd⟩ := h.2.2.2.2.2.1 p (by omega)
  have he := (ha s).mp hs
  have hda : inDegree G a = 1 := by grind
  exact ⟨a, hda, indeg_pin hda ((ha a).mpr (.inr rfl)), fun x => (ha x).trans or_comm⟩

private theorem fan_exists {G : Digraph V} {n k : ℕ} {root r p : V} {l : Fin n ↪ V}
    (h : Presents G root l k) (hr : inDegree G r = 2) (hp : G.Adj p r) :
    ∃ q u v a b c, Fan G r p q u v a b c := by
  obtain ⟨q, hqp, hpq⟩ := double_of_two ((parent_count G r).trans hr) hp
  have hq := (hpq q).mpr (.inr rfl)
  obtain ⟨dp, _⟩ := parent_tree h hr hp
  obtain ⟨dq, _⟩ := parent_tree h hr hq
  obtain ⟨u, hu⟩ := singleton_of_one ((parent_count G p).trans dp)
  obtain ⟨v, hv⟩ := singleton_of_one ((parent_count G q).trans dq)
  obtain ⟨a, da, ia, oa⟩ := side_child h hr hp
  obtain ⟨b, db, ib, ob⟩ := side_child h hr hq
  have hr₀ := h.2.1
  have ht := h.2.2.2.2.1 r (fun he => by rw [he, hr₀] at hr; omega)
  have dor : outDegree G r = 1 := by omega
  obtain ⟨c, oc⟩ := singleton_of_one ((child_count G r).trans dor)
  obtain ⟨z, hz, dz⟩ := h.2.2.2.2.2.1 r (by omega)
  have dc : inDegree G c = 1 := (oc z).mp hz ▸ dz
  exact ⟨q, u, v, a, b, c, hqp.symm, dp, dq, hr, da, db, dc, hu, hv, hpq, ia, ib,
    indeg_pin dc ((oc c).mpr rfl), oa, ob, oc⟩

private theorem Fan.flip {G : Digraph V} {r p q u v a b c : V} (F : Fan G r p q u v a b c) :
    Fan G r q p v u b a c :=
  ⟨F.different.symm, F.dq, F.dp, F.dr, F.db, F.da, F.dc, F.inQ, F.inP,
    fun x => (F.inR x).trans or_comm, F.inB, F.inA, F.inC, F.outQ, F.outP, F.outR⟩

private theorem Fan.edges {G : Digraph V} {r p q u v a b c : V} (F : Fan G r p q u v a b c) :
    G.Adj u p ∧ G.Adj v q ∧ G.Adj p r ∧ G.Adj q r ∧ G.Adj p a ∧ G.Adj q b ∧ G.Adj r c :=
  ⟨(F.inP _).2 rfl, (F.inQ _).2 rfl, (F.inR _).2 (.inl rfl), (F.inR _).2 (.inr rfl),
    (F.inA _).2 rfl, (F.inB _).2 rfl, (F.inC _).2 rfl⟩

private theorem Fan.distinct_aux {G : Digraph V} {r p q u v a b c : V}
    (F : Fan G r p q u v a b c) (hc : G.IsAcyclic) :
    p ≠ q ∧ p ≠ r ∧ q ≠ r ∧ c ≠ p ∧ c ≠ q ∧ c ≠ r ∧
      a ≠ p ∧ a ≠ r ∧ b ≠ q ∧ b ≠ r ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
      u ≠ p ∧ v ≠ q ∧ u ≠ r ∧ v ≠ r ∧ (u = q → b = p) ∧ (v = p → a = q) := by
  have he := F.edges
  obtain ⟨diff, dp, dq, dr, da, db, dc, ip, iq, ir, ia, ib, ic, op, oq, orc⟩ := F
  dsimp [pin, sons, pout, dads] at ip iq ir ia ib ic op oq orc
  obtain ⟨τ, ht⟩ := hc.exists_isTopologicalOrder
  have lt (x y : V) (hxy : G.Adj x y) : (τ x : ℕ) < τ y := ht hxy
  obtain ⟨up, vq, pr, qr, pa, qb, rc⟩ := he
  have hup := lt _ _ up
  have hvq := lt _ _ vq
  have hpr := lt _ _ pr
  have hqr := lt _ _ qr
  have hpa := lt _ _ pa
  have hqb := lt _ _ qb
  have hrc := lt _ _ rc
  repeat' apply And.intro
  all_goals grind

private theorem Fan.pair_mark {G : Digraph V} {r p q u v a b c : V}
    (F : Fan G r p q u v a b c) (hc : G.IsAcyclic) (haq : a ≠ q) (hbp : b ≠ p) (turn : Bool)
    (hsink : outDegree G (if turn then a else c) = 0) :
    Move.Marked G (if turn then a else c)
      (.pair u (if turn then c else a) v b p q r turn) := by
  have di := F.distinct_aux hc
  have he := F.edges
  have nil := zero_sink hsink
  have notzero (x y : V) (hxy : G.Adj x y) : outDegree G x ≠ 0 := fun hz => zero_sink hz y hxy
  obtain ⟨diff, dp, dq, dr, da, db, dc, ip, iq, ir, ia, ib, ic, op, oq, orc⟩ := F
  dsimp [pin, sons, pout, dads] at ip iq ir ia ib ic op oq orc
  cases turn <;> constructor
  all_goals simp only [Bool.false_eq_true, ite_false, ite_true] at *
  all_goals simp only [Move.Matches, Move.Distinct, Move.arcs, Move.sites, Move.deleted, Move.ret,
    Bool.false_eq_true, ite_false, ite_true, List.nodup_cons, List.mem_cons, List.not_mem_nil,
    List.nodup_nil, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
  all_goals repeat' apply And.intro
  all_goals grind (splits := 32)

private theorem Fan.one_mark {G : Digraph V} {r p q u v a b c : V}
    (F : Fan G r p q u v a b c) (hc : G.IsAcyclic) (haq : a = q) (turn : Bool)
    (hsink : outDegree G (if turn then b else c) = 0) :
    Move.Marked G (if turn then b else c) (.one u (if turn then c else b) p q r turn) := by
  have di := F.distinct_aux hc
  have he := F.edges
  have nil := zero_sink hsink
  have notzero (x y : V) (hxy : G.Adj x y) : outDegree G x ≠ 0 := fun hz => zero_sink hz y hxy
  obtain ⟨diff, dp, dq, dr, da, db, dc, ip, iq, ir, ia, ib, ic, op, oq, orc⟩ := F
  dsimp [pin, sons, pout, dads] at ip iq ir ia ib ic op oq orc
  have hbp : b ≠ p := by
    intro hh
    have h₁ : G.Adj p q := haq ▸ he.2.2.2.2.1
    have h₂ : G.Adj q p := hh ▸ he.2.2.2.2.2.1
    exact hc p ((TransGen.single h₁).tail h₂)
  cases turn <;> constructor
  all_goals simp only [Bool.false_eq_true, ite_false, ite_true] at *
  all_goals simp only [Move.Matches, Move.Distinct, Move.arcs, Move.sites, Move.deleted, Move.ret,
    Bool.false_eq_true, ite_false, ite_true, List.nodup_cons, List.mem_cons, List.not_mem_nil,
    List.nodup_nil, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
  all_goals repeat' apply And.intro
  all_goals grind (splits := 32)

private theorem leaf_one {G : Digraph V} {n k : ℕ} {root f : V} {l : Fin n ↪ V}
    (h : Presents G root l k) (hf : outDegree G f = 0) : inDegree G f = 1 := by
  have hr := h.2.2.1
  have ht := h.2.2.2.2.1 f (fun he => by rw [he, hr] at hf; omega)
  omega

private theorem fork_exists {G : Digraph V} {n k : ℕ} {root f w a : V} {l : Fin n ↪ V}
    (h : Presents G root l k) (hf : outDegree G f = 0) (hwf : G.Adj w f) (dw : inDegree G w = 1)
    (hwa : G.Adj w a) (haf : a ≠ f) (da : inDegree G a = 1) :
    ∃ u, Move.Marked G f (.fork u a w) := by
  obtain ⟨u, hu⟩ := singleton_of_one ((parent_count G w).trans dw)
  have huw := (hu u).mpr rfl
  have hf0 := zero_sink hf
  have hroot := h.2.1
  have ht := h.2.2.2.2.1 w (fun he => by rw [he, hroot] at dw; omega)
  have dn : outDegree G w ≠ 0 := fun he => zero_sink he f hwf
  have d₂ : outDegree G w = 2 := by omega
  obtain ⟨a', _, hs⟩ := double_of_two ((child_count G w).trans d₂) hwf
  have heq : a' = a := by have hm := (hs a).mp hwa; grind
  subst a'
  have df := leaf_one h hf
  have if' := indeg_pin df hwf
  have ia := indeg_pin da hwa
  dsimp [pin] at if' ia
  have nw := h.1.irrefl w
  refine ⟨u, ?_⟩
  constructor <;> simp only [Move.Matches, Move.Distinct, Move.arcs, Move.sites, Move.deleted,
    Move.ret,
    List.nodup_cons, List.mem_cons, List.not_mem_nil,
    List.nodup_nil, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
  all_goals repeat' apply And.intro
  all_goals grind (splits := 32)

open Classical in
private theorem direct_exists {G : Digraph V} {n k : ℕ} {root f r : V} {l : Fin n ↪ V}
    (h : Presents G root l k) (hf : outDegree G f = 0) (hrf : G.Adj r f) (dr : inDegree G r = 2) :
    ∃ s, Move.Marked G f s := by
  have hpos : 0 < (Finset.univ.filter fun x => G.Adj x r).card := by rw [parent_count, dr]; decide
  obtain ⟨p, hp⟩ := Finset.card_pos.mp hpos
  obtain ⟨q, u, v, a, b, c, F⟩ := fan_exists h dr (by simpa using hp : G.Adj p r)
  obtain rfl := (F.outR f).mp hrf
  by_cases ha : a = q
  · exact ⟨_, F.one_mark h.1 ha false hf⟩
  by_cases hb : b = p
  · exact ⟨_, F.flip.one_mark h.1 hb false hf⟩
  exact ⟨_, F.pair_mark h.1 ha hb false hf⟩

private theorem side_exists {G : Digraph V} {n k : ℕ} {root f p r : V} {l : Fin n ↪ V}
    (h : Presents G root l k) (hf : outDegree G f = 0) (hpf : G.Adj p f) (hpr : G.Adj p r)
    (hrf : r ≠ f) (dr : inDegree G r = 2) : ∃ s, Move.Marked G f s := by
  obtain ⟨q, u, v, a, b, c, F⟩ := fan_exists h dr hpr
  obtain rfl := ((F.outP f).mp hpf).resolve_right hrf.symm
  by_cases hb : b = p
  · exact ⟨_, F.flip.one_mark h.1 hb true hf⟩
  have haq : f ≠ q := fun he => zero_sink hf r (he ▸ F.edges.2.2.2.1)
  exact ⟨_, F.pair_mark h.1 haq hb true hf⟩

private theorem marked_exists {n k : ℕ} (N : LeafLabelledPresentation (n + 1) (k + 1)) :
    ∃ s, Move.Marked N.val.1 (N.val.2 (Fin.last n)) s := by
  obtain ⟨j, hj, _⟩ := existsUnique_localForm N
  have hf := (N.property.2.2 _).mpr ⟨Fin.last n, rfl⟩
  have h := presents_canonical N
  cases j with
  | fork =>
    obtain ⟨w, a, hw, dw, ha, hn, da⟩ := hj
    obtain ⟨u, hu⟩ := fork_exists h hf hw dw ha hn da
    exact ⟨_, hu⟩
  | direct =>
    obtain ⟨r, hr, dr⟩ := hj
    exact direct_exists h hf hr dr
  | single | straddling =>
    obtain ⟨p, r, _, hp, _, hpr, hrf, dr, _⟩ := hj
    exact side_exists h hf hp hpr hrf dr

open Classical in
private theorem degree_pin {G : Digraph V} {z u : V} (h : pin G z u) : inDegree G z = 1 := by
  rw [← parent_count]
  have he : (Finset.univ.filter fun x => G.Adj x z) = {u} := by ext x; simpa using h x
  simp [he]

open Classical in
private theorem degree_dads {G : Digraph V} {z p q : V} (hd : p ≠ q) (h : dads G z p q) :
    inDegree G z = 2 := by
  rw [← parent_count]
  have he : (Finset.univ.filter fun x => G.Adj x z) = {p, q} := by ext x; simpa using h x
  simp [he, hd]

open Classical in
private theorem degree_pout {G : Digraph V} {z c : V} (h : pout G z c) : outDegree G z = 1 := by
  rw [← child_count]
  have he : (Finset.univ.filter (G.Adj z)) = {c} := by ext x; simpa using h x
  simp [he]

open Classical in
private theorem degree_sons {G : Digraph V} {z p q : V} (hd : p ≠ q) (h : sons G z p q) :
    outDegree G z = 2 := by
  rw [← child_count]
  have he : Finset.univ.filter (G.Adj z) = {p, q} := by ext x; simpa using h x
  simp [he, hd]

private structure Frame (V : Type*) where
  r : V
  p : V
  q : V
  u : V
  v : V
  a : V
  b : V
  c : V

private def Frame.flip (g : Frame V) : Frame V := ⟨g.r, g.q, g.p, g.v, g.u, g.b, g.a, g.c⟩

private def Frame.certifies (g : Frame V) (G : Digraph V) := Fan G g.r g.p g.q g.u g.v g.a g.b g.c

private def Move.frame (f : V) : Move V → Option (Frame V)
  | .fork .. => none
  | .one u a p q r t => some ⟨r, p, q, u, p, q, if t then f else a, if t then a else f⟩
  | .pair u a v b p q r t => some ⟨r, p, q, u, v, if t then f else a, b, if t then a else f⟩

open Classical in
private noncomputable def Frame.read (f : V) (g : Frame V) : Move V :=
  if g.a = g.q then .one g.u (if g.c = f then g.b else g.c) g.p g.q g.r (g.c != f)
  else if g.b = g.p then .one g.v (if g.c = f then g.a else g.c) g.q g.p g.r (g.c != f)
  else if g.c = f then .pair g.u g.a g.v g.b g.p g.q g.r false
  else if g.a = f then .pair g.u g.c g.v g.b g.p g.q g.r true
  else .pair g.v g.c g.u g.a g.q g.p g.r true

/-- **Equality of insertion choices.** For an unrotated pair $s=P(u,a,v,b;p,q,r;0)$ write
$s^{\rm op}=P(v,b,u,a;q,p,r;0)$. Agreement means
$s\sim t\iff s=t\lor(s\text{ is an unrotated pair}\land t=s^{\rm op})$.
For a rotation the choice of its edge is retained.

Source: [ATLAS, *Unique generation of tree-child and normal networks by leaf and reticulation
insertion* (Theorem (tree-child networks))][atlasTreeChildGeneration]. -/
def Move.Same (s t : Move V) : Prop := s = t ∨ ∃ u a v b p q r,
  s = .pair u a v b p q r false ∧ t = .pair v b u a q p r false

omit [Fintype V] in
open Classical in
private theorem Move.read_frame {s : Move V} {f : V} {g : Frame V} (h : s.Distinct f)
    (he : s.frame f = some g) : g.read f = s ∧ s.Same (g.flip.read f) := by
  cases s with
  | fork => simp [frame] at he
  | one _ _ _ _ _ t => cases t <;> simp_all [frame, Frame.read, Frame.flip, Distinct, Same] <;>
    grind
  | pair _ _ _ _ _ _ _ t => cases t <;>
    simp_all [frame, Frame.read, Frame.flip, Distinct, Same] <;> grind

private theorem make_fan {G : Digraph V} {r p q u v a b c : V} (hd : p ≠ q)
    (ip : pin G p u) (iq : pin G q v) (ir : dads G r p q) (ia : pin G a p) (ib : pin G b q)
    (ic : pin G c r) (op : sons G p a r) (oq : sons G q b r) (orc : pout G r c) :
    Fan G r p q u v a b c := ⟨hd, degree_pin ip, degree_pin iq, degree_dads hd ir,
      degree_pin ia, degree_pin ib, degree_pin ic, ip, iq, ir, ia, ib, ic, op, oq, orc⟩

private theorem fan_one_false {G : Digraph V} {f u a p q r : V}
    (hs : Move.Matches G f (.one u a p q r false)) : Fan G r p q u p q a f := by
  obtain ⟨hd, hm⟩ := hs
  simp [Move.Distinct] at hd
  simp [Move.sites, Move.arcs, Move.deleted] at hm
  apply make_fan <;> dsimp [pin, sons, dads, pout] <;> grind (splits := 20)

private theorem fan_one_true {G : Digraph V} {f u a p q r : V}
    (hs : Move.Matches G f (.one u a p q r true)) : Fan G r p q u p q f a := by
  obtain ⟨hd, hm⟩ := hs
  simp [Move.Distinct] at hd
  simp [Move.sites, Move.arcs, Move.deleted] at hm
  apply make_fan <;> dsimp [pin, sons, dads, pout] <;> grind (splits := 20)

private theorem fan_pair_false {G : Digraph V} {f u a v b p q r : V}
    (hs : Move.Matches G f (.pair u a v b p q r false)) : Fan G r p q u v a b f := by
  obtain ⟨hd, hm⟩ := hs
  simp [Move.Distinct] at hd
  simp [Move.sites, Move.arcs, Move.deleted] at hm
  apply make_fan <;> dsimp [pin, sons, dads, pout] <;> grind (splits := 20)

private theorem fan_pair_true {G : Digraph V} {f u a v b p q r : V}
    (hs : Move.Matches G f (.pair u a v b p q r true)) : Fan G r p q u v f b a := by
  obtain ⟨hd, hm⟩ := hs
  simp [Move.Distinct] at hd
  simp [Move.sites, Move.arcs, Move.deleted] at hm
  apply make_fan <;> dsimp [pin, sons, dads, pout] <;> grind (splits := 20)

private theorem Move.frame_fan {G : Digraph V} {f : V} {s : Move V} {g : Frame V}
    (hs : Matches G f s) (he : s.frame f = some g) : g.certifies G := by
  cases s with
  | fork => simp [frame] at he
  | one _ _ _ _ _ t =>
    cases t <;> simp only [frame, Option.some.injEq] at he <;> subst g
    · exact fan_one_false hs
    · exact fan_one_true hs
  | pair _ _ _ _ _ _ _ t =>
    cases t <;> simp only [frame, Option.some.injEq] at he <;> subst g
    · exact fan_pair_false hs
    · exact fan_pair_true hs

private theorem Frame.eq_or_flip {G : Digraph V} {g h : Frame V} (hg : g.certifies G)
    (hh : h.certifies G) (hr : g.r = h.r) : g = h ∨ g.flip = h := by
  obtain ⟨r, p, q, u, v, a, b, c⟩ := g
  obtain ⟨r', p', q', u', v', a', b', c'⟩ := h
  dsimp at hr
  subst r'
  change Fan G r p q u v a b c at hg
  change Fan G r p' q' u' v' a' b' c' at hh
  have e₁ := hg.edges
  have e₂ := hh.edges
  obtain ⟨d, dp, dq, dr, da, db, dc, ip, iq, ir, ia, ib, ic, op, oq, orc⟩ := hg
  obtain ⟨d', dp', dq', dr', da', db', dc', ip', iq', ir', ia', ib', ic', op', oq', orc'⟩ := hh
  dsimp [pin, pout, sons, dads] at *
  simp only [Frame.flip, Frame.mk.injEq]
  by_cases hp : p = p'
  · left
    repeat' apply And.intro
    all_goals grind
  · right
    repeat' apply And.intro
    all_goals grind

private def retAt (G : Digraph V) (f z : V) : Prop :=
  inDegree G z = 2 ∧ (G.Adj z f ∨ ∃ w, G.Adj w f ∧ G.Adj w z)

private theorem Fan.ret_at {G : Digraph V} {r p q u v a b c f z : V} (F : Fan G r p q u v a b c)
    (h : f = c ∨ f = a ∨ f = b) : retAt G f z ↔ z = r := by
  have he := F.edges
  obtain ⟨dif, dp, dq, dr, da, db, dc, ip, iq, ir, ia, ib, ic, op, oq, orc⟩ := F
  dsimp [pin, pout, dads, sons, retAt] at *
  rcases h with rfl | rfl | rfl <;> grind

omit [Fintype V] in
private theorem fork_tables {G : Digraph V} {f u a w : V} (hs : Move.Matches G f (.fork u a w)) :
    pin G f w ∧ pin G w u ∧ pin G a w ∧ sons G w a f ∧ (∀ x, ¬ G.Adj f x) := by
  obtain ⟨hd, hm⟩ := hs
  simp [Move.Distinct] at hd
  simp [Move.sites, Move.arcs, Move.deleted] at hm
  dsimp [pin, sons]
  repeat' apply And.intro
  all_goals grind

private theorem Move.retAt_iff {G : Digraph V} {f z : V} {s : Move V} (hs : s.Matches G f) :
    retAt G f z ↔ s.ret = some z := by
  cases s with
  | fork u a w =>
    obtain ⟨iF, iw, ia, ow, _⟩ := fork_tables hs
    have dF := degree_pin iF
    have dw := degree_pin iw
    have da := degree_pin ia
    simp only [ret, reduceCtorEq, iff_false]
    dsimp [retAt, pin, sons] at *
    grind
  | one u a p q r t =>
    cases t
    · exact (fan_one_false hs).ret_at (.inl rfl) |>.trans (by simp [ret, eq_comm])
    · exact (fan_one_true hs).ret_at (.inr (.inr rfl)) |>.trans (by simp [ret, eq_comm])
  | pair u a v b p q r t =>
    cases t
    · exact (fan_pair_false hs).ret_at (.inl rfl) |>.trans (by simp [ret, eq_comm])
    · exact (fan_pair_true hs).ret_at (.inr (.inl rfl)) |>.trans (by simp [ret, eq_comm])

omit [Fintype V] in
private theorem Move.fork_of_none {s : Move V} {f : V} (h : s.frame f = none) :
    ∃ u a w, s = .fork u a w := by cases s <;> simp_all [frame]

omit [Fintype V] in
private theorem Move.map_frame (s : Move V) (f : V) : (s.frame f).map Frame.r = s.ret := by
  cases s <;> rfl

omit [Fintype V] in
/-- **Uniqueness of a matching local description.** If two descriptions match the same graph $G$
at $f$, they agree, with the edge pair unordered only in the unrotated case.

Source: [ATLAS, *Unique generation of tree-child and normal networks by leaf and reticulation
insertion* (Theorem (tree-child networks))][atlasTreeChildGeneration]. -/
theorem Move.same_of_matches [Finite V] {G : Digraph V} {f : V} {s t : Move V}
    (hs : s.Matches G f) (ht : t.Matches G f) : s.Same t := by
  let instVertices : Fintype V := Fintype.ofFinite V
  have heq : s.ret = t.ret := by
    cases hx : s.ret with
    | some x => exact ((retAt_iff ht).mp ((retAt_iff hs).mpr hx)).symm
    | none =>
      cases hy : t.ret with
      | none => rfl
      | some y => exact hx.symm.trans ((retAt_iff hs).mp ((retAt_iff ht).mpr hy))
  cases h₁ : s.frame f with
  | none =>
    have hn : t.frame f = none := by
      cases h₂ : t.frame f with
      | none => rfl
      | some g => rw [← s.map_frame f, ← t.map_frame f, h₁, h₂] at heq; contradiction
    obtain ⟨u, a, w, rfl⟩ := fork_of_none h₁
    obtain ⟨v, b, z, rfl⟩ := fork_of_none hn
    obtain ⟨if₁, iw, ia, ow, _⟩ := fork_tables hs
    obtain ⟨if₂, iz, ib, oz, _⟩ := fork_tables ht
    have d₁ := hs.1
    have d₂ := ht.1
    simp [Distinct] at d₁ d₂
    dsimp [pin, sons] at *
    left
    have hwf := (if₁ w).mpr rfl
    have huw := (iw u).mpr rfl
    have hwa := (ia w).mpr rfl
    grind
  | some g =>
    cases h₂ : t.frame f with
    | none => rw [← s.map_frame f, ← t.map_frame f, h₁, h₂] at heq; contradiction
    | some j =>
      have hr : g.r = j.r := by simpa [← s.map_frame f, ← t.map_frame f, h₁, h₂] using heq
      obtain equal | equal := Frame.eq_or_flip (frame_fan hs h₁) (frame_fan ht h₂) hr
      · left
        rw [← (read_frame hs.1 h₁).1, ← (read_frame ht.1 h₂).1, equal]
      · have same := (read_frame hs.1 h₁).2
        rwa [equal, (read_frame ht.1 h₂).1] at same

open Classical in
private structure Census (G : Digraph V) (f : V) (s : Move V) : Prop where
  marked : Move.Marked G f s
  outdeg : ∀ z ∈ s.deleted f, outDegree G z = if z = f then 0 else if s.ret = some z then 1 else 2
  child : ∀ z ∈ s.deleted f, z ≠ f → ∃ y, G.Adj z y ∧ inDegree G y = 1

private theorem Move.sink_of_matches {G : Digraph V} {s : Move V} {f : V} (h : s.Matches G f) :
    outDegree G f = 0 := by
  have hd := h.1
  have hD : f ∈ s.deleted f := by cases s <;> simp [deleted]
  rw [← child_count, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro y
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rw [h.2 f y (.inl hD)]
  cases s with
  | fork => simp_all [Distinct, arcs]; grind
  | one _ _ _ _ _ t => cases t <;> simp_all [Distinct, arcs] <;> grind
  | pair _ _ _ _ _ _ _ t => cases t <;> simp_all [Distinct, arcs] <;> grind

private theorem Fan.outdeg {G : Digraph V} {r p q u v a b c : V} (F : Fan G r p q u v a b c) :
    outDegree G p = 2 ∧ outDegree G q = 2 ∧ outDegree G r = 1 := by
  have da := F.da
  have db := F.db
  have dr := F.dr
  exact ⟨degree_sons (by grind) F.outP, degree_sons (by grind) F.outQ, degree_pout F.outR⟩

private theorem Move.census {G : Digraph V} {s : Move V} {f : V} (h : s.Matches G f) :
    Census G f s := by
  have hf₀ := Move.sink_of_matches h
  have hd := h.1
  cases s with
  | fork u a w =>
    obtain ⟨fi, wi, ai, wo, _⟩ := fork_tables h
    have df := degree_pin fi
    have dw := degree_pin wi
    have da := degree_pin ai
    have daf : a ≠ f := by simp [Distinct] at hd; tauto
    have dout := degree_sons daf wo
    have he := (ai w).mpr rfl
    refine ⟨⟨h, ?_, ?_, ?_⟩, ?_, ?_⟩ <;> simp_all [deleted, ret, sites, Distinct]; grind
  | one u a p q r t =>
    cases t
    · have F := fan_one_false h
      have degrees := F.outdeg
      have he := F.edges
      obtain ⟨dif, dp, dq, dr, da, db, dc, ip, iq, ir, ia, ib, ic, op, oq, orc⟩ := F
      refine ⟨⟨h, ?_, ?_, ?_⟩, ?_, ?_⟩ <;> simp_all [deleted, ret, sites, Distinct] <;> grind
    · have F := fan_one_true h
      have degrees := F.outdeg
      have he := F.edges
      obtain ⟨dif, dp, dq, dr, da, db, dc, ip, iq, ir, ia, ib, ic, op, oq, orc⟩ := F
      refine ⟨⟨h, ?_, ?_, ?_⟩, ?_, ?_⟩ <;> simp_all [deleted, ret, sites, Distinct] <;> grind
  | pair u a v b p q r t =>
    cases t
    · have F := fan_pair_false h
      have degrees := F.outdeg
      have he := F.edges
      obtain ⟨dif, dp, dq, dr, da, db, dc, ip, iq, ir, ia, ib, ic, op, oq, orc⟩ := F
      refine ⟨⟨h, ?_, ?_, ?_⟩, ?_, ?_⟩ <;> simp_all [deleted, ret, sites, Distinct] <;> grind
    · have F := fan_pair_true h
      have degrees := F.outdeg
      have he := F.edges
      obtain ⟨dif, dp, dq, dr, da, db, dc, ip, iq, ir, ia, ib, ic, op, oq, orc⟩ := F
      refine ⟨⟨h, ?_, ?_, ?_⟩, ?_, ?_⟩ <;> simp_all [deleted, ret, sites, Distinct] <;> grind

open Classical in
/-- **Degrees at an insertion neighborhood.** Every old site head has indegree one. In $D$,
indegree is two only at $r$ and one elsewhere; outdegree is zero at $f$, one at $r$ and two
elsewhere. Every vertex of $D\setminus\{f\}$ has a child of indegree one.

Source: [ATLAS, *Unique generation of tree-child and normal networks by leaf and reticulation
insertion* (Theorem (tree-child networks))][atlasTreeChildGeneration]. -/
theorem Move.neighborhood_laws {G : Digraph V} {s : Move V} {f : V} (h : s.Matches G f) :
    (∀ z, (∃ u, (u, z) ∈ s.sites) → inDegree G z = 1) ∧
    (∀ z ∈ s.deleted f, inDegree G z = if s.ret = some z then 2 else 1) ∧
    (∀ z ∈ s.deleted f, outDegree G z = if z = f then 0 else if s.ret = some z then 1 else 2) ∧
    ∀ z ∈ s.deleted f, z ≠ f → ∃ y, G.Adj z y ∧ inDegree G y = 1 :=
  ⟨(census h).marked.oldHead, (census h).marked.degree, (census h).outdeg, (census h).child⟩

/-- **Existence of a matching neighborhood.** Every presentation in $\mathrm{TCN}_{k+1}(n+1)$ has
a local insertion description at the last leaf.

Source: [ATLAS, *Unique generation of tree-child and normal networks by leaf and reticulation
insertion* (Theorem (tree-child networks))][atlasTreeChildGeneration]. -/
theorem exists_matching_move {n k : ℕ} (N : LeafLabelledPresentation (n + 1) (k + 1)) :
    ∃ s, Move.Matches N.val.1 (N.val.2 (Fin.last n)) s := by
  obtain ⟨s, hs⟩ := marked_exists N
  exact ⟨s, hs.pattern⟩

namespace Move

/-- **Tree edges specified by the sites.** Set $W=V\setminus D_f(s)$ and
$H=\{y:\exists u,\ (u,y)\in S_s\}$. The site condition is
$\forall x\in W,\ \forall y\in W\cap H,\ M(x,y)\iff(x,y)\in S_s$.
On a proper description the named tail is therefore the unique parent of its head.

Source: [ATLAS, *Unique generation of tree-child and normal networks by leaf and reticulation
insertion* (Theorem (tree-child networks))][atlasTreeChildGeneration]. -/
def TreeSites (f : V) (s : Move V) (M : Digraph {z // z ∉ s.deleted f}) : Prop :=
  ∀ x y, (∃ u, (u, y.val) ∈ s.sites) → (M.Adj x y ↔ (x.val, y.val) ∈ s.sites)

/-- **Ancestry guard for rotation.** Let $W=V\setminus D_f(s)$ and $<_M$ be strict ancestry in the
retained graph. For a rotated pair with first head $a$ and other head $b$, the guard is
$G_f(s,M)\iff(\{a,b\}\subseteq W\Rightarrow a\not<_M b)$. For every other move,
$G_f(s,M)=\top$. The guard compares the old heads, not their tails.

Source: [ATLAS, *Unique generation of tree-child and normal networks by leaf and reticulation
insertion* (Theorem (tree-child networks))][atlasTreeChildGeneration]. -/
def Guard (f : V) (s : Move V) (M : Digraph {v // v ∉ s.deleted f}) : Prop :=
  match s with
  | .pair _ a _ b _ _ _ true => ∀ ha hb, ¬ TransGen M.Adj ⟨a, ha⟩ ⟨b, hb⟩
  | _ => True

/-- **Additional admissibility for a normal insertion.**
Write $W=V\setminus D_f(s)$ and $O_M(a,b)$ for the
obstructing reticulate-edge predicate on the smaller graph. The guard is $H_f(L,M)=\top$ for a
fork and $H_f(S,M)=\bot$ for a single edge. For a pair with heads $a,b$ and rotation flag $t$,
$H_f(P,M)\iff\bigl(\{a,b\}\subseteq W\Rightarrow
(a\not<_M b\land b\not<_M a\land(t=1\Rightarrow\neg O_M(a,b)))\bigr)$.
Interchanging the heads gives the symmetric rotation test.

Source: [ATLAS, *Unique generation of tree-child and normal networks by leaf and reticulation
insertion* (Theorem (normal networks))][atlasTreeChildGeneration]. -/
def NormalGuard (f : V) (s : Move V) (M : Digraph {v // v ∉ s.deleted f}) : Prop :=
  match s with
  | .fork .. => True
  | .one .. => False
  | .pair _ a _ b _ _ _ t => ∀ ha hb, ¬ TransGen M.Adj ⟨a, ha⟩ ⟨b, hb⟩ ∧
      ¬ TransGen M.Adj ⟨b, hb⟩ ⟨a, ha⟩ ∧ (t = true → ¬ Obstructed M ⟨a, ha⟩ ⟨b, hb⟩)

end Move

private theorem order_with_edge {U : Type*} [Finite U] {M : Digraph U} {a b : U}
    (hc : M.IsAcyclic) (hd : a ≠ b) (hn : ¬ TransGen M.Adj a b) :
    ∃ l : U → ℕ, (∀ x y, M.Adj x y → l x < l y) ∧ l b < l a := by
  let instOrderVertices : Fintype U := Fintype.ofFinite U
  let E : Digraph U := ⟨fun x y => M.Adj x y ∨ (x = b ∧ y = a)⟩
  have trace {x y : U} (hp : TransGen E.Adj x y) :
      TransGen M.Adj x y ∨ ReflTransGen M.Adj x b ∧ ReflTransGen M.Adj a y := by
    induction hp with
    | single h =>
      rcases h with h | ⟨rfl, rfl⟩
      · exact .inl (.single h)
      · exact .inr ⟨.refl, .refl⟩
    | tail _ he ih =>
      rcases he with hm | ⟨rfl, rfl⟩
      · rcases ih with h | ⟨hx, hy⟩
        · exact .inl (h.tail hm)
        · exact .inr ⟨hx, hy.tail hm⟩
      · rcases ih with h | h
        · exact .inr ⟨h.to_reflTransGen, .refl⟩
        · exact .inr ⟨h.1, .refl⟩
  have no : E.IsAcyclic := by
    intro x hp
    rcases trace hp with h | ⟨h₁, h₂⟩
    · exact hc x h
    · exact hn ((reflTransGen_iff_eq_or_transGen.mp (h₂.trans h₁)).resolve_left hd.symm)
  obtain ⟨τ, hτ⟩ := no.exists_isTopologicalOrder
  exact ⟨fun x => τ x, fun x y h => hτ (Or.inl h), hτ (Or.inr ⟨rfl, rfl⟩)⟩

open Classical in
private noncomputable def Move.height (f : V) (s : Move V) (l : V → ℕ) (x : V) : ℕ :=
  match s with
  | .fork _ a w => if x = w then 10 * l a + 1 else if x = f then 10 * l a + 2 else 10 * l x + 10
  | .one _ a p q r _ => if x = p then 10 * l a + 1 else if x = q then 10 * l a + 2 else
      if x = r then 10 * l a + 3 else if x = f then 10 * l a + 4 else 10 * l x + 10
  | .pair _ a _ b p q r _ => if x = p then 10 * l a + 1 else if x = q then 10 * l b + 1 else
      if x = r then 10 * max (l a) (l b) + 3 else if x = f then 10 * max (l a)
        (l b) + 4 else 10 * l x + 10

private def Move.before (s : Move V) (l : V → ℕ) : Prop :=
  match s with
  | .pair _ a _ b _ _ _ true => l b < l a
  | _ => True

omit [Fintype V] in
private theorem Move.height_old {s : Move V} {f x : V} {l : V → ℕ} (hx : x ∉ s.deleted f) :
    s.height f l x = 10 * l x + 10 := by cases s <;> simp_all [deleted, height]

omit [Fintype V] in
private theorem Move.height_edge {f x y : V} {s : Move V} {l : V → ℕ} (hd : s.Distinct f)
    (hb : s.before l) (hsite : ∀ e ∈ s.sites, l e.1 < l e.2) (he : (x, y) ∈ s.arcs f) :
    s.height f l x < s.height f l y := by
  cases s with
  | fork => simp_all [Distinct, sites, arcs, height]; grind
  | one _ _ _ _ _ t => cases t <;> simp_all [Distinct, sites, arcs, height] <;> grind
  | pair _ _ _ _ _ _ _ t => cases t <;> simp_all [Distinct, sites, arcs, height, before] <;> grind

open Classical in
private noncomputable def extendHeight {D : Finset V} (l : {x // x ∉ D} → ℕ) (x : V) :=
  if h : x ∉ D then l ⟨x, h⟩ else 0

omit [Fintype V] in
open Classical in
private theorem Move.order_for [Finite V] {f : V} {s : Move V} {M : Digraph {v // v ∉ s.deleted f}}
    (hd : s.Distinct f) (hc : M.IsAcyclic) (hg : s.Guard f M) :
    ∃ l : {v // v ∉ s.deleted f} → ℕ, (∀ x y, M.Adj x y → l x < l y) ∧
      s.before (extendHeight l) := by
  let instVertices : Fintype V := Fintype.ofFinite V
  obtain ⟨τ, hτ⟩ := hc.exists_isTopologicalOrder
  cases s with
  | fork | one => exact ⟨fun x => τ x, fun _ _ h => hτ h, trivial⟩
  | pair u a v b p q r t =>
    cases t with
    | false => exact ⟨fun x => τ x, fun _ _ h => hτ h, trivial⟩
    | true =>
      simp [Distinct] at hd
      have ha : a ∉ ({p, q, r, f} : Finset V) := by simp; grind
      have hb : b ∉ ({p, q, r, f} : Finset V) := by simp; grind
      obtain ⟨l, hl, hm⟩ := order_with_edge hc (show (⟨a, ha⟩ : {v // v ∉ _}) ≠ ⟨b, hb⟩ from by
        intro he; have eq := congrArg Subtype.val he; grind) (hg ha hb)
      exact ⟨l, hl, by simpa [before, extendHeight, deleted, ha, hb] using hm⟩

omit [Fintype V] in
/-- **Acyclicity of guarded expansion.** An acyclic smaller graph with the prescribed tree sites
expands to a DAG whenever the head below a rotated reticulation does not reach the other head.

Source: [ATLAS, *Unique generation of tree-child and normal networks by leaf and reticulation
insertion* (Operations and Theorem (tree-child networks))][atlasTreeChildGeneration]. -/
theorem Move.expand_acyclic [Finite V] {f : V} {s : Move V} {M : Digraph {v // v ∉ s.deleted f}}
    (hd : s.Distinct f) (ht : s.TreeSites f M) (hc : M.IsAcyclic) (hg : s.Guard f M) :
    (s.expand f M).IsAcyclic := by
  let instVertices : Fintype V := Fintype.ofFinite V
  obtain ⟨l, hl, hb⟩ := s.order_for hd hc hg
  let L := extendHeight l
  have sitesRise (e : V × V) (he : e ∈ s.sites) : L e.1 < L e.2 := by
    have outside {m : Move V} (h : m.Distinct f) (hxy : e ∈ m.sites) :
        e.1 ∉ m.deleted f ∧ e.2 ∉ m.deleted f := by
      obtain ⟨u, a⟩ := e
      cases m <;> simp_all [Distinct, sites, deleted] <;> grind
    obtain ⟨hx, hy⟩ := outside hd he
    have hxy := (ht ⟨e.1, hx⟩ ⟨e.2, hy⟩ ⟨e.1, he⟩).mpr he
    simpa [L, extendHeight, hx, hy] using hl _ _ hxy
  have rise {x y : V} (he : (s.expand f M).Adj x y) : s.height f L x < s.height f L y := by
    rcases he with h | ⟨hx, hy, h, _⟩
    · exact height_edge hd hb sitesRise h
    · rw [height_old hx, height_old hy]
      have hxy : L x < L y := by simpa [L, extendHeight, hx, hy] using hl _ _ h
      omega
  have along {x y : V} (hp : TransGen
    (s.expand f M).Adj x y) : s.height f L x < s.height f L y := by
    induction hp with
    | single h => exact rise h
    | tail _ h ih => exact Nat.lt_trans ih (rise h)
  exact fun _ hp => Nat.lt_irrefl _ (along hp)

attribute [inherit_doc Move.Distinct] Move.Distinct.eq_1
attribute [inherit_doc Move.Distinct] Move.Distinct.eq_2
attribute [inherit_doc Move.Distinct] Move.Distinct.eq_3

attribute [inherit_doc Move.Matches] Move.Matches.eq_1

attribute [inherit_doc Move.Same] Move.Same.eq_1

attribute [inherit_doc Move.arcs] Move.arcs.eq_1
attribute [inherit_doc Move.arcs] Move.arcs.eq_2
attribute [inherit_doc Move.arcs] Move.arcs.eq_3

attribute [inherit_doc Move.deleted] Move.deleted.eq_1
attribute [inherit_doc Move.deleted] Move.deleted.eq_2
attribute [inherit_doc Move.deleted] Move.deleted.eq_3

attribute [inherit_doc Move.expand] Move.expand.eq_1

attribute [inherit_doc Move.perm] Move.perm.eq_1
attribute [inherit_doc Move.perm] Move.perm.eq_2
attribute [inherit_doc Move.perm] Move.perm.eq_3

attribute [inherit_doc Move.ret] Move.ret.eq_1
attribute [inherit_doc Move.ret] Move.ret.eq_2
attribute [inherit_doc Move.ret] Move.ret.eq_3

attribute [inherit_doc Move.sites] Move.sites.eq_1
attribute [inherit_doc Move.sites] Move.sites.eq_2
attribute [inherit_doc Move.sites] Move.sites.eq_3

end Domains.Biology.Phylogenetics.TreeChildNetworkReduction
