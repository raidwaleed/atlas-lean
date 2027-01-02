/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# PARTITION INTO CLIQUES for K₃,₃-free graphs belongs to NP

Source:
M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the
Theory of NP-Completeness*, W. H. Freeman (1979), problem [GT15] PARTITION INTO CLIQUES (the
unrestricted problem);
M. R. Cerioli, L. Faria, T. O. Ferreira, C. A. J. Martinhon, F. Protti and B. Reed, "Partition
into cliques for cubic graphs: Planar case, complexity and approximation", Discrete Applied
Mathematics 156(12) (2008), 2270-2278, doi:10.1016/j.dam.2007.10.015 (NP-complete for planar
cubic graphs).
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import MathlibExt.Computability.BinaryNatEncoding
public import MathlibExt.Computability.Complexity
public import CSLibExt.Complexity.NPComplete.PartitionIntoCliquesDefs
public import CSLibExt.Complexity.NPComplete.DominatingSetK33FreeDefs
public import CSLibExt.Complexity.NPComplete.PartitionIntoCliquesK33FreeDefs
import CSLibExt.Complexity.NPComplete.PartitionIntoCliquesSparseCertificate
import CSLibExt.Computability.Complexity.PairedCertificates
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import Mathlib.Combinatorics.SimpleGraph.Operations
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Data.Set.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.SetTheory.Cardinal.Order
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.ReduceModChar

/-!
# PARTITION INTO CLIQUES for K₃,₃-free graphs belongs to NP

An instance `(n, E, K)` is a yes-instance when `E` is a simple edge list on the vertices
`0, …, n - 1`, `0 < K ≤ n`, the graph has no subgraph homeomorphic to `K₃,₃`, and its vertices split
into at most `K` cliques. The certificate has two independent parts. The clique partition is
certified by the edge-list certificate of
`CSLibExt.Complexity.NPComplete.PartitionIntoCliquesSparseCertificate`. This module certifies that
the graph has no subgraph homeomorphic to `K₃,₃`.

The declarations below are in the namespace
`MetaMathlibExt.Complexity.NPComplete.PartitionIntoCliquesK33Free`.

## Main definitions

* `WellFormed`: well-formed PARTITION INTO CLIQUES instances whose graph has no subgraph
  homeomorphic to `K₃,₃`.
* `partitionIntoCliquesK33FreeDec`: the decision problem.

Both are defined in `CSLibExt.Complexity.NPComplete.PartitionIntoCliquesK33FreeDefs`.

## Main results

* `partitionIntoCliquesK33Free_mem_NP`: the decision problem belongs to NP.

## The certificate for the absence of `K₃,₃`

A certificate lists the edges of an auxiliary graph `H` containing the edges of `G`, an index for
every endpoint of an edge of `G`, and for every active index `j` at most two *attachment vertices*,
which are adjacent in `H` when there are two. The indexed vertices of index `j` and the attachment
vertices of `j` form the *piece* `j`. Every edge of `H` between indexed vertices from a smaller
index to `j` starts at an attachment vertex of `j`, so the active subgraph of `H` covering `G` is
glued from its pieces along cliques of size at most two. Every active piece has at most five
vertices, which the certificate names, or a
*parity certificate*: a bit `ρ(ab, c)` for every edge `ab` and vertex `c` of the piece such that any
two edges `ab` and `cd` of the piece without a common end satisfy
`ρ(ab, c) + ρ(ab, d) + ρ(cd, a) + ρ(cd, b) = [c < a] + [d < a] + [c < b] + [d < b]` modulo two.

*Soundness.* The equations add up along walks. For the nine walks that join three vertices to three
vertices in a `K₃,₃`, the equations of the eighteen pairs of disjoint walks add up to `0 = 1`, so a
piece with a parity certificate contains no `K₃,₃`; a piece with at most five vertices contains none
either. Gluing along a clique with at most two vertices creates no `K₃,₃`, since `K₃,₃` stays
connected when two vertices are removed.

*Completeness.* Extend `G` to an edge-maximal graph `H` without `K₃,₃`. If `H` is not 3-connected,
its two vertices of any separation are adjacent, and a separation with the smallest first side cuts
off a piece that is 3-connected or has at most five vertices; the rest is handled by induction. A
3-connected graph without `K₃,₃` other than `K₅` has a parity certificate, by induction on the
number of vertices: contract an edge `xy` such that the graph stays 3-connected. The contracted
graph is not `K₅`, since splitting a vertex of `K₅` creates a `K₃,₃`, so it has a parity
certificate. It extends if the bits of the edges at `x` for the vertex `y` and of the edges at `y`
for the vertex `x` solve a linear system. If `x` and `y` have three common neighbours, the graph is
`K₅` or contains a `K₃,₃`. Otherwise the system is solvable when its equations cancel around every
rectangle: for neighbours `a, a'` of `x` and `b, b'` of `y`, the rest of the graph contains either
disjoint paths from `a` to `a'` and from `b` to `b'`, which give this condition, or four connected
sets around a cycle through `a, b, a', b'`, which with `x` and `y` give a `K₃,₃`.

The proof works with models of `K₃,₃` as a minor: six disjoint connected sets, joined in the pattern
of `K₃,₃`. A graph has such a model exactly when it has a subgraph homeomorphic to `K₃,₃`.

The vertex count `n` is binary and may be exponential in the length of the input. For any yes-
instance, `check_complete` constructs a witness whose active lists only mention endpoints of edges
and indices bounded by their count (using zero as the default in unused vertex-name slots), so its
encoded length is bounded by a polynomial (arbitrary accepted certificates may carry ignored extra
entries).
-/

namespace MetaMathlibExt.Complexity.NPComplete.PartitionIntoCliquesK33Free

open MetaMathlibExt.Complexity.NPComplete.PartitionIntoCliques
  (PartitionIntoCliquesInstance Graph PartitionIntoCliquesFeasible)
open MetaMathlibExt.Complexity.NPComplete.DominatingSetK33Free (HasK33Subdivision)

section Models

variable {V W : Type*} {G H : SimpleGraph V} {S T X Y Z : Set V}

/-! ### Connected sets -/

-- A nonempty set `X` is connected in `G` when a set that meets `X` and is closed under the edges
-- inside `X` contains `X`.
private def Conn (G : SimpleGraph V) (X : Set V) : Prop :=
  X.Nonempty ∧ ∀ U : Set V, (∀ a ∈ X, a ∈ U → ∀ b ∈ X, G.Adj a b → b ∈ U) →
    ∀ a ∈ X, a ∈ U → X ⊆ U

-- An edge joins `X` to `Y`.
private def Touch (G : SimpleGraph V) (X Y : Set V) : Prop := ∃ a ∈ X, ∃ b ∈ Y, G.Adj a b

private theorem Touch.symm (h : Touch G X Y) : Touch G Y X := by
  obtain ⟨a, ha, b, hb, h⟩ := h
  exact ⟨b, hb, a, ha, h.symm⟩

private theorem conn_singleton {V : Type*} {G : SimpleGraph V} (v : V) : Conn G {v} := by
  refine ⟨⟨v, rfl⟩, fun U _ a ha hU => ?_⟩
  rintro b rfl
  rwa [Set.mem_singleton_iff.mp ha] at hU

-- A connected set that is cut into two nonempty parts has an edge across the cut.
private theorem Conn.cross (h : Conn G X) (U : Set V) {a b : V} (ha : a ∈ X) (haU : a ∈ U)
    (hb : b ∈ X) (hbU : b ∉ U) : ∃ p ∈ X, p ∈ U ∧ ∃ q ∈ X, q ∉ U ∧ G.Adj p q := by
  by_contra! hc
  exact hbU (h.2 U (fun p hp hpU q hq hpq => by_contra fun hqU => hc p hp hpU q hq hqU hpq)
    a ha haU hb)

-- A nonempty set that is not connected splits into two nonempty parts without edges between them.
private theorem exists_split (hne : X.Nonempty) (h : ¬ Conn G X) :
    ∃ J ⊆ X, J.Nonempty ∧ (X \ J).Nonempty ∧ ∀ a ∈ J, ∀ b ∈ X, b ∉ J → ¬ G.Adj a b := by
  simp only [Conn, hne, true_and, not_forall] at h
  obtain ⟨U, hU, a, ha, haU, hX⟩ := h
  obtain ⟨b, hb, hbU⟩ := Set.not_subset.mp hX
  exact ⟨X ∩ U, Set.inter_subset_left, ⟨a, ha, haU⟩, ⟨b, hb, fun h => hbU h.2⟩,
    fun p hp q hq hqJ hpq => hqJ ⟨hq, hU p hp.1 hp.2 q hq hpq⟩⟩

-- Two connected sets that meet or are joined by an edge have a connected union.
private theorem Conn.union (hX : Conn G X) (hY : Conn G Y) (h : (X ∩ Y).Nonempty ∨ Touch G X Y) :
    Conn G (X ∪ Y) := by
  refine ⟨hX.1.mono Set.subset_union_left, fun U hU a ha haU => ?_⟩
  have cX : ∀ a ∈ X, a ∈ U → X ⊆ U := hX.2 U fun a ha haU b hb => hU a (.inl ha) haU b (.inl hb)
  have cY : ∀ a ∈ Y, a ∈ U → Y ⊆ U := hY.2 U fun a ha haU b hb => hU a (.inr ha) haU b (.inr hb)
  have key : X ⊆ U ∧ Y ⊆ U := by
    rcases h with ⟨z, hz, hz'⟩ | ⟨p, hp, q, hq, hpq⟩
    · rcases ha with ha | ha
      · exact ⟨cX a ha haU, cY z hz' (cX a ha haU hz)⟩
      · exact ⟨cX z hz (cY a ha haU hz'), cY a ha haU⟩
    · rcases ha with ha | ha
      · exact ⟨cX a ha haU, cY q hq (hU p (.inl hp) (cX a ha haU hp) q (.inr hq) hpq)⟩
      · exact ⟨cX p hp (hU q (.inr hq) (cY a ha haU hq) p (.inl hp) hpq.symm), cY a ha haU⟩
  exact Set.union_subset key.1 key.2

-- Replacing the vertices of a connected set by connected sets, joined along its edges, gives a
-- connected set.
private theorem Conn.biUnion {G' : SimpleGraph W} {Z : Set W} {Y : W → Set V} (hZ : Conn G' Z)
    (hY : ∀ z ∈ Z, Conn G (Y z)) (ht : ∀ z ∈ Z, ∀ w ∈ Z, G'.Adj z w → Touch G (Y z) (Y w)) :
    Conn G (⋃ z ∈ Z, Y z) := by
  obtain ⟨z₀, hz₀⟩ := hZ.1
  obtain ⟨v₀, hv₀⟩ := (hY z₀ hz₀).1
  refine ⟨⟨v₀, Set.mem_biUnion hz₀ hv₀⟩, fun U hU a ha haU => ?_⟩
  obtain ⟨z, hz, haz⟩ := Set.mem_iUnion₂.mp ha
  have cl : ∀ z ∈ Z, ∀ a ∈ Y z, a ∈ U → Y z ⊆ U := fun z hz => (hY z hz).2 U fun a ha haU b hb =>
    hU a (Set.mem_biUnion hz ha) haU b (Set.mem_biUnion hz hb)
  refine Set.iUnion₂_subset
    (hZ.2 {z | Y z ⊆ U} (fun z hz hzU w hw hzw => ?_) z hz (cl z hz a haz haU))
  obtain ⟨p, hp, q, hq, hpq⟩ := ht z hz w hw hzw
  exact cl w hw q hq (hU p (Set.mem_biUnion hz hp) (hzU hp) q (Set.mem_biUnion hw hq) hpq)

private theorem Conn.mono (h : Conn G X) (hle : ∀ a ∈ X, ∀ b ∈ X, G.Adj a b → H.Adj a b) :
    Conn H X :=
  ⟨h.1, fun U hU => h.2 U fun a ha haU b hb hab => hU a ha haU b hb (hle a ha b hb hab)⟩

-- Two vertices of a connected set are joined by a walk inside it.
private theorem Conn.exists_walk (h : Conn G X) {a b : V} (ha : a ∈ X) (hb : b ∈ X) :
    ∃ p : G.Walk a b, ∀ v ∈ p.support, v ∈ X := by
  refine h.2 {b | ∃ p : G.Walk a b, ∀ v ∈ p.support, v ∈ X} ?_ a ha ⟨.nil, by simpa using ha⟩ hb
  rintro c - ⟨p, hp⟩ d hd hcd
  refine ⟨p.concat hcd, fun v hv => ?_⟩
  rw [SimpleGraph.Walk.support_concat, List.mem_append] at hv
  rcases hv with hv | hv
  · exact hp v hv
  · rw [List.mem_singleton.mp hv]
    exact hd

private theorem conn_support {a b : V} (p : G.Walk a b) : Conn G {v | v ∈ p.support} := by
  induction p with
  | nil => simpa using conn_singleton _
  | @cons a c b h p ih =>
    have : {v | v ∈ (SimpleGraph.Walk.cons h p).support} = {a} ∪ {v | v ∈ p.support} := by
      ext v
      simp
    rw [this]
    exact (conn_singleton a).union ih (.inr ⟨a, rfl, c, p.start_mem_support, h⟩)

/-! ### Models of `K₃,₃` -/

-- Six disjoint connected subsets of `S`, three of each colour, with an edge between any two of
-- different colours: a model of `K₃,₃` as a minor.
private structure IsModel (G : SimpleGraph V) (S : Set V) (X : Bool × Fin 3 → Set V) : Prop where
  sub : ∀ i, X i ⊆ S
  conn : ∀ i, Conn G (X i)
  disj : ∀ i j, i ≠ j → ∀ z ∈ X i, z ∉ X j
  touch : ∀ i j, i.1 ≠ j.1 → Touch G (X i) (X j)

-- The graph `G` has a model of `K₃,₃` inside `S`.
private def K33 (G : SimpleGraph V) (S : Set V) : Prop := ∃ X, IsModel G S X

private theorem K33.mono (h : K33 G S) (hST : S ⊆ T)
    (hle : ∀ a ∈ S, ∀ b ∈ S, G.Adj a b → H.Adj a b) :
    K33 H T := by
  obtain ⟨X, h⟩ := h
  refine ⟨X, fun i => (h.sub i).trans hST, fun i => (h.conn i).mono fun a ha b hb =>
    hle a (h.sub i ha) b (h.sub i hb), h.disj, fun i j hij => ?_⟩
  obtain ⟨a, ha, b, hb, hab⟩ := h.touch i j hij
  exact ⟨a, ha, b, hb, hle a (h.sub i ha) b (h.sub j hb) hab⟩

-- Six explicit sets.
private theorem K33.mk6 {P₀ P₁ P₂ Q₀ Q₁ Q₂ : Set V}
    (hs : ∀ X ∈ [P₀, P₁, P₂, Q₀, Q₁, Q₂], X ⊆ S ∧ Conn G X)
    (hd : [P₀, P₁, P₂, Q₀, Q₁, Q₂].Pairwise fun X Y => ∀ z ∈ X, z ∉ Y)
    (ht : ∀ P ∈ [P₀, P₁, P₂], ∀ Q ∈ [Q₀, Q₁, Q₂], Touch G P Q) : K33 G S := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
    List.pairwise_cons, List.Pairwise.nil, and_true] at hs hd ht
  obtain ⟨p₀, p₁, p₂, q₀, q₁, q₂⟩ := hs
  obtain ⟨⟨t₀₀, t₀₁, t₀₂⟩, ⟨t₁₀, t₁₁, t₁₂⟩, t₂₀, t₂₁, t₂₂⟩ := ht
  refine ⟨fun i => bif i.1 then ![Q₀, Q₁, Q₂] i.2 else ![P₀, P₁, P₂] i.2, ?_, ?_, ?_, ?_⟩
  · rintro ⟨_ | _, i⟩ <;> fin_cases i
    exacts [p₀.1, p₁.1, p₂.1, q₀.1, q₁.1, q₂.1]
  · rintro ⟨_ | _, i⟩ <;> fin_cases i
    exacts [p₀.2, p₁.2, p₂.2, q₀.2, q₁.2, q₂.2]
  · rintro ⟨_ | _, i⟩ ⟨_ | _, j⟩ hij z hz hz' <;> fin_cases i <;> fin_cases j <;>
      simp at hij hz hz' <;> grind
  · have key : ∀ i j : Fin 3, Touch G (![P₀, P₁, P₂] i) (![Q₀, Q₁, Q₂] j) := by
      intro i j
      fin_cases i <;> fin_cases j <;> assumption
    rintro ⟨_ | _, i⟩ ⟨_ | _, j⟩ hij
    exacts [absurd rfl hij, key i j, (key j i).symm, absurd rfl hij]

-- A model in a minor lifts to the graph.
private theorem K33.lift {G' : SimpleGraph W} {S' : Set W} (Y : W → Set V)
    (hsub : ∀ z ∈ S', Y z ⊆ S) (hconn : ∀ z ∈ S', Conn G (Y z))
    (hdisj : ∀ z ∈ S', ∀ w ∈ S', ∀ v ∈ Y z, v ∈ Y w → z = w)
    (htouch : ∀ z ∈ S', ∀ w ∈ S', G'.Adj z w → Touch G (Y z) (Y w)) (h : K33 G' S') : K33 G S := by
  obtain ⟨X, h⟩ := h
  refine ⟨fun i => ⋃ z ∈ X i, Y z, fun i => Set.iUnion₂_subset fun z hz => hsub z (h.sub i hz),
    fun i => (h.conn i).biUnion (fun z hz => hconn z (h.sub i hz))
      fun z hz w hw => htouch z (h.sub i hz) w (h.sub i hw), fun i j hij v hv hv' => ?_,
    fun i j hij => ?_⟩
  · obtain ⟨z, hz, hvz⟩ := Set.mem_iUnion₂.mp hv
    obtain ⟨w, hw, hvw⟩ := Set.mem_iUnion₂.mp hv'
    have := hdisj z (h.sub i hz) w (h.sub j hw) v hvz hvw
    exact h.disj i j hij z hz (this ▸ hw)
  · obtain ⟨a, ha, b, hb, hab⟩ := h.touch i j hij
    obtain ⟨p, hp, q, hq, hpq⟩ := htouch a (h.sub i ha) b (h.sub j hb) hab
    exact ⟨p, Set.mem_biUnion ha hp, q, Set.mem_biUnion hb hq, hpq⟩

open Classical in
-- The vertex `x` stands for `x` together with the set `R`, every other vertex for itself.
private noncomputable def absorb (x : V) (R : Set V) (z : V) : Set V :=
  if z = x then insert x R else {z}

private theorem mem_absorb {x z : V} {R : Set V} {v : V} :
    v ∈ absorb x R z ↔ v = z ∨ (z = x ∧ v ∈ R) := by
  unfold absorb
  split_ifs with h
  · simp [h]
  · simp [h]

private theorem conn_absorb {x : V} {R : Set V} (hc : Conn G (insert x R)) (z : V) :
    Conn G (absorb x R z) := by
  unfold absorb
  split_ifs
  · exact hc
  · exact conn_singleton z

private theorem touch_absorb {x z w : V} {R : Set V} (h : H.Adj z w)
    (hadj : H.Adj z w → G.Adj z w ∨ (z = x ∧ ∃ r ∈ R, G.Adj r w) ∨ (w = x ∧ ∃ r ∈ R, G.Adj z r)) :
    Touch G (absorb x R z) (absorb x R w) := by
  rcases hadj h with h | ⟨hz, r, hr, h⟩ | ⟨hw, r, hr, h⟩
  · exact ⟨z, mem_absorb.mpr (.inl rfl), w, mem_absorb.mpr (.inl rfl), h⟩
  · exact ⟨r, mem_absorb.mpr (.inr ⟨hz, hr⟩), w, mem_absorb.mpr (.inl rfl), h⟩
  · exact ⟨z, mem_absorb.mpr (.inl rfl), r, mem_absorb.mpr (.inr ⟨hw, hr⟩), h⟩

private theorem absorb_inj {x z w v : V} {R S' : Set V} (hd : ∀ z ∈ S', z ∉ R) (hz : z ∈ S')
    (hw : w ∈ S') (h : v ∈ absorb x R z) (h' : v ∈ absorb x R w) : z = w := by
  rw [mem_absorb] at h h'
  rcases h with rfl | ⟨rfl, h⟩ <;> rcases h' with rfl | ⟨rfl, h'⟩
  · rfl
  · exact absurd h' (hd _ hz)
  · exact absurd h (hd _ hw)
  · rfl

private theorem K33.of_absorb {x : V} {R S' : Set V} (hR : R ⊆ S) (hS' : S' ⊆ S)
    (hd : ∀ z ∈ S', z ∉ R) (hc : Conn G (insert x R))
    (hadj : ∀ z ∈ S', ∀ w ∈ S', H.Adj z w →
      G.Adj z w ∨ (z = x ∧ ∃ r ∈ R, G.Adj r w) ∨ (w = x ∧ ∃ r ∈ R, G.Adj z r))
    (h : K33 H S') : K33 G S :=
  h.lift (absorb x R)
    (fun z hz v hv => by
      rcases mem_absorb.mp hv with rfl | ⟨-, hv⟩
      exacts [hS' hz, hR hv])
    (fun z _ => conn_absorb hc z) (fun _ hz _ hw _ => absorb_inj hd hz hw)
    fun z hz w hw h => touch_absorb h (hadj z hz w hw)

-- A model of `K₃,₃` needs six vertices.
private theorem K33.six_le (h : K33 G S) (hS : S.Finite) : 6 ≤ S.ncard := by
  obtain ⟨X, h⟩ := h
  choose f hf using fun i => (h.conn i).1
  have hi : Function.Injective f := fun i j hij => by
    by_contra hne
    exact h.disj i j hne _ (hf i) (hij ▸ hf j)
  have := Set.ncard_le_ncard (s := Set.range f) (t := S)
    (by rintro _ ⟨i, rfl⟩; exact h.sub i (hf i)) hS
  rw [← Set.image_univ, Set.ncard_image_of_injective _ hi, Set.ncard_univ] at this
  simpa using this

/-! ### Two-sums -/

section Sum

variable {S₁ S₂ : Set V} {u v : V}

-- A connected set stays connected when it is cut down to one part of a gluing along a clique.
private theorem conn_part (hc : ∀ z ∈ S₁, z ∈ S₂ → ∀ w ∈ S₁, w ∈ S₂ → z ≠ w → G.Adj z w)
    (hno : ∀ p ∈ S₁, p ∉ S₂ → ∀ q ∈ S₂, q ∉ S₁ → ¬ G.Adj p q) (hX : Conn G X)
    (hs : X ⊆ S₁ ∪ S₂) (hne : (X ∩ S₁).Nonempty) : Conn G (X ∩ S₁) := by
  refine ⟨hne, fun U hU a ha haU => ?_⟩
  by_cases hm : ∃ c ∈ X, c ∈ S₁ ∧ c ∈ S₂ ∧ c ∈ U
  · obtain ⟨c, hcX, hc₁, hc₂, hcU⟩ := hm
    have hall : ∀ d ∈ X, d ∈ S₁ → d ∈ S₂ → d ∈ U := fun d hd h₁ h₂ => by
      by_cases hcd : c = d
      · exact hcd ▸ hcU
      · exact hU c ⟨hcX, hc₁⟩ hcU d ⟨hd, h₁⟩ (hc c hc₁ hc₂ d h₁ h₂ hcd)
    have := hX.2 {z | z ∈ S₁ → z ∈ U} (fun p hp hpU q hq hpq hq₁ => ?_) a ha.1 fun _ => haU
    · exact fun z hz => this hz.1 hz.2
    · by_cases hp₁ : p ∈ S₁
      · exact hU p ⟨hp, hp₁⟩ (hpU hp₁) q ⟨hq, hq₁⟩ hpq
      · by_cases hq₂ : q ∈ S₂
        · exact hall q hq hq₁ hq₂
        · exact absurd hpq.symm (hno q hq₁ hq₂ p ((hs hp).resolve_left hp₁) hp₁)
  · push Not at hm
    have := hX.2 {z | z ∈ S₁ ∧ z ∈ U} (fun p hp hpU q hq hpq => ?_) a ha.1 ⟨ha.2, haU⟩
    · exact fun z hz => (this hz.1).2
    · by_cases hq₁ : q ∈ S₁
      · exact ⟨hq₁, hU p ⟨hp, hpU.1⟩ hpU.2 q ⟨hq, hq₁⟩ hpq⟩
      · exact absurd hpq (hno p hpU.1 (fun h => hm p hp hpU.1 h hpU.2) q
          ((hs hq).resolve_left hq₁) hq₁)

-- If every set of a model lies in the first part or meets the clique, the first part has a model.
private theorem sum_side (hS : S ⊆ S₁ ∪ S₂)
    (hc : ∀ z ∈ S₁, z ∈ S₂ → ∀ w ∈ S₁, w ∈ S₂ → z ≠ w → G.Adj z w)
    (hno : ∀ p ∈ S₁, p ∉ S₂ → ∀ q ∈ S₂, q ∉ S₁ → ¬ G.Adj p q) {X : Bool × Fin 3 → Set V}
    (h : IsModel G S X)
    (hall : ∀ i, (∃ z ∈ X i, z ∈ S₁ ∧ z ∈ S₂) ∨ ∀ z ∈ X i, z ∈ S₁ ∧ z ∉ S₂) : K33 G S₁ := by
  refine ⟨fun i => X i ∩ S₁, fun i => Set.inter_subset_right, fun i =>
    conn_part hc hno (h.conn i) ((h.sub i).trans hS) ?_, fun i j hij z hz hz' =>
      h.disj i j hij z hz.1 hz'.1, fun i j hij => ?_⟩
  · rcases hall i with ⟨z, hz, h₁, -⟩ | hi
    · exact ⟨z, hz, h₁⟩
    · obtain ⟨z, hz⟩ := (h.conn i).1
      exact ⟨z, hz, (hi z hz).1⟩
  · obtain ⟨p, hp, q, hq, hpq⟩ := h.touch i j hij
    by_cases hb : p ∈ S₁ ∧ q ∈ S₁
    · exact ⟨p, ⟨hp, hb.1⟩, q, ⟨hq, hb.2⟩, hpq⟩
    have hp' := hS (h.sub i hp)
    have hq' := hS (h.sub j hq)
    have h₂ : p ∈ S₂ ∧ q ∈ S₂ := by
      by_cases hp₁ : p ∈ S₁
      · have hq₁ : q ∉ S₁ := fun h => hb ⟨hp₁, h⟩
        have hq₂ := hq'.resolve_left hq₁
        exact ⟨by_contra fun h => hno p hp₁ h q hq₂ hq₁ hpq, hq₂⟩
      · have hp₂ := hp'.resolve_left hp₁
        refine ⟨hp₂, by_contra fun h => ?_⟩
        exact hno q (hq'.resolve_right h) h p hp₂ hp₁ hpq.symm
    obtain ⟨z, hz, hz₁, hz₂⟩ := (hall i).resolve_right fun h => (h p hp).2 h₂.1
    obtain ⟨w, hw, hw₁, hw₂⟩ := (hall j).resolve_right fun h => (h q hq).2 h₂.2
    exact ⟨z, ⟨hz, hz₁⟩, w, ⟨hw, hw₁⟩, hc z hz₁ hz₂ w hw₁ hw₂ fun e => h.disj i j
      (fun e => hij (e ▸ rfl)) z hz (e ▸ hw)⟩

-- A graph glued from two parts along a clique with at most two vertices has a model of `K₃,₃`
-- only when one of the parts has one.
private theorem K33.sum (h : K33 G S) (hS : S ⊆ S₁ ∪ S₂) (hu : ∀ z ∈ S₁, z ∈ S₂ → z = u ∨ z = v)
    (hc : ∀ z ∈ S₁, z ∈ S₂ → ∀ w ∈ S₁, w ∈ S₂ → z ≠ w → G.Adj z w)
    (hno : ∀ p ∈ S₁, p ∉ S₂ → ∀ q ∈ S₂, q ∉ S₁ → ¬ G.Adj p q) : K33 G S₁ ∨ K33 G S₂ := by
  obtain ⟨X, h⟩ := h
  have hno' : ∀ p ∈ S₂, p ∉ S₁ → ∀ q ∈ S₁, q ∉ S₂ → ¬ G.Adj p q :=
    fun p hp hp' q hq hq' hpq => hno q hq hq' p hp hp' hpq.symm
  have hside : ∀ i, (∃ z ∈ X i, z ∈ S₁ ∧ z ∈ S₂) ∨ (∀ z ∈ X i, z ∈ S₁ ∧ z ∉ S₂) ∨
      ∀ z ∈ X i, z ∈ S₂ ∧ z ∉ S₁ := fun i => by
    by_cases hm : ∃ z ∈ X i, z ∈ S₁ ∧ z ∈ S₂
    · exact .inl hm
    push Not at hm
    have hs := (h.sub i).trans hS
    by_cases h₁ : ∃ z ∈ X i, z ∈ S₁
    · obtain ⟨z, hz, hz₁⟩ := h₁
      have := (h.conn i).2 S₁ (fun p hp hp₁ q hq hpq => by_contra fun hq₁ =>
        hno p hp₁ (hm p hp hp₁) q ((hs hq).resolve_left hq₁) hq₁ hpq) z hz hz₁
      exact .inr (.inl fun z hz => ⟨this hz, hm z hz (this hz)⟩)
    · push Not at h₁
      exact .inr (.inr fun z hz => ⟨(hs hz).resolve_left (h₁ z hz), h₁ z hz⟩)
  -- Of three disjoint sets, one misses the common vertices.
  have hfree : ∀ c : Bool, ∃ i : Fin 3, ¬ ∃ z ∈ X (c, i), z ∈ S₁ ∧ z ∈ S₂ := fun c => by
    by_contra! hall
    obtain ⟨z₀, h₀, h₀'⟩ := hall 0
    obtain ⟨z₁, h₁, h₁'⟩ := hall 1
    obtain ⟨z₂, h₂, h₂'⟩ := hall 2
    have d01 := h.disj (c, 0) (c, 1) (by simp) z₀ h₀
    have d02 := h.disj (c, 0) (c, 2) (by simp) z₀ h₀
    have d12 := h.disj (c, 1) (c, 2) (by simp) z₁ h₁
    have e₀ := hu z₀ h₀'.1 h₀'.2
    have e₁ := hu z₁ h₁'.1 h₁'.2
    have e₂ := hu z₂ h₂'.1 h₂'.2
    grind
  have hstep : ∀ {T₁ T₂ : Set V}, (∀ p ∈ T₁, p ∉ T₂ → ∀ q ∈ T₂, q ∉ T₁ → ¬ G.Adj p q) →
      ∀ i j, i.1 ≠ j.1 → (∀ z ∈ X i, z ∈ T₁ ∧ z ∉ T₂) → ¬ ∀ z ∈ X j, z ∈ T₂ ∧ z ∉ T₁ := by
    intro T₁ T₂ hT i j hij hi hj
    obtain ⟨p, hp, q, hq, hpq⟩ := h.touch i j hij
    exact hT p (hi p hp).1 (hi p hp).2 q (hj q hq).1 (hj q hq).2 hpq
  obtain ⟨i, hi⟩ := hfree false
  obtain ⟨j, hj⟩ := hfree true
  rcases (hside _).resolve_left hi with hi' | hi'
  · have hj' := ((hside _).resolve_left hj).resolve_right (hstep hno _ _ (by simp) hi')
    refine .inl (sum_side hS hc hno h fun k => ?_)
    rcases hside k with hk | hk | hk
    · exact .inl hk
    · exact .inr hk
    · obtain ⟨_ | _, k⟩ := k
      · exact absurd hk (hstep hno _ _ (by simp) hj')
      · exact absurd hk (hstep hno _ _ (by simp) hi')
  · have hj' := ((hside _).resolve_left hj).resolve_left (hstep hno' _ _ (by simp) hi')
    refine .inr (sum_side (Set.union_comm S₁ S₂ ▸ hS)
      (fun z h₂ h₁ w hw₂ hw₁ => hc z h₁ h₂ w hw₁ hw₂) hno' h fun k => ?_)
    rcases hside k with ⟨z, hz, hz₁, hz₂⟩ | hk | hk
    · exact .inl ⟨z, hz, hz₂, hz₁⟩
    · obtain ⟨_ | _, k⟩ := k
      · exact absurd hk (hstep hno' _ _ (by simp) hj')
      · exact absurd hk (hstep hno' _ _ (by simp) hi')
    · exact .inr hk

end Sum

end Models

section Parity

variable {V W : Type*} {G H : SimpleGraph V} {S T X Y Z : Set V}

/-! ### Parity certificates -/

-- For every edge `ab` and vertex `c` a parity `ρ a b c`, and a tournament `ℓ`, such that the
-- crossing parities of two edges without a common end cancel.
private structure IsSol (G : SimpleGraph V) (S : Set V) (ℓ : V → V → ZMod 2)
    (ρ : V → V → V → ZMod 2) :
    Prop where
  anti : ∀ u v, u ≠ v → ℓ u v + ℓ v u = 1
  eq : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ d ∈ S, a ≠ c → a ≠ d → b ≠ c → b ≠ d → G.Adj a b → G.Adj c d →
    ρ a b c + ρ a b d + (ρ c d a + ρ c d b) = ℓ c a + ℓ d a + (ℓ c b + ℓ d b)

-- The graph `G` has a parity certificate on `S`.
private def HT (G : SimpleGraph V) (S : Set V) : Prop := ∃ ℓ ρ, IsSol G S ℓ ρ

private theorem HT.mono (h : HT G S) (hTS : T ⊆ S) (hle : ∀ a ∈ T, ∀ b ∈ T, H.Adj a b → G.Adj a b) :
    HT H T := by
  obtain ⟨ℓ, ρ, h⟩ := h
  exact ⟨ℓ, ρ, h.anti, fun a ha b hb c hc d hd h₁ h₂ h₃ h₄ hab hcd =>
    h.eq a (hTS ha) b (hTS hb) c (hTS hc) d (hTS hd) h₁ h₂ h₃ h₄ (hle a ha b hb hab)
      (hle c hc d hd hcd)⟩

-- The sum of the parities along a walk.
private def along (ρ : V → V → V → ZMod 2) (v : V) : ∀ {a b : V}, G.Walk a b → ZMod 2
  | _, _, .nil => 0
  | a, _, .cons (v := c) _ p => ρ a c v + along ρ v p

variable {ℓ : V → V → ZMod 2} {ρ : V → V → V → ZMod 2}

-- The equations along a walk against a disjoint edge add up.
private theorem IsSol.walk_edge (h : IsSol G S ℓ ρ) {c d : V} (hc : c ∈ S) (hd : d ∈ S)
    (hcd : G.Adj c d) :
    ∀ {a b : V} (p : G.Walk a b), (∀ v ∈ p.support, v ∈ S ∧ v ≠ c ∧ v ≠ d) →
      ρ c d a + ρ c d b + (along ρ c p + along ρ d p) = ℓ a c + ℓ b c + (ℓ a d + ℓ b d)
  | _, _, .nil, _ => by
    simp only [along]
    linear_combination (norm := (ring_nf; reduce_mod_char))
  | a, b, .cons (v := e) hae p, hp => by
    have ha := hp a (by simp)
    have he := hp e (by simp)
    have h₁ := h.eq c hc d hd a ha.1 e he.1 ha.2.1.symm he.2.1.symm ha.2.2.symm he.2.2.symm hcd hae
    have h₂ := h.walk_edge hc hd hcd p fun v hv => hp v (by simp [hv])
    simp only [along]
    linear_combination (norm := (ring_nf; reduce_mod_char)) h₁ + h₂

-- The equations along two disjoint walks add up.
private theorem IsSol.walk_walk (h : IsSol G S ℓ ρ) {c d : V} (q : G.Walk c d)
    (hq : ∀ v ∈ q.support, v ∈ S) :
    ∀ {a b : V} (p : G.Walk a b), (∀ v ∈ p.support, v ∈ S ∧ v ∉ q.support) →
      along ρ c p + along ρ d p + (along ρ a q + along ρ b q) = ℓ c a + ℓ d a + (ℓ c b + ℓ d b)
  | _, _, .nil, _ => by
    simp only [along]
    linear_combination (norm := (ring_nf; reduce_mod_char))
  | a, b, .cons (v := e) hae p, hp => by
    have ha := hp a (by simp)
    have he := hp e (by simp)
    have h₁ := h.walk_edge ha.1 he.1 hae q fun v hv => ⟨hq v hv, fun e => ha.2 (e ▸ hv),
      fun e => he.2 (e ▸ hv)⟩
    have h₂ := h.walk_walk q hq p fun v hv => hp v (by simp [hv])
    simp only [along]
    linear_combination (norm := (ring_nf; reduce_mod_char)) h₁ + h₂

-- A parity certificate excludes `K₃,₃`: the eighteen equations for the pairs of disjoint paths
-- add up to `0 = 1`.
private theorem HT.not_K33 (h : HT G S) : ¬ K33 G S := by
  rintro ⟨X, hX⟩
  obtain ⟨ℓ, ρ, h⟩ := h
  choose x hx using fun i => (hX.conn i).1
  have hw : ∀ i j : Fin 3, ∃ p : G.Walk (x (false, i)) (x (true, j)),
      ∀ v ∈ p.support, v ∈ X (false, i) ∪ X (true, j) := fun i j =>
    ((hX.conn _).union (hX.conn _) (.inr (hX.touch _ _ (by simp)))).exists_walk
      (.inl (hx _)) (.inr (hx _))
  choose p hp using hw
  have key : ∀ i j k l : Fin 3, i ≠ k → j ≠ l → _ := fun i j k l hik hjl =>
    h.walk_walk (p k l) (fun v hv => (hp k l v hv).elim (fun h => hX.sub _ h) fun h => hX.sub _ h)
      (p i j) fun v hv => by
        refine ⟨(hp i j v hv).elim (fun h => hX.sub _ h) fun h => hX.sub _ h, fun hv' => ?_⟩
        rcases hp i j v hv with h₁ | h₁ <;> rcases hp k l v hv' with h₂ | h₂
        · exact hX.disj _ _ (by simp [hik]) v h₁ h₂
        · exact hX.disj _ _ (by simp) v h₁ h₂
        · exact hX.disj _ _ (by simp) v h₁ h₂
        · exact hX.disj _ _ (by simp [hjl]) v h₁ h₂
  have hℓ : ∀ j l : Fin 3, j ≠ l →
      ℓ (x (true, j)) (x (true, l)) + ℓ (x (true, l)) (x (true, j)) = 1 :=
    fun j l hjl => h.anti _ _ fun e =>
      hX.disj (true, j) (true, l) (by simp [hjl]) _ (hx _) (e ▸ hx _)
  have : (0 : ZMod 2) = 1 := by
    linear_combination (norm := (ring_nf; reduce_mod_char))
      key 0 0 1 1 (by decide) (by decide) + key 0 0 1 2 (by decide) (by decide) +
      key 0 1 1 0 (by decide) (by decide) + key 0 1 1 2 (by decide) (by decide) +
      key 0 2 1 0 (by decide) (by decide) + key 0 2 1 1 (by decide) (by decide) +
      key 0 0 2 1 (by decide) (by decide) + key 0 0 2 2 (by decide) (by decide) +
      key 0 1 2 0 (by decide) (by decide) + key 0 1 2 2 (by decide) (by decide) +
      key 0 2 2 0 (by decide) (by decide) + key 0 2 2 1 (by decide) (by decide) +
      key 1 0 2 1 (by decide) (by decide) + key 1 0 2 2 (by decide) (by decide) +
      key 1 1 2 0 (by decide) (by decide) + key 1 1 2 2 (by decide) (by decide) +
      key 1 2 2 0 (by decide) (by decide) + key 1 2 2 1 (by decide) (by decide) +
      hℓ 0 1 (by decide) + hℓ 0 2 (by decide) + hℓ 1 2 (by decide)
  exact absurd this (by decide)

/-! ### Extension over a contracted edge -/

-- The graph `G` with the vertex `y` merged into `x`.
private def contract (G : SimpleGraph V) (x y : V) : SimpleGraph V where
  Adj a b := a ≠ b ∧ a ≠ y ∧ b ≠ y ∧ (G.Adj a b ∨ (a = x ∧ G.Adj y b) ∨ (b = x ∧ G.Adj a y))
  symm := ⟨fun a b h => ⟨h.1.symm, h.2.2.1, h.2.1, by
    rcases h.2.2.2 with h | ⟨h, h'⟩ | ⟨h, h'⟩
    · exact .inl h.symm
    · exact .inr (.inr ⟨h, h'.symm⟩)
    · exact .inr (.inl ⟨h, h'.symm⟩)⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

-- Solutions with `ρ a b c = ρ b a c`.
private def HTs (G : SimpleGraph V) (S : Set V) : Prop :=
  ∃ ℓ ρ, IsSol G S ℓ ρ ∧ ∀ a b c, ρ a b c = ρ b a c

open Classical in
-- A symmetric solution for the graph with the edge `xy` contracted extends to the graph when the
-- parities `α a` of the edges `xa` for `y` and `β b` of the edges `yb` for `x` solve the equations
-- of the pairs `xa`, `yb`.
private theorem HTs.extend {x y : V} (hxy : x ≠ y) {α β : V → ZMod 2}
    (h : IsSol (contract G x y) (S \ {y}) ℓ ρ) (hs : ∀ a b c, ρ a b c = ρ b a c) (hx : x ∈ S)
    (hM : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → a ≠ x → a ≠ y → b ≠ x → b ≠ y → G.Adj x a → G.Adj y b →
      ρ x a b + ρ x b a + (ℓ b x + ℓ x a + ℓ b a) = α a + β b) : HTs G S := by
  let r : V → V := fun v => if v = y then x else v
  have ry : r y = x := ite_eq_left rfl
  have rx : r x = x := ite_eq_right hxy
  have rv : ∀ v, v ≠ y → r v = v := fun v hv => ite_eq_right hv
  let ℓ' : V → V → ZMod 2 := fun u v =>
    if r u = r v then (if u = x ∧ v = y then 1 else 0) else ℓ (r u) (r v)
  let ρ' : V → V → V → ZMod 2 := fun a b c =>
    if r a = r b then 0 else if r c = r a then (if c = y then α b else β b)
      else if r c = r b then (if c = y then α a else β a) else ρ (r a) (r b) (r c)
  have hr : ∀ u v, u ≠ v → r u = r v → (u = x ∧ v = y) ∨ (u = y ∧ v = x) := by
    intro u v huv h
    simp only [r] at h
    grind
  have hsymm : ∀ a b c, ρ' a b c = ρ' b a c := by
    intro a b c
    simp only [ρ']
    grind
  have hanti : ∀ u v, u ≠ v → ℓ' u v + ℓ' v u = 1 := by
    intro u v huv
    simp only [ℓ']
    by_cases h' : r u = r v
    · rcases hr u v huv h' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [h', hxy, hxy.symm]
    · simp [h', Ne.symm h', h.anti _ _ h']
  -- The equation, up to exchanging the ends of the edges and the edges.
  let Q : V → V → V → V → Prop := fun a b c d =>
    ρ' a b c + ρ' a b d + (ρ' c d a + ρ' c d b) = ℓ' c a + ℓ' d a + (ℓ' c b + ℓ' d b)
  have q₁ : ∀ a b c d, Q a b c d → Q b a c d := fun a b c d h => by
    simp only [Q] at h ⊢
    rw [hsymm b a, hsymm b a]
    linear_combination h
  have q₂ : ∀ a b c d, a ≠ c → a ≠ d → b ≠ c → b ≠ d → Q a b c d → Q c d a b :=
    fun a b c d h₁ h₂ h₃ h₄ h => by
      simp only [Q] at h ⊢
      linear_combination (norm := (ring_nf; reduce_mod_char)) h + hanti a c h₁ + hanti a d h₂ +
        hanti b c h₃ + hanti b d h₄
  -- The edge `xy` against an edge that avoids `x` and `y`.
  have m₁ : ∀ c d, c ≠ x → c ≠ y → d ≠ x → d ≠ y → Q x y c d := by
    intro c d hcx hcy hdx hdy
    simp only [Q, ρ', ℓ', rx, ry, rv c hcy, rv d hdy, hcx, hdx, ite_true, ite_false, hcx.symm,
      hdx.symm]
    split_ifs <;> linear_combination (norm := (ring_nf; reduce_mod_char))
  -- An edge at `x` against an edge at `y`.
  have m₂ : ∀ b ∈ S, ∀ d ∈ S, b ≠ d → b ≠ x → b ≠ y → d ≠ x → d ≠ y → G.Adj x b → G.Adj y d →
      Q x b y d := by
    intro b hb d hd hbd hbx hby hdx hdy hxb hyd
    have := hM b hb d hd hbd hbx hby hdx hdy hxb hyd
    simp only [Q, ρ', ℓ', rx, ry, rv b hby, rv d hdy, hbx, hdx, hbx.symm, hdx.symm, ite_true,
      ite_false, hxy, hxy.symm, hbd, hbd.symm, and_false, false_and]
    linear_combination (norm := (ring_nf; reduce_mod_char)) this
  -- Two edges that stay disjoint after the contraction.
  have hadj : ∀ a b, r a ≠ r b → G.Adj a b → (contract G x y).Adj (r a) (r b) := by
    intro a b hab hG
    by_cases ha : a = y
    · subst ha
      rw [ry] at hab ⊢
      by_cases hb : b = a
      · exact absurd hG (hb ▸ G.irrefl)
      rw [rv b hb] at hab ⊢
      exact ⟨hab, hxy, hb, .inr (.inl ⟨rfl, hG⟩)⟩
    · rw [rv a ha] at hab ⊢
      by_cases hb : b = y
      · subst hb
        rw [ry] at hab ⊢
        exact ⟨hab, ha, hxy, .inr (.inr ⟨rfl, hG⟩)⟩
      · rw [rv b hb] at hab ⊢
        exact ⟨hab, ha, hb, .inl hG⟩
  have hrS : ∀ a ∈ S, r a ∈ S \ {y} := by
    intro a ha
    by_cases h : a = y
    · rw [h, ry]
      exact ⟨hx, hxy⟩
    · rw [rv a h]
      exact ⟨ha, h⟩
  have m₃ : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ d ∈ S, r a ≠ r b → r c ≠ r d → r a ≠ r c → r a ≠ r d →
      r b ≠ r c → r b ≠ r d → G.Adj a b → G.Adj c d → Q a b c d := by
    intro a ha b hb c hc d hd hab hcd hac had hbc hbd h₁ h₂
    have := h.eq _ (hrS a ha) _ (hrS b hb) _ (hrS c hc) _ (hrS d hd) hac had hbc hbd
      (hadj a b hab h₁) (hadj c d hcd h₂)
    simpa only [Q, ρ', ℓ', hab, hcd, hac, had, hbc, hbd, hac.symm, had.symm, hbc.symm, hbd.symm,
      ite_false] using this
  refine ⟨ℓ', ρ', ⟨hanti, fun a ha b hb c hc d hd hac had hbc hbd hab hcd => ?_⟩, hsymm⟩
  change Q a b c d
  by_cases e₁ : r a = r b
  · rcases hr a b hab.ne e₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact m₁ c d hac.symm hbc.symm had.symm hbd.symm
    · exact q₁ _ _ _ _ (m₁ c d hbc.symm hac.symm hbd.symm had.symm)
  by_cases e₂ : r c = r d
  · refine q₂ c d a b hac.symm hbc.symm had.symm hbd.symm ?_
    rcases hr c d hcd.ne e₂ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact m₁ a b hac had hbc hbd
    · exact q₁ _ _ _ _ (m₁ a b had hac hbd hbc)
  -- An end of `ab` and an end of `cd` are merged.
  have m₄ : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ d ∈ S, a ≠ c → a ≠ d → b ≠ c → b ≠ d → G.Adj a b →
      G.Adj c d → r a = r c → Q a b c d := by
    intro a ha b hb c hc d hd hac had hbc hbd hab hcd e
    rcases hr a c hac e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact m₂ b hb d hd hbd hab.ne' hbc had.symm hcd.ne' hab hcd
    · exact q₂ _ _ _ _ hac.symm hbc.symm had.symm hbd.symm
        (m₂ d hd b hb hbd.symm hcd.ne' had.symm hbc hab.ne' hcd hab)
  have hsw : ∀ a b c d, a ≠ c → a ≠ d → b ≠ c → b ≠ d → Q a b d c → Q a b c d :=
    fun a b c d h₁ h₂ h₃ h₄ h => q₂ _ _ _ _ h₁.symm h₃.symm h₂.symm h₄.symm
      (q₁ _ _ _ _ (q₂ _ _ _ _ h₂ h₁ h₄ h₃ h))
  by_cases e₃ : r a = r c
  · exact m₄ a ha b hb c hc d hd hac had hbc hbd hab hcd e₃
  by_cases e₄ : r a = r d
  · exact hsw _ _ _ _ hac had hbc hbd (m₄ a ha b hb d hd c hc had hac hbd hbc hab hcd.symm e₄)
  by_cases e₅ : r b = r c
  · exact q₁ _ _ _ _ (m₄ b hb a ha c hc d hd hbc hbd hac had hab.symm hcd e₅)
  by_cases e₆ : r b = r d
  · exact q₁ _ _ _ _ (hsw _ _ _ _ hbc hbd hac had
      (m₄ b hb a ha d hd c hc hbd hbc had hac hab.symm hcd.symm e₆))
  exact m₃ a ha b hb c hc d hd e₁ e₂ e₃ e₄ e₅ e₆ hab hcd

-- A matrix over `𝔽₂`, given off the diagonal, whose rectangles sum to zero is a sum of a function
-- of the row and a function of the column. Here the rows `A` are columns too, and there are two.
private theorem solve_aux {M : V → V → ZMod 2} {A B : Set V}
    (h4 : ∀ a ∈ A, ∀ a' ∈ A, ∀ b ∈ B, ∀ b' ∈ B, a ≠ a' → b ≠ b' → a ≠ b → a ≠ b' →
      a' ≠ b → a' ≠ b' → M a b + M a b' + (M a' b + M a' b') = 0)
    (h3 : ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, a ∈ B → b ∈ B → c ∈ B → a = b ∨ a = c ∨ b = c) (hAB : A ⊆ B)
    (hA : ∃ a ∈ A, ∃ b ∈ A, a ≠ b) :
    ∃ α β : V → ZMod 2, ∀ a ∈ A, ∀ b ∈ B, a ≠ b → M a b = α a + β b := by
  classical
  obtain ⟨c, hc, c', hc', hcc⟩ := hA
  have hA : ∀ a ∈ A, a = c ∨ a = c' := fun a ha => by
    have := h3 a ha c hc c' hc' (hAB ha) (hAB hc) (hAB hc')
    grind
  obtain ⟨κ, hκ⟩ : ∃ κ : ZMod 2, ∀ b ∈ B, b ≠ c → b ≠ c' → M c b + M c' b = κ := by
    by_cases h : ∃ b₁ ∈ B, b₁ ≠ c ∧ b₁ ≠ c'
    · obtain ⟨b₁, hb₁, h₁, h₂⟩ := h
      refine ⟨M c b₁ + M c' b₁, fun b hb hbc hbc' => ?_⟩
      by_cases hbb : b = b₁
      · rw [hbb]
      · linear_combination (norm := (ring_nf; reduce_mod_char)) h4 c hc c' hc' b hb b₁ hb₁ hcc hbb
          hbc.symm h₁.symm hbc'.symm h₂.symm
    · push Not at h
      exact ⟨0, fun b hb h₁ h₂ => absurd (h b hb h₁) h₂⟩
  refine ⟨fun a => if a = c then 0 else κ, fun b => if b = c then M c' c + κ else M c b, ?_⟩
  intro a ha b hb hab
  rcases hA a ha with rfl | rfl
  · simp [hab.symm]
  · by_cases hbc : b = c
    · subst hbc
      simp only [hab, ite_true, ite_false]
      linear_combination (norm := (ring_nf; reduce_mod_char))
    · simp only [hcc.symm, hbc, ite_false]
      linear_combination (norm := (ring_nf; reduce_mod_char)) hκ b hb hbc hab.symm

-- The same without the inclusion `A ⊆ B`, when no three elements are common to `A` and `B`.
private theorem solve {M : V → V → ZMod 2} {A B : Set V}
    (h4 : ∀ a ∈ A, ∀ a' ∈ A, ∀ b ∈ B, ∀ b' ∈ B, a ≠ a' → b ≠ b' → a ≠ b → a ≠ b' →
      a' ≠ b → a' ≠ b' → M a b + M a b' + (M a' b + M a' b') = 0)
    (h3 : ∀ a b c, a ∈ A → b ∈ A → c ∈ A → a ∈ B → b ∈ B → c ∈ B → a = b ∨ a = c ∨ b = c)
    (hA : ∃ a ∈ A, ∃ b ∈ A, a ≠ b) (hB : ∃ a ∈ B, ∃ b ∈ B, a ≠ b) :
    ∃ α β : V → ZMod 2, ∀ a ∈ A, ∀ b ∈ B, a ≠ b → M a b = α a + β b := by
  by_cases hAB : A ⊆ B
  · exact solve_aux h4 (fun a ha b hb c hc => h3 a b c ha hb hc) hAB hA
  by_cases hBA : B ⊆ A
  · obtain ⟨α, β, h⟩ := solve_aux (M := fun b a => M a b) (A := B) (B := A)
      (fun b hb b' hb' a ha a' ha' h₁ h₂ h₃ h₄ h₅ h₆ => by
        linear_combination h4 a ha a' ha' b hb b' hb' h₂ h₁ h₃.symm h₅.symm h₄.symm h₆.symm)
      (fun a ha b hb c hc ha' hb' hc' => h3 a b c ha' hb' hc' ha hb hc) hBA hB
    exact ⟨β, α, fun a ha b hb hab => by rw [h b hb a ha hab.symm, add_comm]⟩
  obtain ⟨a₀, ha₀, ha₀'⟩ := Set.not_subset.mp hAB
  obtain ⟨b₀, hb₀, hb₀'⟩ := Set.not_subset.mp hBA
  refine ⟨fun a => M a b₀, fun b => M a₀ b + M a₀ b₀, fun a ha b hb hab => ?_⟩
  by_cases h₁ : a = a₀
  · subst h₁
    linear_combination (norm := (ring_nf; reduce_mod_char))
  by_cases h₂ : b = b₀
  · subst h₂
    linear_combination (norm := (ring_nf; reduce_mod_char))
  linear_combination (norm := (ring_nf; reduce_mod_char)) h4 a ha a₀ ha₀ b hb b₀ hb₀ h₁ h₂ hab
    (fun e => hb₀' (e ▸ ha)) (fun e => ha₀' (e ▸ hb)) (fun e => ha₀' (e ▸ hb₀))

end Parity

section ThreeConnected

variable {V W : Type*} {G H : SimpleGraph V} {S T X Y Z K : Set V}

private theorem mem_two {b x y : V} : b ∈ S \ {x, y} ↔ b ∈ S ∧ b ≠ x ∧ b ≠ y := by simp

private theorem mem_three {b x y z : V} :
    b ∈ S \ {x, y, z} ↔ b ∈ S ∧ b ≠ x ∧ b ≠ y ∧ b ≠ z := by simp

-- A set with at least four elements has one outside any three given ones.
private theorem exists_fourth (hcard : 4 ≤ S.ncard) (x y z : V) :
    ∃ w ∈ S, w ≠ x ∧ w ≠ y ∧ w ≠ z := by
  by_contra! h
  have h₀ : S ⊆ {x, y, z} := fun w hw => by
    by_contra hc
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hc
    exact hc.2.2 (h w hw hc.1 hc.2.1)
  have h₁ := Set.ncard_le_ncard h₀ (by simp)
  have h₂ := Set.ncard_insert_le x {y, z}
  have h₃ := Set.ncard_insert_le y {z}
  rw [Set.ncard_singleton] at h₃
  omega

/-! ### A contractible edge of a 3-connected graph -/

-- If no edge is contractible, a separation `x, y, z` with `xy` an edge leads to one with a smaller
-- side `J`, which is impossible.
private theorem three_no_sep (h3 : ∀ u v, Conn G (S \ {u, v})) (hS : S.Finite) (hcard : 5 ≤ S.ncard)
    (hc : ∀ x ∈ S, ∀ y ∈ S, G.Adj x y → ∃ v, ¬ Conn G (S \ {x, y, v})) :
    ∀ (n : ℕ) (x y z : V) (J : Set V), x ∈ S → y ∈ S → G.Adj x y → J ⊆ S \ {x, y, z} →
      J.Nonempty → (∃ r ∈ S \ {x, y, z}, r ∉ J) →
      (∀ a ∈ J, ∀ b ∈ S \ {x, y, z}, b ∉ J → ¬ G.Adj a b) → J.ncard = n → False := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro x y z J hx hy hxy hJ ⟨j, hj⟩ ⟨r, hr, hrJ⟩ hcl hn
  -- The third vertex `z` has a neighbour `w` in `J`.
  have hj' := mem_three.mp (hJ hj)
  have hr' := mem_three.mp hr
  obtain ⟨w, -, hw, z', hz', hzJ, hwz⟩ := (h3 x y).cross J (a := j) (b := r)
    (mem_two.mpr ⟨hj'.1, hj'.2.1, hj'.2.2.1⟩) hj (mem_two.mpr ⟨hr'.1, hr'.2.1, hr'.2.2.1⟩) hrJ
  have hz₂ := mem_two.mp hz'
  have hzz : z' = z := by
    by_contra hne
    exact hcl w hw z' (mem_three.mpr ⟨hz₂.1, hz₂.2.1, hz₂.2.2, hne⟩) hzJ hwz
  subst hzz
  have hwS := hJ hw
  obtain ⟨v, hv⟩ := hc z' hz'.1 w hwS.1 hwz.symm
  -- A part of the rest that avoids `x` and `y` lies in `J` up to closure, and is smaller.
  have key : ∀ D ⊆ S \ {z', w, v}, D.Nonempty → (∃ r ∈ S \ {z', w, v}, r ∉ D) →
      (∀ a ∈ D, ∀ b ∈ S \ {z', w, v}, b ∉ D → ¬ G.Adj a b) → x ∉ D → y ∉ D → False := by
    rintro D hD ⟨d, hd⟩ ⟨e, he, heD⟩ hDc hxD hyD
    have hd' := mem_three.mp (hD hd)
    have he' := mem_three.mp he
    obtain ⟨p, -, hp, q, hq, hqD, hpq⟩ := (h3 z' v).cross D (a := d) (b := e)
      (mem_two.mpr ⟨hd'.1, hd'.2.1, hd'.2.2.2⟩) hd (mem_two.mpr ⟨he'.1, he'.2.1, he'.2.2.2⟩) heD
    have hq' := mem_two.mp hq
    have hqw : q = w := by
      by_contra hne
      exact hDc p hp q (mem_three.mpr ⟨hq'.1, hq'.2.1, hne, hq'.2.2⟩) hqD hpq
    subst hqw
    have hpS := hD hp
    have hpx : p ≠ x := fun h => hxD (h ▸ hp)
    have hpy : p ≠ y := fun h => hyD (h ▸ hp)
    have hpJ : p ∈ J := by
      by_contra hpJ
      exact hcl q hw p (mem_three.mpr ⟨hpS.1, hpx, hpy, (mem_three.mp hpS).2.1⟩) hpJ hpq.symm
    refine ih (D ∩ J).ncard ?_ z' q v (D ∩ J) hz'.1 hwS.1 hwz.symm
      (Set.inter_subset_left.trans hD) ⟨p, hp, hpJ⟩ ⟨e, he, fun h => heD h.1⟩ ?_ rfl
    · rw [← hn]
      exact Set.ncard_lt_ncard ⟨Set.inter_subset_right, fun h => hqD (h hw).1⟩
        (hS.subset (hJ.trans Set.sdiff_subset))
    · rintro a ⟨haD, haJ⟩ b hb hbDJ hab
      have hbD : b ∈ D := by_contra fun h => hDc a haD b hb h hab
      have hbJ : b ∉ J := fun h => hbDJ ⟨hbD, h⟩
      refine hcl a haJ b ⟨hb.1, ?_⟩ hbJ hab
      rintro (h | h | h)
      exacts [hxD (h ▸ hbD), hyD (h ▸ hbD), hb.2 (.inl h)]
  have hne : (S \ {z', w, v}).Nonempty := by
    obtain ⟨e, he, h⟩ := exists_fourth (S := S) (by omega) z' w v
    exact ⟨e, mem_three.mpr ⟨he, h⟩⟩
  obtain ⟨D, hD, hDn, ⟨e, he, heD⟩, hDc⟩ := exists_split hne hv
  obtain ⟨d, hd⟩ := hDn
  by_cases hxy' : x ∉ D ∧ y ∉ D
  · exact key D hD ⟨d, hd⟩ ⟨e, he, heD⟩ hDc hxy'.1 hxy'.2
  · refine key ((S \ {z', w, v}) \ D) Set.sdiff_subset ⟨e, he, heD⟩ ⟨d, hD hd, fun h => h.2 hd⟩
      (fun a ha b hb hbD hab => ?_) (fun hxD => ?_) fun hyD => ?_
    · have : b ∈ D := by_contra fun h => hbD ⟨hb, h⟩
      exact hDc b this a ha.1 ha.2 hab.symm
    · have hyD : y ∈ D := by_contra fun h => hxy' ⟨hxD.2, h⟩
      exact hDc y hyD x hxD.1 hxD.2 hxy.symm
    · have hxD : x ∈ D := by_contra fun h => hxy' ⟨h, hyD.2⟩
      exact hDc x hxD y hyD.1 hyD.2 hxy

private theorem exists_edge (h3 : ∀ u v, Conn G (S \ {u, v})) (hcard : 2 < S.ncard) :
    ∃ x ∈ S, ∃ y ∈ S, G.Adj x y := by
  obtain ⟨c, hc, d, hd, e, he, hcd, hce, hde⟩ :=
    (Set.two_lt_ncard (Set.finite_of_ncard_pos (by omega))).mp hcard
  obtain ⟨p, hp, -, q, hq, -, hpq⟩ := (h3 e e).cross {c} (a := c) (b := d) (by simp [hc, hce]) rfl
    (by simp [hd, hde]) hcd.symm
  exact ⟨p, hp.1, q, hq.1, hpq⟩

-- A 3-connected graph with at least five vertices has an edge that can be contracted: it stays
-- connected when the ends of the edge and any third vertex are removed.
private theorem exists_contractible_edge (h3 : ∀ u v, Conn G (S \ {u, v})) (hS : S.Finite)
    (hcard : 5 ≤ S.ncard) :
    ∃ x ∈ S, ∃ y ∈ S, G.Adj x y ∧ ∀ v, Conn G (S \ {x, y, v}) := by
  by_contra! hc
  obtain ⟨x, hx, y, hy, hxy⟩ := exists_edge h3 (by omega)
  obtain ⟨v, hv⟩ := hc x hx y hy hxy
  have hne : (S \ {x, y, v}).Nonempty := by
    obtain ⟨e, he, h⟩ := exists_fourth (S := S) (by omega) x y v
    exact ⟨e, mem_three.mpr ⟨he, h⟩⟩
  obtain ⟨J, hJ, hJn, ⟨r, hr, hrJ⟩, hcl⟩ := exists_split hne hv
  exact three_no_sep h3 hS hcard hc _ x y v J hx hy hxy hJ hJn ⟨r, hr, hrJ⟩ hcl rfl

/-! ### Components -/

-- The vertices of `X` that a connected subset of `X` joins to `v`.
private def comp (G : SimpleGraph V) (X : Set V) (v : V) : Set V :=
  {u | ∃ Y ⊆ X, Conn G Y ∧ v ∈ Y ∧ u ∈ Y}

private theorem comp_sub (v : V) : comp G X v ⊆ X := by
  rintro u ⟨Y, hY, -, -, hu⟩
  exact hY hu

private theorem mem_comp {v : V} (hv : v ∈ X) : v ∈ comp G X v :=
  ⟨{v}, by simpa using hv, conn_singleton v, rfl, rfl⟩

private theorem conn_comp {v : V} (hv : v ∈ X) : Conn G (comp G X v) := by
  refine ⟨⟨v, mem_comp hv⟩, fun U hU a ha haU => ?_⟩
  have cl : ∀ Y ⊆ X, Conn G Y → v ∈ Y → ∀ a ∈ Y, a ∈ U → Y ⊆ U := fun Y hY hc hvY =>
    hc.2 U fun p hp hpU q hq => hU p ⟨Y, hY, hc, hvY, hp⟩ hpU q ⟨Y, hY, hc, hvY, hq⟩
  obtain ⟨Y, hY, hc, hvY, haY⟩ := ha
  have hvU := cl Y hY hc hvY a haY haU hvY
  rintro u ⟨Z, hZ, hZc, hvZ, hu⟩
  exact cl Z hZ hZc hvZ v hvZ hvU hu

private theorem comp_closed {v a b : V} (ha : a ∈ comp G X v) (hb : b ∈ X) (hab : G.Adj a b) :
    b ∈ comp G X v := by
  obtain ⟨Y, hY, hc, hvY, haY⟩ := ha
  exact ⟨Y ∪ {b}, Set.union_subset hY (by simpa using hb),
    hc.union (conn_singleton b) (.inr ⟨a, haY, b, rfl, hab⟩), .inl hvY, .inr rfl⟩

/-! ### Three common neighbours of the ends of an edge -/

-- Here `W` is a component of the graph without `x, y, c₁, c₂, c₃` with neighbours `c₁, c₂, x`.
private theorem common_aux {x y c₁ c₂ c₃ : V} {W : Set V} (hx : x ∈ S) (hy : y ∈ S)
    (hxy : G.Adj x y) (h2 : ∀ u, Conn G ((S \ {x, y}) \ {u})) (h₁ : c₁ ∈ S \ {x, y})
    (h₂ : c₂ ∈ S \ {x, y})
    (h₃ : c₃ ∈ S \ {x, y}) (h₁₂ : c₁ ≠ c₂) (h₁₃ : c₁ ≠ c₃) (h₂₃ : c₂ ≠ c₃) (hx₁ : G.Adj x c₁)
    (hx₂ : G.Adj x c₂) (hx₃ : G.Adj x c₃) (hy₁ : G.Adj y c₁) (hy₂ : G.Adj y c₂)
    (hW : ∀ z ∈ W, z ∈ S \ {x, y} ∧ z ≠ c₁ ∧ z ≠ c₂ ∧ z ≠ c₃) (hWc : Conn G W)
    (hWcl : ∀ a ∈ W, ∀ b ∈ S \ {x, y}, b ≠ c₁ → b ≠ c₂ → b ≠ c₃ → G.Adj a b → b ∈ W)
    (t₁ : Touch G W {c₁}) (t₂ : Touch G W {c₂}) (t₃ : ¬ Touch G W {c₃}) (tx : Touch G W {x}) :
    K33 G S := by
  have hc₃ : c₃ ∈ (S \ {x, y}) \ {c₁, c₂} := mem_two.mpr ⟨h₃, h₁₃.symm, h₂₃.symm⟩
  have hCs := comp_sub (G := G) (X := (S \ {x, y}) \ {c₁, c₂}) c₃
  have hCc := conn_comp (G := G) hc₃
  have hCm := mem_comp (G := G) hc₃
  have hCcl := fun a b => comp_closed (G := G) (X := (S \ {x, y}) \ {c₁, c₂}) (v := c₃) (a := a)
    (b := b)
  generalize comp G ((S \ {x, y}) \ {c₁, c₂}) c₃ = C at hCs hCc hCm hCcl
  have hWC : ∀ z ∈ W, z ∉ C := by
    intro z hz hzC
    have := hCc.2 W (fun a _ haW b hb hab => ?_) z hzC hz hCm
    · exact (hW _ this).2.2.2 rfl
    · have hb' := mem_two.mp (hCs hb)
      exact hWcl a haW b hb'.1 hb'.2.1 hb'.2.2 (fun h => t₃ ⟨a, haW, b, h, hab⟩) hab
  have t₄ : Touch G C {c₁} := by
    obtain ⟨a, -, haC, b, hb, hbC, hab⟩ := (h2 c₂).cross C (a := c₃) (b := c₁) ⟨h₃, h₂₃.symm⟩ hCm
      ⟨h₁, h₁₂⟩ fun h => (hCs h).2 (.inl rfl)
    refine ⟨a, haC, b, ?_, hab⟩
    by_contra hbc
    exact hbC (hCcl a b haC (mem_two.mpr ⟨hb.1, hbc, hb.2⟩) hab)
  have t₅ : Touch G C {c₂} := by
    obtain ⟨a, -, haC, b, hb, hbC, hab⟩ := (h2 c₁).cross C (a := c₃) (b := c₂) ⟨h₃, h₁₃.symm⟩ hCm
      ⟨h₂, h₁₂.symm⟩ fun h => (hCs h).2 (.inr rfl)
    refine ⟨a, haC, b, ?_, hab⟩
    by_contra hbc
    exact hbC (hCcl a b haC (mem_two.mpr ⟨hb.1, hb.2, hbc⟩) hab)
  have hWS : W ⊆ S := fun z hz => (hW z hz).1.1
  have hCS : C ⊆ S := hCs.trans (Set.sdiff_subset.trans Set.sdiff_subset)
  refine K33.mk6 (P₀ := W) (P₁ := {y}) (P₂ := C) (Q₀ := {c₁}) (Q₁ := {c₂}) (Q₂ := {x}) ?_ ?_ ?_
  · simp [conn_singleton, hWS, hWc, hCS, hCc, hx, hy, h₁.1, h₂.1]
  · have wx : x ∉ W := fun h => (hW _ h).1.2 (.inl rfl)
    have wy : y ∉ W := fun h => (hW _ h).1.2 (.inr rfl)
    have d₁ : c₁ ∉ C := fun h => (hCs h).2 (.inl rfl)
    have d₂ : c₂ ∉ C := fun h => (hCs h).2 (.inr rfl)
    have dx : x ∉ C := fun h => (hCs h).1.2 (.inl rfl)
    have dy : y ∉ C := fun h => (hCs h).1.2 (.inr rfl)
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
      List.pairwise_cons, List.Pairwise.nil, and_true, Set.mem_singleton_iff, dy, hy₁.ne, hy₂.ne,
      hxy.ne', h₁₂, hx₁.ne', hx₂.ne', not_false_eq_true, true_and, false_imp_iff, implies_true]
    exact ⟨⟨fun z hz h => wy (h ▸ hz), hWC, fun z hz => (hW z hz).2.1, fun z hz => (hW z hz).2.2.1,
      fun z hz h => wx (h ▸ hz)⟩, fun z hz h => d₁ (h ▸ hz), fun z hz h => d₂ (h ▸ hz),
      fun z hz h => dx (h ▸ hz)⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨⟨t₁, t₂, tx⟩, ⟨⟨y, rfl, c₁, rfl, hy₁⟩, ⟨y, rfl, c₂, rfl, hy₂⟩, y, rfl, x, rfl, hxy.symm⟩,
      t₄, t₅, c₃, hCm, x, rfl, hx₃.symm⟩

-- The same when `W` is only known not to be joined to `c₃`.
private theorem common_aux₂ {x y c₁ c₂ c₃ : V} {W : Set V} (h3 : ∀ u v, Conn G (S \ {u, v}))
    (hx : x ∈ S) (hy : y ∈ S) (hxy : G.Adj x y) (h2 : ∀ u, Conn G ((S \ {x, y}) \ {u}))
    (h₁ : c₁ ∈ S \ {x, y}) (h₂ : c₂ ∈ S \ {x, y}) (h₃ : c₃ ∈ S \ {x, y}) (h₁₂ : c₁ ≠ c₂)
    (h₁₃ : c₁ ≠ c₃) (h₂₃ : c₂ ≠ c₃) (hx₁ : G.Adj x c₁) (hx₂ : G.Adj x c₂) (hx₃ : G.Adj x c₃)
    (hy₁ : G.Adj y c₁) (hy₂ : G.Adj y c₂) (hy₃ : G.Adj y c₃)
    (hW : ∀ z ∈ W, z ∈ S \ {x, y} ∧ z ≠ c₁ ∧ z ≠ c₂ ∧ z ≠ c₃) (hWc : Conn G W)
    (hWcl : ∀ a ∈ W, ∀ b ∈ S \ {x, y}, b ≠ c₁ → b ≠ c₂ → b ≠ c₃ → G.Adj a b → b ∈ W)
    (t₃ : ¬ Touch G W {c₃}) : K33 G S := by
  obtain ⟨w, hw⟩ := hWc.1
  have hw' := hW w hw
  have w₃ : c₃ ∉ W := fun h => (hW _ h).2.2.2 rfl
  have t₁ : Touch G W {c₁} := by
    obtain ⟨a, -, haW, b, hb, hbW, hab⟩ := (h2 c₂).cross W (a := w) (b := c₃) ⟨hw'.1, hw'.2.2.1⟩ hw
      ⟨h₃, h₂₃.symm⟩ w₃
    refine ⟨a, haW, b, ?_, hab⟩
    by_contra hbc
    exact hbW (hWcl a haW b hb.1 hbc hb.2 (fun h => t₃ ⟨a, haW, b, h, hab⟩) hab)
  have t₂ : Touch G W {c₂} := by
    obtain ⟨a, -, haW, b, hb, hbW, hab⟩ := (h2 c₁).cross W (a := w) (b := c₃) ⟨hw'.1, hw'.2.1⟩ hw
      ⟨h₃, h₁₃.symm⟩ w₃
    refine ⟨a, haW, b, ?_, hab⟩
    by_contra hbc
    exact hbW (hWcl a haW b hb.1 hb.2 hbc (fun h => t₃ ⟨a, haW, b, h, hab⟩) hab)
  have txy : Touch G W {x} ∨ Touch G W {y} := by
    obtain ⟨a, -, haW, b, hb, hbW, hab⟩ := (h3 c₁ c₂).cross W (a := w) (b := c₃)
      (mem_two.mpr ⟨hw'.1.1, hw'.2.1, hw'.2.2.1⟩) hw
      (mem_two.mpr ⟨h₃.1, h₁₃.symm, h₂₃.symm⟩) w₃
    have hb' := mem_two.mp hb
    by_cases hbx : b = x
    · exact .inl ⟨a, haW, b, hbx, hab⟩
    by_cases hby : b = y
    · exact .inr ⟨a, haW, b, hby, hab⟩
    exact absurd (hWcl a haW b (mem_two.mpr ⟨hb'.1, hbx, hby⟩) hb'.2.1 hb'.2.2
      (fun h => t₃ ⟨a, haW, b, h, hab⟩) hab) hbW
  rcases txy with tx | ty
  · exact common_aux hx hy hxy h2 h₁ h₂ h₃ h₁₂ h₁₃ h₂₃ hx₁ hx₂ hx₃ hy₁ hy₂ hW hWc hWcl t₁ t₂ t₃ tx
  · rw [Set.pair_comm x y] at h2 h₁ h₂ h₃ hW hWcl
    exact common_aux hy hx hxy.symm h2 h₁ h₂ h₃ h₁₂ h₁₃ h₂₃ hy₁ hy₂ hy₃ hx₁ hx₂ hW hWc hWcl t₁ t₂
      t₃ ty

-- In a 3-connected graph where deleting `x`, `y` and any third vertex leaves the graph connected,
-- an edge `xy` with three common neighbours lies in a model of `K₃,₃` given a sixth vertex.
private theorem common_three {x y c₁ c₂ c₃ w : V} (h3 : ∀ u v, Conn G (S \ {u, v})) (hx : x ∈ S)
    (hy : y ∈ S) (hxy : G.Adj x y) (h2 : ∀ u, Conn G ((S \ {x, y}) \ {u}))
    (h₁ : c₁ ∈ S \ {x, y}) (h₂ : c₂ ∈ S \ {x, y}) (h₃ : c₃ ∈ S \ {x, y}) (h₁₂ : c₁ ≠ c₂)
    (h₁₃ : c₁ ≠ c₃) (h₂₃ : c₂ ≠ c₃) (hx₁ : G.Adj x c₁) (hx₂ : G.Adj x c₂) (hx₃ : G.Adj x c₃)
    (hy₁ : G.Adj y c₁) (hy₂ : G.Adj y c₂) (hy₃ : G.Adj y c₃)
    (hw : w ∈ (S \ {x, y}) \ {c₁, c₂, c₃}) : K33 G S := by
  have hWs := comp_sub (G := G) (X := (S \ {x, y}) \ {c₁, c₂, c₃}) w
  have hWc := conn_comp (G := G) hw
  have hcl : ∀ a ∈ comp G ((S \ {x, y}) \ {c₁, c₂, c₃}) w, ∀ b ∈ S \ {x, y}, b ≠ c₁ → b ≠ c₂ →
      b ≠ c₃ → G.Adj a b → b ∈ comp G ((S \ {x, y}) \ {c₁, c₂, c₃}) w :=
    fun a ha b hb e₁ e₂ e₃ => comp_closed ha (mem_three.mpr ⟨hb, e₁, e₂, e₃⟩)
  generalize comp G ((S \ {x, y}) \ {c₁, c₂, c₃}) w = W at hWs hWc hcl
  have hW : ∀ z ∈ W, z ∈ S \ {x, y} ∧ z ≠ c₁ ∧ z ≠ c₂ ∧ z ≠ c₃ := fun z hz => mem_three.mp (hWs hz)
  by_cases t₁ : Touch G W {c₁}
  swap
  · exact common_aux₂ h3 hx hy hxy h2 h₂ h₃ h₁ h₂₃ h₁₂.symm h₁₃.symm hx₂ hx₃ hx₁ hy₂ hy₃ hy₁
      (fun z hz => ⟨(hW z hz).1, (hW z hz).2.2.1, (hW z hz).2.2.2, (hW z hz).2.1⟩) hWc
      (fun a ha b hb e₂ e₃ e₁ => hcl a ha b hb e₁ e₂ e₃) t₁
  by_cases t₂ : Touch G W {c₂}
  swap
  · exact common_aux₂ h3 hx hy hxy h2 h₁ h₃ h₂ h₁₃ h₁₂ h₂₃.symm hx₁ hx₃ hx₂ hy₁ hy₃ hy₂
      (fun z hz => ⟨(hW z hz).1, (hW z hz).2.1, (hW z hz).2.2.2, (hW z hz).2.2.1⟩) hWc
      (fun a ha b hb e₁ e₃ e₂ => hcl a ha b hb e₁ e₂ e₃) t₂
  by_cases t₃ : Touch G W {c₃}
  swap
  · exact common_aux₂ h3 hx hy hxy h2 h₁ h₂ h₃ h₁₂ h₁₃ h₂₃ hx₁ hx₂ hx₃ hy₁ hy₂ hy₃ hW hWc hcl t₃
  refine K33.mk6 (P₀ := {x}) (P₁ := {y}) (P₂ := W) (Q₀ := {c₁}) (Q₁ := {c₂}) (Q₂ := {c₃})
    ?_ ?_ ?_
  · simp [conn_singleton, hWs.trans (Set.sdiff_subset.trans Set.sdiff_subset), hWc, hx, hy, h₁.1,
      h₂.1, h₃.1]
  · have wx : x ∉ W := fun h => (hW _ h).1.2 (.inl rfl)
    have wy : y ∉ W := fun h => (hW _ h).1.2 (.inr rfl)
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
      List.pairwise_cons, List.Pairwise.nil, and_true, Set.mem_singleton_iff, wx, wy, hxy.ne,
      hx₁.ne, hx₂.ne, hx₃.ne, hy₁.ne, hy₂.ne, hy₃.ne, h₁₂, h₁₃, h₂₃, not_false_eq_true, true_and,
      false_imp_iff, implies_true]
    exact ⟨fun z hz => (hW z hz).2.1, fun z hz => (hW z hz).2.2.1, fun z hz => (hW z hz).2.2.2⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨⟨⟨x, rfl, c₁, rfl, hx₁⟩, ⟨x, rfl, c₂, rfl, hx₂⟩, x, rfl, c₃, rfl, hx₃⟩,
      ⟨⟨y, rfl, c₁, rfl, hy₁⟩, ⟨y, rfl, c₂, rfl, hy₂⟩, y, rfl, c₃, rfl, hy₃⟩, t₁, t₂, t₃⟩

end ThreeConnected

section Linkage

variable {V W : Type*} {G H : SimpleGraph V} {S T X Y Z K : Set V}

/-! ### Contraction and connectivity -/

private theorem contract_adj {x y a b : V} (h : (contract G x y).Adj a b) :
    G.Adj a b ∨ (a = x ∧ ∃ r ∈ ({y} : Set V), G.Adj r b) ∨
      (b = x ∧ ∃ r ∈ ({y} : Set V), G.Adj a r) := by
  rcases h.2.2.2 with h | ⟨h, h'⟩ | ⟨h, h'⟩
  exacts [.inl h, .inr (.inl ⟨h, y, rfl, h'⟩), .inr (.inr ⟨h, y, rfl, h'⟩)]

private theorem Conn.contracted {x y : V} (h : Conn G X) (hy : y ∉ X) : Conn (contract G x y) X :=
  h.mono fun _ ha _ hb hab =>
    ⟨hab.ne, fun e => hy (e ▸ ha), fun e => hy (e ▸ hb), .inl hab⟩

private theorem Conn.contract_diff {x y : V} (h : Conn G X) (hx : x ∈ X) (hxy : x ≠ y) :
    Conn (contract G x y) (X \ {y}) := by
  refine ⟨⟨x, hx, hxy⟩, fun U hU a ha haU => ?_⟩
  have := h.2 {v | (v ≠ y ∧ v ∈ U) ∨ (v = y ∧ x ∈ U)} (fun p hp hpU q hq hpq => ?_) a ha.1
    (.inl ⟨ha.2, haU⟩)
  · intro z hz
    rcases this hz.1 with h | h
    · exact h.2
    · exact absurd h.1 hz.2
  · have hxX : x ∈ X \ {y} := ⟨hx, hxy⟩
    rcases hpU with ⟨hpy, hpU⟩ | ⟨rfl, hxU⟩
    · by_cases hqy : q = y
      · subst hqy
        refine .inr ⟨rfl, ?_⟩
        by_cases hpx : p = x
        · exact hpx ▸ hpU
        · exact hU p ⟨hp, hpy⟩ hpU x hxX ⟨hpx, hpy, hxy, .inr (.inr ⟨rfl, hpq⟩)⟩
      · exact .inl ⟨hqy, hU p ⟨hp, hpy⟩ hpU q ⟨hq, hqy⟩ ⟨hpq.ne, hpy, hqy, .inl hpq⟩⟩
    · refine .inl ⟨hpq.ne', ?_⟩
      by_cases hqx : q = x
      · exact hqx ▸ hxU
      · exact hU x hxX hxU q ⟨hq, hpq.ne'⟩
          ⟨Ne.symm hqx, hxy, hpq.ne', .inr (.inl ⟨rfl, hpq⟩)⟩

-- A vertex `w` of a set that stays connected without any one vertex has a neighbour whose removal
-- together with `w` leaves the set connected.
private theorem exists_contractible (hK : K.Finite) (h2 : ∀ u, Conn G (K \ {u})) {w p q : V}
    (hw : w ∈ K) (hp : p ∈ K) (hq : q ∈ K) (hwp : w ≠ p) (hwq : w ≠ q) (hpq : p ≠ q) :
    ∃ w' ∈ K, G.Adj w w' ∧ Conn G (K \ {w, w'}) := by
  by_contra! hc
  have key : ∀ n : ℕ, ∃ w' ∈ K, G.Adj w w' ∧ ∃ R ⊆ K \ {w, w'}, Conn G R ∧ n ≤ R.ncard := by
    intro n
    induction n with
    | zero =>
      obtain ⟨a, ha, haw, b, hb, hbw, hab⟩ := (h2 p).cross {w} (a := w) (b := q)
        ⟨hw, hwp⟩ rfl ⟨hq, hpq.symm⟩ hwq.symm
      rw [Set.mem_singleton_iff.mp haw] at hab
      refine ⟨b, hb.1, hab, {p}, ?_, conn_singleton p, Nat.zero_le _⟩
      rintro z rfl
      exact ⟨hp, by rintro (rfl | rfl); exacts [hwp rfl, hb.2 rfl]⟩
    | succ n ih =>
      obtain ⟨w', hw', hww, R, hR, hRc, hn⟩ := ih
      have hRf : R.Finite := hK.subset (hR.trans Set.sdiff_subset)
      obtain ⟨r, hr⟩ := hRc.1
      by_cases ht : ∃ a ∈ R, ∃ z ∈ K \ {w, w'}, z ∉ R ∧ G.Adj a z
      · obtain ⟨a, ha, z, hz, hzR, haz⟩ := ht
        refine ⟨w', hw', hww, insert z R, Set.insert_subset hz hR, ?_, ?_⟩
        · rw [Set.insert_eq]
          exact (conn_singleton z).union hRc (.inr ⟨z, rfl, a, ha, haz.symm⟩)
        · rw [Set.ncard_insert_of_notMem hzR hRf]
          omega
      push Not at ht
      -- The rest of the set has a neighbour `z` of `w`.
      obtain ⟨z, hz, hzR⟩ : ∃ z ∈ K \ {w, w'}, z ∉ R := by
        by_contra! hall
        exact hc w' hw' hww (Set.Subset.antisymm hall hR ▸ hRc)
      obtain ⟨a, ha, ⟨haK, haR⟩, b, hb, hbJ, hab⟩ := (h2 w').cross {v | v ∈ K \ {w, w'} ∧ v ∉ R}
        (a := z) (b := r) ⟨hz.1, fun e => hz.2 (.inr e)⟩ ⟨hz, hzR⟩
        ⟨(hR hr).1, fun e => (hR hr).2 (.inr e)⟩ fun h => h.2 hr
      have hbw : b = w := by
        by_contra hbw
        have hbK : b ∈ K \ {w, w'} := ⟨hb.1, by rintro (h | h); exacts [hbw h, hb.2 h]⟩
        have hbR : b ∈ R := by_contra fun h => hbJ ⟨hbK, h⟩
        exact ht b hbR a haK haR hab.symm
      subst hbw
      have hw'R : w' ∉ R := fun h => (hR h).2 (.inr rfl)
      refine ⟨a, haK.1, hab.symm, insert w' R, ?_, ?_, ?_⟩
      · rintro v (rfl | hv)
        · exact ⟨hw', by rintro (h | h); exacts [hww.ne' h, haK.2 (.inr h.symm)]⟩
        · exact ⟨(hR hv).1, by rintro (h | h); exacts [(hR hv).2 (.inl h), haR (h ▸ hv)]⟩
      · obtain ⟨c, -, hcR, d, hd, hdR, hcd⟩ := (h2 b).cross R (a := r) (b := w')
          ⟨(hR hr).1, fun e => (hR hr).2 (.inl e)⟩ hr ⟨hw', hww.ne'⟩ hw'R
        have hdw : d = w' := by
          by_contra hdw
          exact ht c hcR d ⟨hd.1, by rintro (h | h); exacts [hd.2 h, hdw h]⟩ hdR hcd
        subst hdw
        rw [Set.insert_eq]
        exact (conn_singleton d).union hRc (.inr ⟨d, rfl, c, hcR, hcd.symm⟩)
      · rw [Set.ncard_insert_of_notMem hw'R hRf]
        omega
  obtain ⟨w', -, -, R, hR, -, hn⟩ := key (K.ncard + 1)
  have := Set.ncard_le_ncard (hR.trans Set.sdiff_subset) hK
  omega

/-! ### Two disjoint paths or a crossing -/

-- Disjoint connected sets join `a` to `a'` and `b` to `b'`.
private def Linked (G : SimpleGraph V) (K : Set V) (a a' b b' : V) : Prop :=
  ∃ R Q : Set V, R ⊆ K ∧ Q ⊆ K ∧ Conn G R ∧ Conn G Q ∧ (∀ z ∈ R, z ∉ Q) ∧
    a ∈ R ∧ a' ∈ R ∧ b ∈ Q ∧ b' ∈ Q

-- Four disjoint connected sets around a cycle contain `a, b, a', b'` in this cyclic order.
private def Crossed (G : SimpleGraph V) (K : Set V) (a a' b b' : V) : Prop :=
  ∃ A A' B B' : Set V, (∀ X ∈ [A, A', B, B'], X ⊆ K ∧ Conn G X) ∧
    ([A, A', B, B'].Pairwise fun X Y => ∀ z ∈ X, z ∉ Y) ∧ (a ∈ A ∧ a' ∈ A' ∧ b ∈ B ∧ b' ∈ B') ∧
    ∀ X ∈ [A, A'], ∀ Y ∈ [B, B'], Touch G X Y

private theorem crossed_of_adj {a a' b b' : V} (ha : a ∈ K) (ha' : a' ∈ K) (hb : b ∈ K)
    (hb' : b' ∈ K) (h₁ : a ≠ a') (h₂ : b ≠ b') (hab : G.Adj a b) (hab' : G.Adj a b')
    (ha'b : G.Adj a' b)
    (ha'b' : G.Adj a' b') : Crossed G K a a' b b' := by
  refine ⟨{a}, {a'}, {b}, {b'}, ?_, ?_, ⟨rfl, rfl, rfl, rfl⟩, ?_⟩
  · simp [conn_singleton, ha, ha', hb, hb']
  · simp [h₁, h₂, hab.ne, hab'.ne, ha'b.ne, ha'b'.ne]
  · simp [Touch, hab, hab', ha'b, ha'b']

-- In a set that stays connected without any one vertex, one of the two alternatives holds: contract
-- edges at the other vertices until only the four given ones are left.
private theorem linked_or_crossed : ∀ (n : ℕ) (G : SimpleGraph V) (K : Set V), K.Finite →
    K.ncard = n → (∀ u, Conn G (K \ {u})) → ∀ a ∈ K, ∀ a' ∈ K, ∀ b ∈ K, ∀ b' ∈ K, a ≠ a' →
      a ≠ b → a ≠ b' → a' ≠ b → a' ≠ b' → b ≠ b' →
      Linked G K a a' b b' ∨ Crossed G K a a' b b' := by
  intro n
  induction n with
  | zero =>
    intro G K hK hn _ a ha
    rw [(Set.ncard_eq_zero hK).mp hn] at ha
    exact absurd ha (Set.notMem_empty a)
  | succ n ih =>
    intro G K hK hn h2 a ha a' ha' b hb b' hb' h₁ h₂ h₃ h₄ h₅ h₆
    by_cases hw : ∃ w ∈ K, w ≠ a ∧ w ≠ a' ∧ w ≠ b ∧ w ≠ b'
    · obtain ⟨w, hw, wa, wa', wb, wb'⟩ := hw
      obtain ⟨x, hx, hwx, hc⟩ := exists_contractible hK h2 hw ha ha' wa wa' h₁
      have hxw : x ≠ w := hwx.ne'
      have hc2 : ∀ u, Conn (contract G x w) ((K \ {w}) \ {u}) := fun u => by
        by_cases hu : u = x
        · rw [hu, Set.sdiff_sdiff, Set.singleton_union]
          exact hc.contracted fun h => h.2 (.inl rfl)
        · rw [Set.sdiff_sdiff_comm]
          exact (h2 u).contract_diff ⟨hx, fun h => hu h.symm⟩ hxw
      have hsub : K \ {w} ⊆ K := Set.sdiff_subset
      have hd : ∀ z ∈ K \ {w}, z ∉ ({w} : Set V) := fun z hz => hz.2
      have hins : Conn G (insert x {w}) := by
        rw [Set.insert_eq]
        exact (conn_singleton x).union (conn_singleton w) (.inr ⟨x, rfl, w, rfl, hwx.symm⟩)
      let F : Set V → Set V := fun R => ⋃ z ∈ R, absorb x {w} z
      have hFm : ∀ {R : Set V} {z : V}, z ∈ R → z ∈ F R := fun {R z} hz =>
        Set.mem_biUnion hz (mem_absorb.mpr (.inl rfl))
      have hFs : ∀ {R : Set V}, R ⊆ K \ {w} → F R ⊆ K := fun {R} hR => by
        refine Set.iUnion₂_subset fun z hz v hv => ?_
        rcases mem_absorb.mp hv with rfl | ⟨-, rfl⟩
        exacts [hsub (hR hz), hw]
      have hFc : ∀ {R : Set V}, Conn (contract G x w) R → Conn G (F R) := fun {R} hR =>
        hR.biUnion (fun z _ => conn_absorb hins z) fun z _ v _ h => touch_absorb h contract_adj
      have hFd : ∀ {R Q : Set V}, R ⊆ K \ {w} → Q ⊆ K \ {w} → (∀ z ∈ R, z ∉ Q) →
          ∀ z ∈ F R, z ∉ F Q := fun {R Q} hR hQ h z hz hz' => by
        obtain ⟨p, hp, hzp⟩ := Set.mem_iUnion₂.mp hz
        obtain ⟨q, hq, hzq⟩ := Set.mem_iUnion₂.mp hz'
        exact h p hp (absorb_inj hd (hR hp) (hQ hq) hzp hzq ▸ hq)
      have hFt : ∀ {R Q : Set V}, Touch (contract G x w) R Q → Touch G (F R) (F Q) := by
        rintro R Q ⟨p, hp, q, hq, hpq⟩
        obtain ⟨c, hc, d, hd, hcd⟩ := touch_absorb (R := {w}) hpq contract_adj
        exact ⟨c, Set.mem_biUnion hp hc, d, Set.mem_biUnion hq hd, hcd⟩
      have hcard : (K \ {w}).ncard = n := by
        rw [Set.ncard_sdiff_singleton_of_mem hw, hn, Nat.add_sub_cancel]
      rcases ih (contract G x w) (K \ {w}) hK.sdiff hcard hc2 a ⟨ha, wa.symm⟩ a' ⟨ha', wa'.symm⟩
        b ⟨hb, wb.symm⟩ b' ⟨hb', wb'.symm⟩ h₁ h₂ h₃ h₄ h₅ h₆ with
        ⟨R, Q, hR, hQ, cR, cQ, hRQ, m₁, m₂, m₃, m₄⟩ | ⟨A, A', B, B', hs, hp, ⟨m₁, m₂, m₃, m₄⟩, ht⟩
      · exact .inl ⟨F R, F Q, hFs hR, hFs hQ, hFc cR, hFc cQ, hFd hR hQ hRQ, hFm m₁, hFm m₂,
          hFm m₃, hFm m₄⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
          List.pairwise_cons, List.Pairwise.nil, and_true] at hs hp ht
        obtain ⟨s₁, s₂, s₃, s₄⟩ := hs
        refine .inr ⟨F A, F A', F B, F B', ?_, ?_, ⟨hFm m₁, hFm m₂, hFm m₃, hFm m₄⟩, ?_⟩
        · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
          exact ⟨⟨hFs s₁.1, hFc s₁.2⟩, ⟨hFs s₂.1, hFc s₂.2⟩, ⟨hFs s₃.1, hFc s₃.2⟩,
            hFs s₄.1, hFc s₄.2⟩
        · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
            List.pairwise_cons, List.Pairwise.nil, and_true]
          exact ⟨⟨hFd s₁.1 s₂.1 hp.1.1, hFd s₁.1 s₃.1 hp.1.2.1, hFd s₁.1 s₄.1 hp.1.2.2⟩,
            ⟨hFd s₂.1 s₃.1 hp.2.1.1, hFd s₂.1 s₄.1 hp.2.1.2⟩, hFd s₃.1 s₄.1 hp.2.2.1,
            fun _ h => h.elim⟩
        · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
          exact ⟨⟨hFt ht.1.1, hFt ht.1.2⟩, hFt ht.2.1, hFt ht.2.2⟩
    · push Not at hw
      -- Every vertex has a neighbour outside any given vertex.
      have hnb : ∀ u ∈ K, ∀ v ∈ K, ∀ r, u ≠ v → u ≠ r → v ≠ r → ∃ q ∈ K, q ≠ r ∧ G.Adj u q := by
        intro u hu v hv r huv hur hvr
        obtain ⟨p, hp, hpu, q, hq, hqu, hpq⟩ := (h2 r).cross {u} (a := u) (b := v) ⟨hu, hur⟩ rfl
          ⟨hv, hvr⟩ huv.symm
        rw [Set.mem_singleton_iff.mp hpu] at hpq
        exact ⟨q, hq.1, hq.2, hpq⟩
      have hside : ∀ u ∈ K, ∀ v ∈ K, ∀ p ∈ K, ∀ q ∈ K, u ≠ v → u ≠ p → u ≠ q → v ≠ p → v ≠ q →
          p ≠ q → (∀ w ∈ K, w = u ∨ w = v ∨ w = p ∨ w = q) → ¬ G.Adj u v → G.Adj u p := by
        intro u hu v hv p hp q hq e₁ e₂ e₃ e₄ e₅ e₆ hall huv
        obtain ⟨r, hr, hrq, hur⟩ := hnb u hu p hp q e₂ e₃ e₆
        rcases hall r hr with rfl | rfl | rfl | rfl
        exacts [absurd hur G.irrefl, absurd hur huv, hur, absurd rfl hrq]
      have hall : ∀ w ∈ K, w = a ∨ w = a' ∨ w = b ∨ w = b' := fun w hwK => by
        by_contra! h
        exact h.2.2.2 (hw w hwK h.1 h.2.1 h.2.2.1)
      by_cases haa : G.Adj a a'
      · by_cases hbb : G.Adj b b'
        · refine .inl ⟨{a} ∪ {a'}, {b} ∪ {b'}, ?_, ?_, (conn_singleton a).union (conn_singleton a')
            (.inr ⟨a, rfl, a', rfl, haa⟩), (conn_singleton b).union (conn_singleton b')
            (.inr ⟨b, rfl, b', rfl, hbb⟩), ?_, .inl rfl, .inr rfl, .inl rfl, .inr rfl⟩
          · rintro z (rfl | rfl) <;> assumption
          · rintro z (rfl | rfl) <;> assumption
          · rintro z (rfl | rfl) (h | h)
            exacts [h₂ h, h₃ h, h₄ h, h₅ h]
        · have p₁ := hside b hb b' hb' a ha a' ha' h₆ h₂.symm h₄.symm h₃.symm h₅.symm h₁
            (by grind) hbb
          have p₂ := hside b hb b' hb' a' ha' a ha h₆ h₄.symm h₂.symm h₅.symm h₃.symm h₁.symm
            (by grind) hbb
          have p₃ := hside b' hb' b hb a ha a' ha' h₆.symm h₃.symm h₅.symm h₂.symm h₄.symm h₁
            (by grind) fun h => hbb h.symm
          have p₄ := hside b' hb' b hb a' ha' a ha h₆.symm h₅.symm h₃.symm h₄.symm h₂.symm h₁.symm
            (by grind) fun h => hbb h.symm
          exact .inr (crossed_of_adj ha ha' hb hb' h₁ h₆ p₁.symm p₃.symm p₂.symm p₄.symm)
      · have p₁ := hside a ha a' ha' b hb b' hb' h₁ h₂ h₃ h₄ h₅ h₆ (by grind) haa
        have p₂ := hside a ha a' ha' b' hb' b hb h₁ h₃ h₂ h₅ h₄ h₆.symm (by grind) haa
        have p₃ := hside a' ha' a ha b hb b' hb' h₁.symm h₄ h₅ h₂ h₃ h₆ (by grind)
          fun h => haa h.symm
        have p₄ := hside a' ha' a ha b' hb' b hb h₁.symm h₅ h₄ h₃ h₂ h₆.symm (by grind)
          fun h => haa h.symm
        exact .inr (crossed_of_adj ha ha' hb hb' h₁ h₆ p₁ p₂ p₃ p₄)

-- A crossing between neighbours of the two ends of an edge gives a model of `K₃,₃`.
private theorem Crossed.K33 {x y a a' b b' : V} (h : Crossed G (S \ {x, y}) a a' b b') (hx : x ∈ S)
    (hy : y ∈ S) (hxy : G.Adj x y) (ha : G.Adj x a) (ha' : G.Adj x a') (hb : G.Adj y b)
    (hb' : G.Adj y b') : K33 G S := by
  obtain ⟨A, A', B, B', hs, hp, ⟨m₁, m₂, m₃, m₄⟩, ht⟩ := h
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
    List.pairwise_cons, List.Pairwise.nil, and_true] at hs hp ht
  obtain ⟨s₁, s₂, s₃, s₄⟩ := hs
  have hxn : ∀ {Z : Set V}, Z ⊆ S \ {x, y} → x ∉ Z := fun hZ h => (hZ h).2 (.inl rfl)
  have hyn : ∀ {Z : Set V}, Z ⊆ S \ {x, y} → y ∉ Z := fun hZ h => (hZ h).2 (.inr rfl)
  have hS : ∀ {Z : Set V}, Z ⊆ S \ {x, y} → Z ⊆ S := fun hZ => hZ.trans Set.sdiff_subset
  refine K33.mk6 (P₀ := {x}) (P₁ := B) (P₂ := B') (Q₀ := {y}) (Q₁ := A) (Q₂ := A') ?_ ?_ ?_
  · simp [conn_singleton, hx, hy, hS s₁.1, hS s₂.1, hS s₃.1, hS s₄.1, s₁.2, s₂.2, s₃.2, s₄.2]
  · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
      List.pairwise_cons, List.Pairwise.nil, and_true, Set.mem_singleton_iff, not_false_eq_true,
      hxn s₁.1, hxn s₂.1, hxn s₃.1, hxn s₄.1, hyn s₁.1, hyn s₂.1, hxy.ne, true_and, false_imp_iff,
      implies_true]
    refine ⟨⟨hp.2.2.1, ?_, fun z h h' => hp.1.2.1 z h' h, fun z h h' => hp.2.1.1 z h' h⟩,
      ⟨?_, fun z h h' => hp.1.2.2 z h' h, fun z h h' => hp.2.1.2 z h' h⟩, hp.1.1⟩
    · rintro z hz rfl
      exact hyn s₃.1 hz
    · rintro z hz rfl
      exact hyn s₄.1 hz
  · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨⟨⟨x, rfl, y, rfl, hxy⟩, ⟨x, rfl, a, m₁, ha⟩, ⟨x, rfl, a', m₂, ha'⟩⟩,
      ⟨⟨b, m₃, y, rfl, hb.symm⟩, ht.1.1.symm, ht.2.1.symm⟩,
      ⟨b', m₄, y, rfl, hb'.symm⟩, ht.1.2.symm, ht.2.2.symm⟩

end Linkage

section Core

variable {V W : Type*} {G H : SimpleGraph V} {S T X Y Z K : Set V}

/-! ### Parity certificates of 3-connected graphs -/

variable {ℓ : V → V → ZMod 2} {ρ : V → V → V → ZMod 2}

-- Four vertices around a contracted edge, joined in pairs by disjoint connected sets, satisfy the
-- rectangle relation.
private theorem rect {x y a a' b b' : V} (h : IsSol (contract G x y) (S \ {y}) ℓ ρ) (hxy : x ≠ y)
    (hx : x ∈ S) (hl : Linked G (S \ {x, y}) a a' b b') (ha : G.Adj x a) (ha' : G.Adj x a')
    (hb : G.Adj y b) (hb' : G.Adj y b') :
    (ρ x a b + ρ x b a + (ℓ b x + ℓ x a + ℓ b a)) +
      (ρ x a b' + ρ x b' a + (ℓ b' x + ℓ x a + ℓ b' a)) +
      ((ρ x a' b + ρ x b a' + (ℓ b x + ℓ x a' + ℓ b a')) +
        (ρ x a' b' + ρ x b' a' + (ℓ b' x + ℓ x a' + ℓ b' a'))) = 0 := by
  obtain ⟨R, Q, hR, hQ, cR, cQ, hRQ, m₁, m₂, m₃, m₄⟩ := hl
  have hyR : y ∉ R := fun h => (hR h).2 (.inr rfl)
  have hyQ : y ∉ Q := fun h => (hQ h).2 (.inr rfl)
  obtain ⟨p, hp⟩ := (cR.contracted (x := x) hyR).exists_walk m₁ m₂
  obtain ⟨q, hq⟩ := (cQ.contracted (x := x) hyQ).exists_walk m₃ m₄
  have eR : ∀ v ∈ R, v ∈ S \ {y} ∧ v ≠ x := fun v hv =>
    ⟨⟨(hR hv).1, fun h => (hR hv).2 (.inr h)⟩, fun h => (hR hv).2 (.inl h)⟩
  have eQ : ∀ v ∈ Q, v ∈ S \ {y} ∧ v ≠ x := fun v hv =>
    ⟨⟨(hQ hv).1, fun h => (hQ hv).2 (.inr h)⟩, fun h => (hQ hv).2 (.inl h)⟩
  have hxS : x ∈ S \ {y} := ⟨hx, hxy⟩
  have ea : ∀ a ∈ R, G.Adj x a → (contract G x y).Adj x a := fun a ha h =>
    ⟨h.ne, hxy, (eR a ha).1.2, .inl h⟩
  have eb : ∀ b ∈ Q, G.Adj y b → (contract G x y).Adj x b := fun b hb h =>
    ⟨(eQ b hb).2.symm, hxy, (eQ b hb).1.2, .inr (.inl ⟨rfl, h⟩)⟩
  have hqa : ∀ a ∈ R, ∀ v ∈ q.support, v ∈ S \ {y} ∧ v ≠ x ∧ v ≠ a := fun a ha v hv =>
    ⟨(eQ v (hq v hv)).1, (eQ v (hq v hv)).2, fun e => hRQ a ha (e ▸ hq v hv)⟩
  have hpb : ∀ b ∈ Q, ∀ v ∈ p.support, v ∈ S \ {y} ∧ v ≠ x ∧ v ≠ b := fun b hb v hv =>
    ⟨(eR v (hp v hv)).1, (eR v (hp v hv)).2, fun e => hRQ v (hp v hv) (e ▸ hb)⟩
  have hne : ∀ a ∈ R, ∀ b ∈ Q, a ≠ b := fun a ha b hb e => hRQ a ha (e ▸ hb)
  linear_combination (norm := (ring_nf; reduce_mod_char))
    h.walk_edge hxS (eR a m₁).1 (ea a m₁ ha) q (hqa a m₁) +
    h.walk_edge hxS (eR a' m₂).1 (ea a' m₂ ha') q (hqa a' m₂) +
    h.walk_edge hxS (eQ b m₃).1 (eb b m₃ hb) p (hpb b m₃) +
    h.walk_edge hxS (eQ b' m₄).1 (eb b' m₄ hb') p (hpb b' m₄) +
    h.walk_walk q (fun v hv => (eQ v (hq v hv)).1) p
      (fun v hv => ⟨(eR v (hp v hv)).1, fun h => hRQ v (hp v hv) (hq v h)⟩) +
    h.anti a b (hne a m₁ b m₃) + h.anti a b' (hne a m₁ b' m₄) + h.anti a' b (hne a' m₂ b m₃) +
    h.anti a' b' (hne a' m₂ b' m₄)

private theorem exists_tournament (V : Type*) :
    ∃ ℓ : V → V → ZMod 2, ∀ u v, u ≠ v → ℓ u v + ℓ v u = 1 := by
  classical
  refine ⟨fun u v => if WellOrderingRel u v then 1 else 0, fun u v huv => ?_⟩
  rcases trichotomous_of WellOrderingRel u v with h | h | h
  · have := asymm_of WellOrderingRel h
    simp [h, this]
  · exact absurd h huv
  · have := asymm_of WellOrderingRel h
    simp [h, this]

-- In a 3-connected graph every vertex has a neighbour outside any two given vertices.
private theorem exists_nbr (h3 : ∀ u v, Conn G (S \ {u, v})) (hcard : 4 ≤ S.ncard)
    {x y p : V} (hx : x ∈ S) (hxy : x ≠ y) (hxp : x ≠ p) :
    ∃ a ∈ S, a ≠ x ∧ a ≠ y ∧ a ≠ p ∧ G.Adj x a := by
  obtain ⟨z, hz, h₁, h₂, h₃⟩ := exists_fourth hcard x y p
  obtain ⟨u, -, hu, a, ha, hax, h⟩ := (h3 y p).cross {x} (a := x) (b := z)
    (mem_two.mpr ⟨hx, hxy, hxp⟩) rfl (mem_two.mpr ⟨hz, h₂, h₃⟩) h₁
  rw [Set.mem_singleton_iff.mp hu] at h
  have := mem_two.mp ha
  exact ⟨a, this.1, hax, this.2.1, this.2.2, h⟩

-- Splitting a vertex of `K₅` into two adjacent vertices with at least two other neighbours each
-- creates a model of `K₃,₃`.
private theorem split_K5 {x y : V} (h3 : ∀ u v, Conn G (S \ {u, v})) (hS : S.Finite)
    (hcard : S.ncard = 6) (hx : x ∈ S) (hy : y ∈ S) (hxy : G.Adj x y)
    (hc : ∀ a ∈ S \ {y}, ∀ b ∈ S \ {y}, a ≠ b → (contract G x y).Adj a b) : K33 G S := by
  classical
  have hK : (S \ {x, y}).ncard = 4 := by
    have := Set.ncard_sdiff (s := {x, y}) (t := S) (by rintro z (rfl | rfl) <;> assumption)
      (by simp)
    rw [Set.ncard_pair hxy.ne] at this
    omega
  have hKf : (S \ {x, y}).Finite := hS.sdiff
  obtain ⟨k₁, k₂, k₃, k₄, e₁₂, e₁₃, e₁₄, e₂₃, e₂₄, e₃₄, hKe⟩ :
      ∃ a b c d, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧ S \ {x, y} = {a, b, c, d} := by
    rw [Set.ncard_eq_toFinset_card _ hKf] at hK
    obtain ⟨a, b, c, d, h₁, h₂, h₃, h₄, h₅, h₆, h⟩ := Finset.card_eq_four.mp hK
    refine ⟨a, b, c, d, h₁, h₂, h₃, h₄, h₅, h₆, ?_⟩
    have := congrArg (fun s : Finset V => (s : Set V)) h
    simpa using this
  have hmem : ∀ k, (k = k₁ ∨ k = k₂ ∨ k = k₃ ∨ k = k₄) → k ∈ S \ {x, y} := fun k hk => by
    rw [hKe]
    simpa using hk
  have hor : ∀ k, (k = k₁ ∨ k = k₂ ∨ k = k₃ ∨ k = k₄) → G.Adj x k ∨ G.Adj y k := fun k hk => by
    have hk := mem_two.mp (hmem k hk)
    rcases (hc x ⟨hx, hxy.ne⟩ k ⟨hk.1, hk.2.2⟩ hk.2.1.symm).2.2.2 with h | ⟨-, h⟩ | ⟨h, -⟩
    exacts [.inl h, .inr h, absurd h hk.2.1]
  have hadj : ∀ k l, (k = k₁ ∨ k = k₂ ∨ k = k₃ ∨ k = k₄) → (l = k₁ ∨ l = k₂ ∨ l = k₃ ∨ l = k₄) →
      k ≠ l → G.Adj k l := fun k l hk hl hkl => by
    have hk := mem_two.mp (hmem k hk)
    have hl := mem_two.mp (hmem l hl)
    rcases (hc k ⟨hk.1, hk.2.2⟩ l ⟨hl.1, hl.2.2⟩ hkl).2.2.2 with h | ⟨h, -⟩ | ⟨h, -⟩
    exacts [h, absurd h hk.2.1, absurd h hl.2.1]
  have fin : ∀ a a' b b', (a = k₁ ∨ a = k₂ ∨ a = k₃ ∨ a = k₄) →
      (a' = k₁ ∨ a' = k₂ ∨ a' = k₃ ∨ a' = k₄) → (b = k₁ ∨ b = k₂ ∨ b = k₃ ∨ b = k₄) →
      (b' = k₁ ∨ b' = k₂ ∨ b' = k₃ ∨ b' = k₄) → a ≠ a' → b ≠ b' → a ≠ b → a ≠ b' → a' ≠ b →
      a' ≠ b' → G.Adj x a → G.Adj x a' → G.Adj y b → G.Adj y b' → K33 G S :=
    fun a a' b b' ha ha' hb hb' h₁ h₂ h₃ h₄ h₅ h₆ p₁ p₂ p₃ p₄ =>
      (crossed_of_adj (hmem a ha) (hmem a' ha') (hmem b hb) (hmem b' hb') h₁ h₂
        (hadj a b ha hb h₃) (hadj a b' ha hb' h₄) (hadj a' b ha' hb h₅)
        (hadj a' b' ha' hb' h₆)).K33 hx hy hxy p₁ p₂ p₃ p₄
  have two : ∀ {u v : V}, u ∈ S → u ≠ v → S \ {x, y} = S \ {u, v} →
      ∃ a a', a ≠ a' ∧ (a = k₁ ∨ a = k₂ ∨ a = k₃ ∨ a = k₄) ∧
        (a' = k₁ ∨ a' = k₂ ∨ a' = k₃ ∨ a' = k₄) ∧ G.Adj u a ∧ G.Adj u a' := by
    intro u v hu huv he
    obtain ⟨a, ha, h₁, h₂, -, h₃⟩ := exists_nbr h3 (by omega) hu huv huv
    obtain ⟨a', ha', h₁', h₂', h₄, h₃'⟩ := exists_nbr h3 (by omega) hu huv h₁.symm
    have m : ∀ a ∈ S \ {u, v}, a = k₁ ∨ a = k₂ ∨ a = k₃ ∨ a = k₄ := fun a ha => by
      rw [← he, hKe] at ha
      simpa using ha
    exact ⟨a, a', h₄.symm, m a (mem_two.mpr ⟨ha, h₁, h₂⟩), m a' (mem_two.mpr ⟨ha', h₁', h₂'⟩), h₃,
      h₃'⟩
  obtain ⟨a, a', haa, ha, ha', pa, pa'⟩ := two hx hxy.ne rfl
  obtain ⟨b, b', hbb, hb, hb', pb, pb'⟩ := two hy hxy.ne' (by rw [Set.pair_comm])
  have o₁ := hor k₁ (by simp)
  have o₂ := hor k₂ (by simp)
  have o₃ := hor k₃ (by simp)
  have o₄ := hor k₄ (by simp)
  have f₁ := fin k₁ k₂ k₃ k₄ (by simp) (by simp) (by simp) (by simp) e₁₂ e₃₄ e₁₃ e₁₄ e₂₃ e₂₄
  have f₂ := fin k₁ k₃ k₂ k₄ (by simp) (by simp) (by simp) (by simp) e₁₃ e₂₄ e₁₂ e₁₄ e₂₃.symm e₃₄
  have f₃ := fin k₁ k₄ k₂ k₃ (by simp) (by simp) (by simp) (by simp) e₁₄ e₂₃ e₁₂ e₁₃ e₂₄.symm
    e₃₄.symm
  have f₄ := fin k₂ k₃ k₁ k₄ (by simp) (by simp) (by simp) (by simp) e₂₃ e₁₄ e₁₂.symm e₂₄ e₁₃.symm
    e₃₄
  have f₅ := fin k₂ k₄ k₁ k₃ (by simp) (by simp) (by simp) (by simp) e₂₄ e₁₃ e₁₂.symm e₂₃ e₁₄.symm
    e₃₄.symm
  have f₆ := fin k₃ k₄ k₁ k₂ (by simp) (by simp) (by simp) (by simp) e₃₄ e₁₂ e₁₃.symm e₂₃.symm
    e₁₄.symm e₂₄.symm
  clear fin two hadj hor hmem
  grind

-- A 3-connected graph without a model of `K₃,₃` has a parity certificate or is `K₅`.
private theorem core : ∀ (n : ℕ) (G : SimpleGraph V) (S : Set V), S.Finite → S.ncard = n → 4 ≤ n →
    (∀ u v, Conn G (S \ {u, v})) → ¬ K33 G S →
      HTs G S ∨ (n = 5 ∧ ∀ a ∈ S, ∀ b ∈ S, a ≠ b → G.Adj a b) := by
  intro n
  induction n with
  | zero => intro G S _ _ h; omega
  | succ n ih =>
  intro G S hS hn h4 h3 hK
  by_cases hn4 : n = 3
  · -- Four vertices: only two pairs of a vertex near `x` and a vertex near `y`.
    subst hn4
    obtain ⟨x, hx, y, hy, hxy⟩ := exists_edge h3 (by omega)
    have hc : (S \ {x, y}).ncard = 2 := by
      have := Set.ncard_sdiff (s := {x, y}) (t := S) (by rintro z (rfl | rfl) <;> assumption)
        (by simp)
      rw [Set.ncard_pair hxy.ne] at this
      omega
    obtain ⟨c, d, hcd, he⟩ := Set.ncard_eq_two.mp hc
    have hm : ∀ a ∈ S, a ≠ x → a ≠ y → a = c ∨ a = d := fun a ha h₁ h₂ => by
      have : a ∈ S \ {x, y} := mem_two.mpr ⟨ha, h₁, h₂⟩
      rw [he] at this
      simpa using this
    obtain ⟨ℓ, hℓ⟩ := exists_tournament V
    classical
    refine .inl (HTs.extend (ℓ := ℓ) (ρ := fun _ _ _ => 0) hxy.ne (α := fun a => if a = c then
      ℓ d x + ℓ x c + ℓ d c else ℓ c x + ℓ x d + ℓ c d) (β := fun _ => 0) ⟨hℓ, ?_⟩
      (fun _ _ _ => rfl) hx ?_)
    · intro p hp q hq r hr s hs h₁ h₂ h₃ h₄ hpq hrs
      exfalso
      have m := fun a (ha : a ∈ S \ {y}) => (em (a = x)).imp_right fun h => hm a ha.1 h ha.2
      have := hpq.ne
      have := hrs.ne
      have := m p hp
      have := m q hq
      have := m r hr
      have := m s hs
      grind
    · intro a ha b hb hab hax hay hbx hby _ _
      rcases hm a ha hax hay with rfl | rfl <;> rcases hm b hb hbx hby with rfl | rfl
      · exact absurd rfl hab
      · simp
      · simp [hab]
      · exact absurd rfl hab
  -- At least five vertices: contract an edge.
  obtain ⟨x, hx, y, hy, hxy, h2⟩ := exists_contractible_edge h3 hS (by omega)
  have h2' : ∀ u, Conn G ((S \ {x, y}) \ {u}) := fun u => by
    have : (S \ {x, y}) \ {u} = S \ {x, y, u} := by
      ext z
      simp [and_assoc]
    exact this ▸ h2 u
  have hC3 : ∀ u v, Conn (contract G x y) ((S \ {y}) \ {u, v}) := fun u v => by
    by_cases hxuv : x = u ∨ x = v
    · obtain ⟨w, hw⟩ : ∃ w, (S \ {y}) \ {u, v} = S \ {x, y, w} := by
        rcases hxuv with rfl | rfl
        · exact ⟨v, by ext z; simp; tauto⟩
        · exact ⟨u, by ext z; simp; tauto⟩
      rw [hw]
      exact (h2 w).contracted fun h => h.2 (.inr (.inl rfl))
    · rw [Set.sdiff_sdiff_comm]
      push Not at hxuv
      by_cases hyuv : y ∈ S \ {u, v}
      · exact (h3 u v).contract_diff (mem_two.mpr ⟨hx, hxuv⟩) hxy.ne
      · rw [Set.sdiff_singleton_eq_self hyuv]
        exact (h3 u v).contracted hyuv
  have hins : Conn G (insert x {y}) := by
    rw [Set.insert_eq]
    exact (conn_singleton x).union (conn_singleton y) (.inr ⟨x, rfl, y, rfl, hxy⟩)
  have hK' : ¬ K33 (contract G x y) (S \ {y}) := fun h => hK (h.of_absorb (S := S) (x := x)
    (R := {y}) (by simpa using hy) Set.sdiff_subset (fun z hz => hz.2) hins
    fun z _ w _ h => contract_adj h)
  have hcard : (S \ {y}).ncard = n := by
    rw [Set.ncard_sdiff_singleton_of_mem hy, hn, Nat.add_sub_cancel]
  rcases ih _ _ hS.sdiff hcard (by omega) hC3 hK' with ⟨ℓ, ρ, h, hs⟩ | ⟨rfl, hc⟩
  swap
  · exact absurd (split_K5 h3 hS hn hx hy hxy hc) hK
  by_cases hcom : ∃ c₁ c₂ c₃, c₁ ≠ c₂ ∧ c₁ ≠ c₃ ∧ c₂ ≠ c₃ ∧ ∀ c, (c = c₁ ∨ c = c₂ ∨ c = c₃) →
      c ∈ S \ {x, y} ∧ G.Adj x c ∧ G.Adj y c
  · -- Three common neighbours: the graph is `K₅`.
    obtain ⟨c₁, c₂, c₃, h₁₂, h₁₃, h₂₃, hc⟩ := hcom
    obtain ⟨m₁, a₁, b₁⟩ := hc c₁ (by simp)
    obtain ⟨m₂, a₂, b₂⟩ := hc c₂ (by simp)
    obtain ⟨m₃, a₃, b₃⟩ := hc c₃ (by simp)
    have hall : ∀ w ∈ S, w = x ∨ w = y ∨ w = c₁ ∨ w = c₂ ∨ w = c₃ := fun w hw => by
      by_contra! h
      exact hK (common_three h3 hx hy hxy h2' m₁ m₂ m₃ h₁₂ h₁₃ h₂₃ a₁ a₂ a₃ b₁ b₂ b₃ (w := w)
        (mem_three.mpr ⟨mem_two.mpr ⟨hw, h.1, h.2.1⟩, h.2.2⟩))
    have pair : ∀ c d e, c ∈ S \ {x, y} → d ∈ S \ {x, y} → c ≠ d → c ≠ e → d ≠ e →
        (∀ w ∈ S, w = x ∨ w = y ∨ w = c ∨ w = d ∨ w = e) → G.Adj c d := by
      intro c d e hc hd hcd hce hde hall
      obtain ⟨p, -, hp, q, hq, hqc, hpq⟩ := (h2 e).cross {c} (a := c) (b := d)
        (mem_three.mpr ⟨hc.1, (mem_two.mp hc).2.1, (mem_two.mp hc).2.2, hce⟩) rfl
        (mem_three.mpr ⟨hd.1, (mem_two.mp hd).2.1, (mem_two.mp hd).2.2, hde⟩) hcd.symm
      have hq := mem_three.mp hq
      rw [Set.mem_singleton_iff.mp hp] at hpq
      rcases hall q hq.1 with h | h | h | h | h
      exacts [absurd h hq.2.1, absurd h hq.2.2.1, absurd h hqc, h ▸ hpq, absurd h hq.2.2.2]
    have p₁₂ := pair c₁ c₂ c₃ m₁ m₂ h₁₂ h₁₃ h₂₃ hall
    have p₁₃ := pair c₁ c₃ c₂ m₁ m₃ h₁₃ h₁₂ h₂₃.symm fun w hw => by have := hall w hw; tauto
    have p₂₃ := pair c₂ c₃ c₁ m₂ m₃ h₂₃ h₁₂.symm h₁₃.symm fun w hw => by have := hall w hw; tauto
    refine .inr ⟨?_, fun a ha b hb hab => ?_⟩
    · have hSe : S = {x, y, c₁, c₂, c₃} := by
        ext w
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
        refine ⟨hall w, ?_⟩
        rintro (rfl | rfl | rfl | rfl | rfl)
        exacts [hx, hy, m₁.1, m₂.1, m₃.1]
      have h₁ := Set.ncard_insert_le x {y, c₁, c₂, c₃}
      have h₂ := Set.ncard_insert_le y {c₁, c₂, c₃}
      have h₃ := Set.ncard_insert_le c₁ {c₂, c₃}
      have h₄ := Set.ncard_insert_le c₂ {c₃}
      rw [Set.ncard_singleton] at h₄
      rw [← hSe] at h₁
      omega
    · rcases hall a ha with rfl | rfl | rfl | rfl | rfl <;>
        rcases hall b hb with rfl | rfl | rfl | rfl | rfl <;>
        first
          | exact absurd rfl hab
          | assumption
          | (apply SimpleGraph.Adj.symm; assumption)
  -- Otherwise the parities near `x` and near `y` can be chosen.
  have hM := solve (M := fun a b => ρ x a b + ρ x b a + (ℓ b x + ℓ x a + ℓ b a))
    (A := {a | a ∈ S \ {x, y} ∧ G.Adj x a}) (B := {b | b ∈ S \ {x, y} ∧ G.Adj y b}) ?_ ?_ ?_ ?_
  · obtain ⟨α, β, hM⟩ := hM
    exact .inl (HTs.extend hxy.ne h hs hx fun a ha b hb hab hax hay hbx hby hxa hyb =>
      hM a ⟨mem_two.mpr ⟨ha, hax, hay⟩, hxa⟩ b ⟨mem_two.mpr ⟨hb, hbx, hby⟩, hyb⟩ hab)
  · rintro a ⟨ha, hxa⟩ a' ⟨ha', hxa'⟩ b ⟨hb, hyb⟩ b' ⟨hb', hyb'⟩ h₁ h₂ h₃ h₄ h₅ h₆
    rcases linked_or_crossed _ G (S \ {x, y}) hS.sdiff rfl h2' a ha a' ha' b hb b' hb' h₁ h₃ h₄ h₅
      h₆ h₂ with hl | hc
    · exact rect h hxy.ne hx hl hxa hxa' hyb hyb'
    · exact absurd (hc.K33 hx hy hxy hxa hxa' hyb hyb') hK
  · intro a b c ha hb hc ha' hb' hc'
    by_contra! hne
    refine hcom ⟨a, b, c, hne.1, hne.2.1, hne.2.2, ?_⟩
    rintro d (rfl | rfl | rfl)
    exacts [⟨ha.1, ha.2, ha'.2⟩, ⟨hb.1, hb.2, hb'.2⟩, ⟨hc.1, hc.2, hc'.2⟩]
  · obtain ⟨a, ha, e₁, e₂, -, e₃⟩ := exists_nbr h3 (by omega) hx hxy.ne hxy.ne
    obtain ⟨a', ha', e₁', e₂', e₄, e₃'⟩ := exists_nbr h3 (by omega) hx hxy.ne e₁.symm
    exact ⟨a, ⟨mem_two.mpr ⟨ha, e₁, e₂⟩, e₃⟩, a', ⟨mem_two.mpr ⟨ha', e₁', e₂'⟩, e₃'⟩, e₄.symm⟩
  · obtain ⟨a, ha, e₁, e₂, -, e₃⟩ := exists_nbr h3 (by omega) hy hxy.ne' hxy.ne'
    obtain ⟨a', ha', e₁', e₂', e₄, e₃'⟩ := exists_nbr h3 (by omega) hy hxy.ne' e₁.symm
    exact ⟨a, ⟨mem_two.mpr ⟨ha, e₂, e₁⟩, e₃⟩, a', ⟨mem_two.mpr ⟨ha', e₂', e₁'⟩, e₃'⟩, e₄.symm⟩

end Core

section Decomposition

variable {V W : Type*} {G H : SimpleGraph V} {S T X Y Z K : Set V}

private theorem not_K33_sum {S₁ S₂ : Set V} {u v : V} (h₁ : ¬ K33 G S₁) (h₂ : ¬ K33 G S₂)
    (hS : S ⊆ S₁ ∪ S₂) (hu : ∀ z ∈ S₁, z ∈ S₂ → z = u ∨ z = v)
    (hc : ∀ z ∈ S₁, z ∈ S₂ → ∀ w ∈ S₁, w ∈ S₂ → z ≠ w → G.Adj z w)
    (hno : ∀ p ∈ S₁, p ∉ S₂ → ∀ q ∈ S₂, q ∉ S₁ → ¬ G.Adj p q) : ¬ K33 G S :=
  fun h => (h.sum hS hu hc hno).elim h₁ h₂

/-! ### Edge-maximal graphs without `K₃,₃` -/

private theorem sup_edge_adj {a b p q : V} :
    (H ⊔ SimpleGraph.edge p q).Adj a b ↔ H.Adj a b ∨ (a ≠ b ∧ (a = p ∧ b = q ∨ a = q ∧ b = p)) := by
  rw [SimpleGraph.sup_adj, SimpleGraph.edge_adj]
  tauto

-- Every graph without a model of `K₃,₃` on a finite set extends to an edge-maximal one.
private theorem exists_sat (hS : S.Finite) : ∀ (n : ℕ) (G : SimpleGraph V), ¬ K33 G S →
    {e : V × V | e.1 ∈ S ∧ e.2 ∈ S ∧ e.1 ≠ e.2 ∧ ¬ G.Adj e.1 e.2}.ncard = n →
    ∃ H, G ≤ H ∧ ¬ K33 H S ∧
      ∀ p ∈ S, ∀ q ∈ S, p ≠ q → ¬ H.Adj p q → K33 (H ⊔ SimpleGraph.edge p q) S := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro G hG hn
  by_cases h : ∀ p ∈ S, ∀ q ∈ S, p ≠ q → ¬ G.Adj p q → K33 (G ⊔ SimpleGraph.edge p q) S
  · exact ⟨G, le_rfl, hG, h⟩
  push Not at h
  obtain ⟨p, hp, q, hq, hpq, hadj, hK⟩ := h
  have hex := ih _ (?_ : _ < n) (G ⊔ SimpleGraph.edge p q) hK rfl
  · obtain ⟨H, h₁, h₂, h₃⟩ := hex
    exact ⟨H, le_sup_left.trans h₁, h₂, h₃⟩
  · rw [← hn]
    refine Set.ncard_lt_ncard ⟨fun e he => ⟨he.1, he.2.1, he.2.2.1, fun h => he.2.2.2 (.inl h)⟩,
      fun h => ?_⟩ ((hS.prod hS).subset fun e he => ⟨he.1, he.2.1⟩)
    exact (h (a := (p, q)) ⟨hp, hq, hpq, hadj⟩).2.2.2
      (sup_edge_adj.mpr (.inr ⟨hpq, .inl ⟨rfl, rfl⟩⟩))

private theorem not_K33_pair {a b c : V} : ¬ K33 G {a, b, c} := fun h => by
  have h₁ := h.six_le (by simp)
  have h₂ := Set.ncard_insert_le a {b, c}
  have h₃ := Set.ncard_insert_le b {c}
  rw [Set.ncard_singleton] at h₃
  omega

-- Joining two parts of a graph without edges between them by one edge creates no `K₃,₃`.
private theorem add_bridge {J : Set V} {j s : V} (hK : ¬ K33 H S) (hJ : J ⊆ S) (hj : j ∈ J)
    (hs : s ∈ S) (hsJ : s ∉ J) (hno : ∀ a ∈ J, ∀ b ∈ S, b ∉ J → ¬ H.Adj a b) :
    ¬ K33 (H ⊔ SimpleGraph.edge j s) S := fun h => by
  refine not_K33_sum (S₁ := J) (S₂ := (S \ J) ∪ {j})
    (u := j) (v := j) (fun h => ?_) (fun h => ?_)
    ?_ ?_ ?_ ?_ h
  · refine hK (h.mono hJ fun a ha b hb hab => ?_)
    rcases sup_edge_adj.mp hab with h | ⟨-, ⟨-, rfl⟩ | ⟨rfl, -⟩⟩
    exacts [h, absurd hb hsJ, absurd ha hsJ]
  · refine not_K33_sum (S₁ := S \ J) (S₂ := {s, j, j})
      (u := s) (v := s) (fun h => ?_) (fun h => ?_)
      ?_ ?_ ?_ ?_ h
    · refine hK (h.mono Set.sdiff_subset fun a ha b hb hab => ?_)
      rcases sup_edge_adj.mp hab with h | ⟨-, ⟨rfl, -⟩ | ⟨-, rfl⟩⟩
      exacts [h, absurd hj ha.2, absurd hj hb.2]
    · exact not_K33_pair h
    · rintro z (hz | rfl)
      exacts [.inl hz, .inr (by simp)]
    · rintro z hz (rfl | rfl | rfl)
      exacts [.inl rfl, absurd hj hz.2, absurd hj hz.2]
    · rintro z hz (rfl | rfl | rfl) w hw (rfl | rfl | rfl) hne
      all_goals first | exact absurd rfl hne | exact absurd hj hz.2 | exact absurd hj hw.2
    · rintro p hp hp' q hq hq' hpq
      rcases sup_edge_adj.mp hpq with e | ⟨-, ⟨rfl, -⟩ | ⟨rfl, -⟩⟩
      · rcases hq with rfl | rfl | rfl
        · exact hq' ⟨hs, hsJ⟩
        · exact hno _ hj p hp.1 hp.2 e.symm
        · exact hno _ hj p hp.1 hp.2 e.symm
      · exact hp.2 hj
      · exact hp' (.inl rfl)
  · intro z hz
    by_cases h : z ∈ J
    exacts [.inl h, .inr (.inl ⟨hz, h⟩)]
  · rintro z hz (hz' | rfl)
    exacts [absurd hz hz'.2, .inl rfl]
  · rintro z hz (hz' | rfl) w hw (hw' | rfl) hne
    exacts [absurd hz hz'.2, absurd hz hz'.2, absurd hw hw'.2, absurd rfl hne]
  · rintro p hp hp' q hq hq' hpq
    have hpj : p ≠ j := fun h => hp' (.inr h)
    rcases hq with hq | rfl
    · rcases sup_edge_adj.mp hpq with h | ⟨-, ⟨rfl, -⟩ | ⟨rfl, -⟩⟩
      exacts [hno p hp q hq.1 hq.2 h, hpj rfl, hsJ hp]
    · exact hq' hj

-- Joining neighbours of a cut vertex on its two sides creates no `K₃,₃`.
private theorem add_triangle {J R : Set V} {j r u : V} (hK : ¬ K33 H S) (hJ : J ⊆ S) (hR : R ⊆ S)
    (hu : u ∈ S) (hSc : ∀ z ∈ S, z ∈ J ∨ z ∈ R ∨ z = u) (hJR : ∀ z ∈ J, z ∉ R) (huJ : u ∉ J)
    (huR : u ∉ R) (hj : j ∈ J) (hr : r ∈ R) (huj : H.Adj u j) (hur : H.Adj u r)
    (hno : ∀ a ∈ J, ∀ b ∈ R, ¬ H.Adj a b) : ¬ K33 (H ⊔ SimpleGraph.edge j r) S := fun h => by
  have hrJ : r ∉ J := fun h => hJR r h hr
  have hjR : j ∉ R := hJR j hj
  refine not_K33_sum (S₁ := J ∪ {u}) (S₂ := R ∪ {u, j})
    (u := u) (v := j) (fun h => ?_) (fun h => ?_)
    ?_ ?_ ?_ ?_ h
  · refine hK (h.mono (Set.union_subset hJ (by simpa using hu)) fun a ha b hb hab => ?_)
    rcases sup_edge_adj.mp hab with h | ⟨-, ⟨-, rfl⟩ | ⟨rfl, -⟩⟩
    · exact h
    · rcases hb with hb | rfl
      exacts [absurd hb hrJ, absurd hr huR]
    · rcases ha with ha | rfl
      exacts [absurd ha hrJ, absurd hr huR]
  · refine not_K33_sum (S₁ := R ∪ {u}) (S₂ := {u, j, r})
      (u := u) (v := r) (fun h => ?_) (fun h => ?_)
      ?_ ?_ ?_ ?_ h
    · refine hK (h.mono (Set.union_subset hR (by simpa using hu)) fun a ha b hb hab => ?_)
      rcases sup_edge_adj.mp hab with h | ⟨-, ⟨rfl, -⟩ | ⟨-, rfl⟩⟩
      · exact h
      · rcases ha with ha | rfl
        exacts [absurd ha hjR, absurd hj huJ]
      · rcases hb with hb | rfl
        exacts [absurd hb hjR, absurd hj huJ]
    · exact not_K33_pair h
    · rintro z (hz | rfl | rfl)
      exacts [.inl (.inl hz), .inr (.inl rfl), .inr (.inr (.inl rfl))]
    · rintro z hz (rfl | rfl | rfl)
      · exact .inl rfl
      · rcases hz with hz | rfl
        exacts [absurd hz hjR, .inl rfl]
      · exact .inr rfl
    · rintro z hz (rfl | rfl | rfl) w hw (rfl | rfl | rfl) hne
      · exact absurd rfl hne
      · rcases hw with hw | rfl
        exacts [absurd hw hjR, absurd rfl hne]
      · exact .inl hur
      · rcases hz with hz | rfl
        exacts [absurd hz hjR, absurd rfl hne]
      · exact absurd rfl hne
      · rcases hz with hz | rfl
        exacts [absurd hz hjR, .inl hur]
      · exact .inl hur.symm
      · rcases hw with hw | rfl
        exacts [absurd hw hjR, .inl hur.symm]
      · exact absurd rfl hne
    · rintro p hp hp' q hq hq' hpq
      have hq : q = j := by
        rcases hq with rfl | rfl | rfl
        exacts [absurd (.inr rfl) hq', rfl, absurd (.inl hr) hq']
      subst hq
      have hpR : p ∈ R := hp.resolve_right fun h => hp' (.inl h)
      rcases sup_edge_adj.mp hpq with h | ⟨-, ⟨rfl, -⟩ | ⟨rfl, -⟩⟩
      exacts [hno _ hj p hpR h.symm, hjR hpR, hp' (.inr (.inr rfl))]
  · intro z hz
    rcases hSc z hz with h | h | h
    exacts [.inl (.inl h), .inr (.inl h), .inl (.inr h)]
  · rintro z (hz | hz) (hz' | hz')
    exacts [absurd hz' (hJR z hz), hz', .inl hz, .inl hz]
  · have hc : ∀ z ∈ J ∪ {u}, z ∈ R ∪ {u, j} → z = u ∨ z = j := by
      rintro z (hz | hz) (hz' | hz')
      exacts [absurd hz' (hJR z hz), hz', .inl hz, .inl hz]
    intro z hz hz' w hw hw' hne
    rcases hc z hz hz' with rfl | rfl <;> rcases hc w hw hw' with rfl | rfl
    exacts [absurd rfl hne, .inl huj, .inl huj.symm, absurd rfl hne]
  · rintro p hp hp' q hq hq' hpq
    have hpJ : p ∈ J := hp.resolve_right fun h => hp' (.inr (.inl h))
    have hqR : q ∈ R := by
      rcases hq with h | rfl | rfl
      exacts [h, absurd (.inr rfl) hq', absurd (.inl hj) hq']
    rcases sup_edge_adj.mp hpq with h | ⟨-, ⟨rfl, -⟩ | ⟨rfl, -⟩⟩
    exacts [hno p hpJ q hqR h, hp' (.inr (.inr rfl)), hrJ hpJ]

section Sat

variable (hK : ¬ K33 H S)
  (hsat : ∀ p ∈ S, ∀ q ∈ S, p ≠ q → ¬ H.Adj p q → K33 (H ⊔ SimpleGraph.edge p q) S)

include hK hsat

-- An edge-maximal graph stays connected when a vertex is removed.
private theorem sat_con2 (hcard : 4 ≤ S.ncard) (u : V) : Conn H (S \ {u}) := by
  by_contra hc
  obtain ⟨e, he, heu, -⟩ := exists_fourth hcard u u u
  obtain ⟨J, hJ, ⟨j, hj⟩, ⟨r, hr, hrJ⟩, hcl⟩ := exists_split (X := S \ {u}) ⟨e, he, heu⟩ hc
  have hJS : J ⊆ S := hJ.trans Set.sdiff_subset
  by_cases h₁ : u ∈ S ∧ ∃ j ∈ J, H.Adj u j
  · by_cases h₂ : ∃ r ∈ (S \ {u}) \ J, H.Adj u r
    · obtain ⟨hu, j, hj, huj⟩ := h₁
      obtain ⟨r, hr, hur⟩ := h₂
      refine add_triangle (R := (S \ {u}) \ J) hK hJS (Set.sdiff_subset.trans Set.sdiff_subset) hu
        (fun z hz => ?_) (fun z hz h => h.2 hz) (fun h => (hJ h).2 rfl) (fun h => h.1.2 rfl) hj hr
        huj hur (fun a ha b hb => hcl a ha b hb.1 hb.2)
        (hsat j (hJS hj) r hr.1.1 (fun e => hr.2 (e ▸ hj)) (hcl j hj r hr.1 hr.2))
      by_cases hzu : z = u
      · exact .inr (.inr hzu)
      by_cases hzJ : z ∈ J
      exacts [.inl hzJ, .inr (.inl ⟨⟨hz, hzu⟩, hzJ⟩)]
    · push Not at h₂
      refine add_bridge (J := (S \ {u}) \ J) hK (Set.sdiff_subset.trans Set.sdiff_subset) ⟨hr, hrJ⟩
        (hJS hj) (fun h => h.2 hj) (fun a ha b hb hbR hab => ?_)
        (hsat r hr.1 j (hJS hj) (fun e => hrJ (e ▸ hj)) fun h => hcl j hj r hr hrJ h.symm)
      by_cases hbu : b = u
      · exact h₂ a ha (hbu ▸ hab.symm)
      · have hbJ : b ∈ J := by_contra fun h => hbR ⟨⟨hb, hbu⟩, h⟩
        exact hcl b hbJ a ha.1 ha.2 hab.symm
  · refine add_bridge (J := J) hK hJS hj hr.1 hrJ (fun a ha b hb hbJ hab => ?_)
      (hsat j (hJS hj) r hr.1 (fun e => hrJ (e ▸ hj)) (hcl j hj r hr hrJ))
    by_cases hbu : b = u
    · subst hbu
      exact h₁ ⟨hb, a, ha, hab.symm⟩
    · exact hcl a ha b ⟨hb, hbu⟩ hbJ hab

end Sat

-- An edge between the two vertices of a separation can be replaced by a path through the other
-- side.
private theorem virtual_edge {J R : Set V} {u v : V} (h2 : ∀ u, Conn H (S \ {u})) (huv : u ≠ v)
    (hu : u ∈ S) (hv : v ∈ S) (hJ : J ⊆ S) (hR : R ⊆ S) (hRn : R.Nonempty) (huR : u ∉ R)
    (hvR : v ∉ R) (hJR : ∀ z ∈ J, z ∉ R)
    (hcl : ∀ a ∈ R, ∀ b ∈ S, b ∉ R → b ≠ u → b ≠ v → ¬ H.Adj a b)
    (h : K33 (H ⊔ SimpleGraph.edge u v) (J ∪ {u, v})) : K33 H S := by
  obtain ⟨r, hr⟩ := hRn
  have hCs := comp_sub (G := H) (X := R) r
  have hCc := conn_comp (G := H) hr
  have hCm := mem_comp (G := H) hr
  have hCcl := fun a b => comp_closed (G := H) (X := R) (v := r) (a := a) (b := b)
  generalize comp H R r = C at hCs hCc hCm hCcl
  have ht : ∀ p q, p ∈ S → q ∈ S → p ≠ q → p ∉ R → (∀ b, b ∉ R → b ≠ p → b ≠ q → b ∈ S →
      ∀ a ∈ R, ¬ H.Adj a b) → q ∉ R → ∃ c ∈ C, H.Adj c p := by
    intro p q hp _ hpq hpR hcl' hqR
    obtain ⟨a, -, haC, b, hb, hbC, hab⟩ := (h2 q).cross C (a := r) (b := p)
      ⟨hR hr, fun e => hqR (e ▸ hr)⟩ hCm ⟨hp, hpq⟩ fun h => hpR (hCs h)
    have hbR : b ∉ R := fun h => hbC (hCcl a b haC h hab)
    by_cases hbp : b = p
    · exact ⟨a, haC, hbp ▸ hab⟩
    · exact absurd hab (hcl' b hbR hbp hb.2 hb.1 a (hCs haC))
  obtain ⟨c, hc, hcu⟩ := ht u v hu hv huv huR (fun b h₁ h₂ h₃ h₄ a ha => hcl a ha b h₄ h₁ h₂ h₃) hvR
  obtain ⟨d, hd, hdv⟩ := ht v u hv hu huv.symm hvR
    (fun b h₁ h₂ h₃ h₄ a ha => hcl a ha b h₄ h₁ h₃ h₂) huR
  refine h.of_absorb (x := u) (R := C) (hCs.trans hR) ?_ ?_ ?_ ?_
  · rintro z (hz | rfl | rfl)
    exacts [hJ hz, hu, hv]
  · rintro z (hz | rfl | rfl) hzC
    exacts [hJR z hz (hCs hzC), huR (hCs hzC), hvR (hCs hzC)]
  · rw [Set.insert_eq]
    exact (conn_singleton u).union hCc (.inr ⟨u, rfl, c, hc, hcu.symm⟩)
  · intro z _ w _ hzw
    rcases sup_edge_adj.mp hzw with h | ⟨-, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    exacts [.inl h, .inr (.inl ⟨rfl, d, hd, hdv⟩), .inr (.inr ⟨rfl, d, hd, hdv.symm⟩)]

-- In an edge-maximal graph, the two vertices of a separation are adjacent.
private theorem sat_edge {J : Set V} {u v : V} (hK : ¬ K33 H S)
    (hsat : ∀ p ∈ S, ∀ q ∈ S, p ≠ q → ¬ H.Adj p q → K33 (H ⊔ SimpleGraph.edge p q) S)
    (h2 : ∀ u, Conn H (S \ {u})) (huv : u ≠ v) (hu : u ∈ S) (hv : v ∈ S) (hJ : J ⊆ S \ {u, v})
    (hJn : J.Nonempty) (hR : ∃ r ∈ S \ {u, v}, r ∉ J)
    (hcl : ∀ a ∈ J, ∀ b ∈ S \ {u, v}, b ∉ J → ¬ H.Adj a b) : H.Adj u v := by
  by_contra hadj
  have huJ : u ∉ J := fun h => (hJ h).2 (.inl rfl)
  have hvJ : v ∉ J := fun h => (hJ h).2 (.inr rfl)
  have hJS := hJ.trans Set.sdiff_subset
  have hRS : (S \ {u, v}) \ J ⊆ S := Set.sdiff_subset.trans Set.sdiff_subset
  refine not_K33_sum (S₁ := J ∪ {u, v}) (S₂ := ((S \ {u, v}) \ J) ∪ {u, v})
    (u := u) (v := v) (fun h => ?_) (fun h => ?_)
    ?_ ?_ ?_ ?_ (hsat u hu v hv huv hadj)
  · obtain ⟨r, hr, hrJ⟩ := hR
    exact hK (virtual_edge h2 huv hu hv hJS hRS ⟨r, hr, hrJ⟩ (fun h => h.1.2 (.inl rfl))
      (fun h => h.1.2 (.inr rfl)) (fun z hz h => h.2 hz) (fun a ha b hb hbR hbu hbv hab => by
        have hbJ : b ∈ J := by_contra fun h => hbR ⟨mem_two.mpr ⟨hb, hbu, hbv⟩, h⟩
        exact hcl b hbJ a ha.1 ha.2 hab.symm) h)
  · exact hK (virtual_edge h2 huv hu hv hRS hJS hJn huJ hvJ (fun z hz h => hz.2 h)
      (fun a ha b hb hbJ hbu hbv => hcl a ha b (mem_two.mpr ⟨hb, hbu, hbv⟩) hbJ) h)
  · intro z hz
    by_cases h₁ : z ∈ ({u, v} : Set V)
    · exact .inl (.inr h₁)
    by_cases h₂ : z ∈ J
    exacts [.inl (.inl h₂), .inr (.inl ⟨⟨hz, h₁⟩, h₂⟩)]
  · rintro z (hz | hz) (hz' | hz')
    exacts [absurd hz hz'.2, hz', hz, hz]
  · have hc : ∀ z ∈ J ∪ {u, v}, z ∈ ((S \ {u, v}) \ J) ∪ {u, v} → z = u ∨ z = v := by
      rintro z (hz | hz) (hz' | hz')
      exacts [absurd hz hz'.2, hz', hz, hz]
    intro z hz hz' w hw hw' hne
    rcases hc z hz hz' with rfl | rfl <;> rcases hc w hw hw' with rfl | rfl
    exacts [absurd rfl hne, sup_edge_adj.mpr (.inr ⟨hne, .inl ⟨rfl, rfl⟩⟩),
      sup_edge_adj.mpr (.inr ⟨hne, .inr ⟨rfl, rfl⟩⟩), absurd rfl hne]
  · rintro p hp hp' q hq hq' hpq
    have hpJ : p ∈ J := hp.resolve_right fun h => hp' (.inr h)
    have hqR : q ∈ (S \ {u, v}) \ J := hq.resolve_right fun h => hq' (.inr h)
    rcases sup_edge_adj.mp hpq with h | ⟨-, ⟨rfl, -⟩ | ⟨rfl, -⟩⟩
    exacts [hcl p hpJ q hqR.1 hqR.2 h, huJ hpJ, hvJ hpJ]

/-! ### The flat certificate -/

-- The vertices of index `j` together with the attachment vertices of the piece `j`.
private def piece (S : Set V) (t : V → ℕ) (A : ℕ → Set V) (j : ℕ) : Set V :=
  {w | w ∈ S ∧ t w = j} ∪ A j

-- The pieces `0, 1, …` are glued one after another along cliques with at most two vertices, and
-- every piece has at most five vertices or a parity certificate.
private structure Flat (H : SimpleGraph V) (S : Set V) (t : V → ℕ) (A : ℕ → Set V) : Prop where
  bound : ∀ w ∈ S, t w < S.ncard
  attach : ∀ p ∈ S, ∀ q ∈ S, H.Adj p q → t p < t q → p ∈ A (t q)
  sub : ∀ j, A j ⊆ S
  clique : ∀ j, ∀ p ∈ A j, ∀ q ∈ A j, p ≠ q → H.Adj p q
  two : ∀ j, ∃ u v, ∀ z ∈ A j, z = u ∨ z = v
  leaf : ∀ j, (piece S t A j).ncard ≤ 5 ∨ HT H (piece S t A j)

-- Gluing the pieces one after another creates no `K₃,₃`.
private theorem not_K33_of_pieces {t : V → ℕ} {A : ℕ → Set V} (hS : S.Finite)
    (hatt : ∀ p ∈ S, ∀ q ∈ S, H.Adj p q → t p < t q → p ∈ A (t q))
    (hcl : ∀ j, ∀ p ∈ A j, ∀ q ∈ A j, p ≠ q → H.Adj p q)
    (htwo : ∀ j, ∃ u v, ∀ z ∈ A j, z = u ∨ z = v)
    (hleaf : ∀ j, ¬ K33 H (piece S t A j)) : ¬ K33 H S := by
  have key : ∀ j, ¬ K33 H {w | w ∈ S ∧ t w < j} := by
    intro j
    induction j with
    | zero =>
      rintro ⟨X, h⟩
      obtain ⟨z, hz⟩ := (h.conn (false, 0)).1
      exact absurd (h.sub _ hz).2 (Nat.not_lt_zero _)
    | succ j ih =>
      intro h
      obtain ⟨u, v, huv⟩ := htwo j
      refine not_K33_sum (S₁ := {w | w ∈ S ∧ t w < j})
        (S₂ := {w | w ∈ piece S t A j ∧ w ∈ S ∧ t w ≤ j}) (u := u) (v := v) (fun h => ?_)
        (fun h => ?_) ?_ ?_ ?_ ?_ h
      · exact ih h
      · exact hleaf j (h.mono (fun z hz => hz.1) fun _ _ _ _ h => h)
      · rintro z ⟨hz, hzj⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hzj with h | h
        exacts [.inl ⟨hz, h⟩, .inr ⟨.inl ⟨hz, h⟩, hz, h.le⟩]
      · rintro z ⟨-, hz⟩ ⟨⟨-, h⟩ | h, -⟩
        exacts [absurd h hz.ne, huv z h]
      · rintro z ⟨-, hz⟩ ⟨⟨-, h⟩ | h, -⟩ w ⟨-, hw⟩ ⟨⟨-, h'⟩ | h', -⟩ hne
        exacts [absurd h hz.ne, absurd h hz.ne, absurd h' hw.ne, hcl j z h w h' hne]
      · rintro p ⟨hp, hpj⟩ hp' q ⟨-, hq, hqj⟩ hq' hpq
        have hqj : t q = j := le_antisymm hqj (not_lt.mp fun h => hq' ⟨hq, h⟩)
        have := hatt p hp q hq hpq (hqj ▸ hpj)
        exact hp' ⟨.inr (hqj ▸ this), hp, hpj.le⟩
  obtain ⟨N, hN⟩ : ∃ N, ∀ w ∈ S, t w < N := by
    obtain ⟨N, hN⟩ := (hS.image t).bddAbove
    exact ⟨N + 1, fun w hw => Nat.lt_succ_of_le (hN ⟨w, hw, rfl⟩)⟩
  exact fun h => key N (h.mono (fun z hz => ⟨hz, hN z hz⟩) fun _ _ _ _ h => h)

-- Connectedness without any two distinct vertices of the set implies it without any two vertices.
private theorem con3_of_distinct (hcard : 4 ≤ S.ncard)
    (h : ∀ p ∈ S, ∀ q ∈ S, p ≠ q → Conn G (S \ {p, q})) (p q : V) : Conn G (S \ {p, q}) := by
  have h₁ : ∀ p ∈ S, Conn G (S \ {p}) := by
    intro p hp
    obtain ⟨a, ha, hap, -⟩ := exists_fourth hcard p p p
    obtain ⟨b, hb, hbp, hba, -⟩ := exists_fourth hcard p a a
    obtain ⟨c, hc, hcp, hca, hcb⟩ := exists_fourth hcard p a b
    have := (h p hp a ha hap.symm).union (h p hp b hb hbp.symm)
      (.inl ⟨c, mem_two.mpr ⟨hc, hcp, hca⟩, mem_two.mpr ⟨hc, hcp, hcb⟩⟩)
    convert this using 1
    ext z
    simp only [Set.mem_sdiff, Set.mem_singleton_iff, Set.mem_union, Set.mem_insert_iff, not_or]
    grind
  have h₀ : Conn G S := by
    obtain ⟨a, ha, -⟩ := exists_fourth hcard p p p
    obtain ⟨b, hb, hba, -⟩ := exists_fourth hcard a a a
    obtain ⟨c, hc, hca, hcb, -⟩ := exists_fourth hcard a b b
    have := (h₁ a ha).union (h₁ b hb) (.inl ⟨c, ⟨hc, hca⟩, hc, hcb⟩)
    convert this using 1
    ext z
    simp only [Set.mem_sdiff, Set.mem_singleton_iff, Set.mem_union]
    grind
  by_cases hp : p ∈ S
  · by_cases hq : q ∈ S
    · by_cases hpq : p = q
      · subst hpq
        simpa using h₁ p hp
      · exact h p hp q hq hpq
    · convert h₁ p hp using 1
      ext z
      simp only [Set.mem_sdiff, Set.mem_singleton_iff, Set.mem_insert_iff]
      grind
  · by_cases hq : q ∈ S
    · convert h₁ q hq using 1
      ext z
      simp only [Set.mem_sdiff, Set.mem_singleton_iff, Set.mem_insert_iff]
      grind
    · convert h₀ using 1
      ext z
      simp only [Set.mem_sdiff, Set.mem_singleton_iff, Set.mem_insert_iff]
      grind

private theorem exists_min_ncard {P : Set V → Prop} (h : ∃ J, P J) :
    ∃ J, P J ∧ ∀ J', P J' → J.ncard ≤ J'.ncard := by
  classical
  have ex : ∃ n, ∃ J, P J ∧ J.ncard = n := by
    obtain ⟨J, hJ⟩ := h
    exact ⟨_, J, hJ, rfl⟩
  obtain ⟨J, hJ, hn⟩ := Nat.find_spec ex
  exact ⟨J, hJ, fun J' hJ' => hn ▸ Nat.find_min' ex ⟨J', hJ', rfl⟩⟩

-- A certificate with one piece.
private theorem flat_one [Nonempty V] (h : S.ncard ≤ 5 ∨ HT H S) (hS : S.Finite) :
    Flat H S (fun _ => 0) fun _ => ∅ where
  bound w hw := (Set.ncard_pos hS).mpr ⟨w, hw⟩
  attach _ _ _ _ _ h := absurd h (lt_irrefl _)
  sub _ := Set.empty_subset _
  clique _ _ h := absurd h (Set.notMem_empty _)
  two _ := ⟨Classical.arbitrary V, Classical.arbitrary V, fun _ h => absurd h (Set.notMem_empty _)⟩
  leaf j := by
    by_cases hj : j = 0
    · subst hj
      simpa [piece] using h
    · left
      simp [piece, Ne.symm hj]

-- Every graph without a model of `K₃,₃` on a finite set has a supergraph with a flat certificate.
private theorem exists_flat [Nonempty V] : ∀ (n : ℕ) (G : SimpleGraph V) (S : Set V), S.Finite →
    S.ncard = n → ¬ K33 G S → ∃ H, G ≤ H ∧ ∃ t A, Flat H S t A := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro G S hS hn hG
  by_cases h5 : S.ncard ≤ 5
  · exact ⟨G, le_rfl, _, _, flat_one (.inl h5) hS⟩
  obtain ⟨H, hGH, hK, hsat⟩ := exists_sat hS _ G hG rfl
  have h2 := sat_con2 hK hsat (by omega)
  by_cases h3 : ∀ p ∈ S, ∀ q ∈ S, p ≠ q → Conn H (S \ {p, q})
  · rcases core _ H S hS rfl (by omega) (con3_of_distinct (by omega) h3) hK with
      ⟨ℓ, ρ, h, -⟩ | ⟨h, -⟩
    exacts [⟨H, hGH, _, _, flat_one (.inr ⟨ℓ, ρ, h⟩) hS⟩, absurd h (by omega)]
  -- A separation with the smallest first side.
  let P : Set V → Prop := fun J => ∃ u ∈ S, ∃ v ∈ S, u ≠ v ∧ J ⊆ S \ {u, v} ∧ J.Nonempty ∧
    (∃ r ∈ S \ {u, v}, r ∉ J) ∧ ∀ a ∈ J, ∀ b ∈ S \ {u, v}, b ∉ J → ¬ H.Adj a b
  have hP : ∃ J, P J := by
    push Not at h3
    obtain ⟨p, hp, q, hq, hpq, hc⟩ := h3
    obtain ⟨z, hz, h₁, h₂, -⟩ := exists_fourth (S := S) (by omega) p q q
    obtain ⟨J, hJ, hJn, ⟨r, hr, hrJ⟩, hcl⟩ := exists_split ⟨z, mem_two.mpr ⟨hz, h₁, h₂⟩⟩ hc
    exact ⟨J, p, hp, q, hq, hpq, hJ, hJn, ⟨r, hr, hrJ⟩, hcl⟩
  obtain ⟨J, ⟨u, hu, v, hv, huv, hJ, hJn, ⟨r, hr, hrJ⟩, hcl⟩, hmin⟩ := exists_min_ncard hP
  have hadj : H.Adj u v := sat_edge hK hsat h2 huv hu hv hJ hJn ⟨r, hr, hrJ⟩ hcl
  have huJ : u ∉ J := fun h => (hJ h).2 (.inl rfl)
  have hvJ : v ∉ J := fun h => (hJ h).2 (.inr rfl)
  have hJS : J ⊆ S := hJ.trans Set.sdiff_subset
  have hJf : J.Finite := hS.subset hJS
  have hS₂ : J ∪ {u, v} ⊆ S := Set.union_subset hJS (by rintro z (rfl | rfl) <;> assumption)
  -- The small side is a leaf.
  have hleaf : (J ∪ {u, v}).ncard ≤ 5 ∨ HT H (J ∪ {u, v}) := by
    by_cases h5 : (J ∪ {u, v}).ncard ≤ 5
    · exact .inl h5
    have h3 : ∀ p ∈ J ∪ {u, v}, ∀ q ∈ J ∪ {u, v}, p ≠ q → Conn H ((J ∪ {u, v}) \ {p, q}) := by
      intro p hp q hq hpq
      by_contra hc
      obtain ⟨z, hz, h₁, h₂, -⟩ := exists_fourth (S := J ∪ {u, v}) (by omega) p q q
      obtain ⟨D, hD, ⟨d, hd⟩, ⟨e, he, heD⟩, hDc⟩ :=
        exists_split ⟨z, mem_two.mpr ⟨hz, h₁, h₂⟩⟩ hc
      have key : ∀ D ⊆ (J ∪ {u, v}) \ {p, q}, D.Nonempty →
          (∃ e ∈ (J ∪ {u, v}) \ {p, q}, e ∉ D) →
          (∀ a ∈ D, ∀ b ∈ (J ∪ {u, v}) \ {p, q}, b ∉ D → ¬ H.Adj a b) → u ∉ D → v ∉ D →
            False := by
        rintro D hD hDn ⟨e, he, heD⟩ hDc huD hvD
        have hDJ : D ⊆ J := fun z hz => (hD hz).1.resolve_right fun h =>
          h.elim (fun e => huD (e ▸ hz)) fun e => hvD (e ▸ hz)
        have hle := hmin D ⟨p, hS₂ hp, q, hS₂ hq, hpq, fun z hz => ⟨hJS (hDJ hz), (hD hz).2⟩, hDn,
          ⟨e, ⟨hS₂ he.1, he.2⟩, heD⟩, fun a ha b hb hbD hab => ?_⟩
        · have hDe : D = J := Set.eq_of_subset_of_ncard_le hDJ hle hJf
          subst hDe
          have hpu := hp.resolve_left fun h => (hD h).2 (.inl rfl)
          have hqu := hq.resolve_left fun h => (hD h).2 (.inr rfl)
          have heu := he.1.resolve_left heD
          have he₁ : e ≠ p := fun h => he.2 (.inl h)
          have he₂ : e ≠ q := fun h => he.2 (.inr h)
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hpu hqu heu
          grind
        · by_cases hbS : b ∈ J ∪ {u, v}
          · exact hDc a ha b ⟨hbS, hb.2⟩ hbD hab
          · exact hcl a (hDJ ha) b ⟨hb.1, fun h => hbS (.inr h)⟩ (fun h => hbS (.inl h)) hab
      by_cases huv' : u ∉ D ∧ v ∉ D
      · exact key D hD ⟨d, hd⟩ ⟨e, he, heD⟩ hDc huv'.1 huv'.2
      · refine key (((J ∪ {u, v}) \ {p, q}) \ D) Set.sdiff_subset ⟨e, he, heD⟩
          ⟨d, hD hd, fun h => h.2 hd⟩ (fun a ha b hb hbD hab => ?_) (fun huD => ?_) fun hvD => ?_
        · have : b ∈ D := by_contra fun h => hbD ⟨hb, h⟩
          exact hDc b this a ha.1 ha.2 hab.symm
        · have hvD : v ∈ D := by_contra fun h => huv' ⟨huD.2, h⟩
          exact hDc v hvD u huD.1 huD.2 hadj.symm
        · have huD : u ∈ D := by_contra fun h => huv' ⟨h, hvD.2⟩
          exact hDc u huD v hvD.1 hvD.2 hadj
    rcases core _ H (J ∪ {u, v}) (hS.subset hS₂) rfl (by omega)
      (con3_of_distinct (by omega) h3) (fun h => hK (h.mono hS₂ fun _ _ _ _ h => h)) with
      ⟨ℓ, ρ, h, -⟩ | ⟨h, -⟩
    exacts [.inr ⟨ℓ, ρ, h⟩, absurd h.le h5]
  -- The rest has a certificate by induction.
  have hcard : (S \ J).ncard + J.ncard = S.ncard := Set.ncard_sdiff_add_ncard_of_subset hJS hS
  have hJpos : 0 < J.ncard := (Set.ncard_pos hJf).mpr hJn
  obtain ⟨H₁, hHH, t, A, hF⟩ := ih (S \ J).ncard (by omega) H (S \ J) hS.sdiff rfl
    fun h => hK (h.mono Set.sdiff_subset fun _ _ _ _ h => h)
  let H' : SimpleGraph V :=
    { Adj := fun a b => (H₁.Adj a b ∧ a ∉ J ∧ b ∉ J) ∨ H.Adj a b
      symm := ⟨fun a b h => h.imp (fun h => ⟨h.1.symm, h.2.2, h.2.1⟩) fun h => h.symm⟩
      loopless := ⟨fun a h => h.elim (fun h => h.1.ne rfl) fun h => h.ne rfl⟩ }
  classical
  have e₁ : ∀ a b, a ∉ J → b ∉ J → (H'.Adj a b ↔ H₁.Adj a b) := fun a b ha hb =>
    ⟨fun h => h.elim (fun h => h.1) fun h => hHH h, fun h => .inl ⟨h, ha, hb⟩⟩
  have e₂ : ∀ a ∈ J ∪ {u, v}, ∀ b ∈ J ∪ {u, v}, H'.Adj a b → H.Adj a b := by
    rintro a ha b hb (⟨h, haJ, hbJ⟩ | h)
    · have ha := ha.resolve_left haJ
      have hb := hb.resolve_left hbJ
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      exacts [absurd rfl h.ne, hadj, hadj.symm, absurd rfl h.ne]
    · exact h
  have hp₁ : ∀ j ≠ (S \ J).ncard, piece S (fun w => if w ∈ J then (S \ J).ncard else t w)
      (fun j => if j = (S \ J).ncard then {u, v} else A j) j = piece (S \ J) t A j := by
    intro j hj
    ext z
    simp only [piece, hj, ite_false, Set.mem_union, Set.mem_ofPred_eq, Set.mem_sdiff]
    by_cases hz : z ∈ J
    · simp [hz, Ne.symm hj]
    · simp [hz]
  have hp₂ : piece S (fun w => if w ∈ J then (S \ J).ncard else t w)
      (fun j => if j = (S \ J).ncard then {u, v} else A j) (S \ J).ncard = J ∪ {u, v} := by
    ext z
    simp only [piece, ite_true, Set.mem_union, Set.mem_ofPred_eq]
    refine or_congr_left ?_
    by_cases hz : z ∈ J
    · simp [hz, hJS hz]
    · simp only [hz, ite_false, iff_false, not_and]
      exact fun hzS => (hF.bound z ⟨hzS, hz⟩).ne
  refine ⟨H', hGH.trans fun a b h => .inr h, fun w => if w ∈ J then (S \ J).ncard else t w,
    fun j => if j = (S \ J).ncard then {u, v} else A j, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro w hw
    by_cases h : w ∈ J
    · simp only [h, ite_true]
      omega
    · have := hF.bound w ⟨hw, h⟩
      simp only [h, ite_false]
      omega
  · intro p hp q hq hpq hlt
    by_cases hqJ : q ∈ J
    · by_cases hpJ : p ∈ J
      · simp [hqJ, hpJ] at hlt
      · simp only [hqJ, ite_true]
        have h : H.Adj p q := hpq.resolve_left fun h => h.2.2 hqJ
        by_contra hpu
        exact hcl q hqJ p ⟨hp, hpu⟩ hpJ h.symm
    · have hqb := hF.bound q ⟨hq, hqJ⟩
      by_cases hpJ : p ∈ J
      · simp only [hqJ, hpJ, ite_true, ite_false] at hlt
        omega
      · simp only [hqJ, hpJ, ite_false] at hlt ⊢
        simp only [hqb.ne, ite_false]
        exact hF.attach p ⟨hp, hpJ⟩ q ⟨hq, hqJ⟩ ((e₁ p q hpJ hqJ).mp hpq) hlt
  · intro j
    by_cases hj : j = (S \ J).ncard
    · simp only [hj, ite_true]
      rintro z (rfl | rfl) <;> assumption
    · simp only [hj, ite_false]
      exact (hF.sub j).trans Set.sdiff_subset
  · intro j
    by_cases hj : j = (S \ J).ncard
    · simp only [hj, ite_true]
      rintro p (rfl | rfl) q (rfl | rfl) hpq
      exacts [absurd rfl hpq, .inr hadj, .inr hadj.symm, absurd rfl hpq]
    · simp only [hj, ite_false]
      intro p hp q hq hpq
      exact (e₁ p q (hF.sub j hp).2 (hF.sub j hq).2).mpr (hF.clique j p hp q hq hpq)
  · intro j
    by_cases hj : j = (S \ J).ncard
    · simp only [hj, ite_true]
      exact ⟨u, v, fun z hz => hz⟩
    · simp only [hj, ite_false]
      exact hF.two j
  · intro j
    by_cases hj : j = (S \ J).ncard
    · rw [hj, hp₂]
      exact hleaf.imp_right fun h => h.mono subset_rfl e₂
    · rw [hp₁ j hj]
      have hsub : piece (S \ J) t A j ⊆ S \ J := by
        rintro z (hz | hz)
        exacts [hz.1, hF.sub j hz]
      exact (hF.leaf j).imp_right fun h => h.mono subset_rfl fun a ha b hb hab =>
        (e₁ a b (hsub ha).2 (hsub hb).2).mp hab

end Decomposition

section Subdivision

open SimpleGraph

variable {V W : Type*} {G H : SimpleGraph V} {S T X Y Z K : Set V}

/-! ### Models of `K₃,₃` and subdivisions of `K₃,₃` -/

-- A subdivision of `K₃,₃` gives a model: contract the paths to their second branch vertices.
private theorem K33.of_subdivision (h : HasK33Subdivision G) : K33 G Set.univ := by
  obtain ⟨a, b, P, hinj, hP, hd⟩ := h
  have hab : ∀ i j, a i ≠ b j := fun i j e => by
    have := hinj (a₁ := .inl i) (a₂ := .inr j) e
    simp at this
  have ha : ∀ i j, a i = a j → i = j := fun i j e => by
    simpa using hinj (a₁ := .inl i) (a₂ := .inl j) e
  have hb : ∀ i j, b i = b j → i = j := fun i j e => by
    simpa using hinj (a₁ := .inr i) (a₂ := .inr j) e
  -- The path from `aᵢ` to `bⱼ` without its first vertex.
  have htail : ∀ i j, ∃ c, G.Adj (a i) c ∧ ∃ q : G.Walk c (b j),
      (∀ v ∈ q.support, v ∈ (P i j).support) ∧ a i ∉ q.support := fun i j => by
    have hp := hP i j
    revert hp
    generalize P i j = p
    intro hp
    generalize hbj : b j = e at p
    cases p with
    | nil => exact absurd hbj.symm (hab i j)
    | @cons _ c _ h q =>
      rw [Walk.cons_isPath_iff] at hp
      exact ⟨c, h, q, fun v hv => by simp [hv], hp.2⟩
  choose c hc q hq hqa using htail
  let B : Fin 3 → Set V := fun j => ⋃ i ∈ (Set.univ : Set (Fin 3)), {v | v ∈ (q i j).support}
  have hB : ∀ j v, v ∈ B j → ∃ i, v ∈ (q i j).support := fun j v hv => by
    simpa [B] using hv
  have hBm : ∀ i j v, v ∈ (q i j).support → v ∈ B j := fun i j v hv => by
    simpa [B] using ⟨i, hv⟩
  have hBc : ∀ j, Conn G (B j) := fun j => by
    have : B j = ({v | v ∈ (q 0 j).support} ∪ {v | v ∈ (q 1 j).support}) ∪
        {v | v ∈ (q 2 j).support} := by
      ext v
      simp only [B, Set.mem_iUnion, Set.mem_univ, exists_prop, true_and, Set.mem_union,
        Set.mem_ofPred_eq, Fin.exists_fin_succ, Fin.exists_fin_zero, or_false]
      simp [or_assoc]
    rw [this]
    exact ((conn_support _).union (conn_support _) (.inl ⟨b j, (q 0 j).end_mem_support,
      (q 1 j).end_mem_support⟩)).union (conn_support _) (.inl ⟨b j, .inl (q 0 j).end_mem_support,
      (q 2 j).end_mem_support⟩)
  have hBd : ∀ j l, j ≠ l → ∀ v ∈ B j, v ∉ B l := fun j l hjl v hv hv' => by
    obtain ⟨i, hi⟩ := hB j v hv
    obtain ⟨k, hk⟩ := hB l v hv'
    have h₁ := hd i j k l (by simp [hjl]) v (hq i j v hi) (hq k l v hk)
    have h₂ := hd k l i j (by simp [hjl.symm]) v (hq k l v hk) (hq i j v hi)
    rcases h₁ with rfl | rfl
    · exact hqa i j hi
    · rcases h₂ with h | h
      · exact hqa k l (h ▸ hk)
      · exact hjl (hb _ _ h)
  have hAB : ∀ i j, a i ∉ B j := fun i j hv => by
    obtain ⟨k, hk⟩ := hB j _ hv
    have hik : i ≠ k := fun h => hqa k j (h ▸ hk)
    have h₂ := hd k j i j (by simp [hik.symm]) (a i) (hq k j _ hk) (P i j).start_mem_support
    rcases h₂ with h | h
    · exact hik (ha _ _ h)
    · exact hab i j h
  refine ⟨fun i => bif i.1 then B i.2 else {a i.2}, fun i => Set.subset_univ _, ?_, ?_, ?_⟩
  · rintro ⟨_ | _, i⟩
    exacts [conn_singleton _, hBc i]
  · rintro ⟨_ | _, i⟩ ⟨_ | _, j⟩ hij z hz hz'
    · simp only [Bool.cond_false, Set.mem_singleton_iff] at hz hz'
      exact hij (by rw [ha i j (hz ▸ hz')])
    · simp only [Bool.cond_false, Bool.cond_true, Set.mem_singleton_iff] at hz hz'
      exact hAB i j (hz ▸ hz')
    · simp only [Bool.cond_false, Bool.cond_true, Set.mem_singleton_iff] at hz hz'
      exact hAB j i (hz' ▸ hz)
    · exact hBd i j (fun h => hij (by rw [h])) z hz hz'
  · have key : ∀ i j, Touch G {a i} (B j) := fun i j =>
      ⟨a i, rfl, c i j, hBm i j _ (q i j).start_mem_support, hc i j⟩
    rintro ⟨_ | _, i⟩ ⟨_ | _, j⟩ hij
    exacts [absurd rfl hij, key i j, (key j i).symm, absurd rfl hij]

open Classical in
-- Three vertices of a connected set are joined to a common vertex by three paths inside the set
-- that share nothing else.
private theorem Conn.tripod (hX : Conn G X) {x : Fin 3 → V} (hx : ∀ i, x i ∈ X) :
    ∃ c ∈ X, ∃ p : ∀ i, G.Walk c (x i), (∀ i, (p i).IsPath) ∧ (∀ i, ∀ v ∈ (p i).support, v ∈ X) ∧
      ∀ i j, i ≠ j → ∀ v ∈ (p i).support, v ∈ (p j).support → v = c := by
  obtain ⟨p, hp⟩ := hX.exists_walk (hx 0) (hx 1)
  obtain ⟨p, hpp, hp⟩ : ∃ p : G.Walk (x 0) (x 1), p.IsPath ∧ ∀ v ∈ p.support, v ∈ X :=
    ⟨p.bypass, p.bypass_isPath, fun v hv => hp v (p.support_bypass_subset_support hv)⟩
  -- A walk from the third vertex to `p` that meets `p` only at its end.
  have hq : ∀ {a b : V} (q : G.Walk a b), b ∈ p.support → (∀ v ∈ q.support, v ∈ X) →
      ∃ c ∈ p.support, ∃ q : G.Walk a c, (∀ v ∈ q.support, v ∈ X) ∧
        ∀ v ∈ q.support, v ∈ p.support → v = c := by
    intro a b q
    induction q with
    | nil => exact fun hb hq => ⟨_, hb, .nil, hq, fun v hv _ => by simpa using hv⟩
    | @cons a d b h q ih =>
      intro hb hq
      by_cases ha : a ∈ p.support
      · exact ⟨a, ha, .nil, fun v hv => hq v (by simp at hv; simp [hv]), fun v hv _ => by
          simpa using hv⟩
      · obtain ⟨c, hc, q', h₁, h₂⟩ := ih hb fun v hv => hq v (by simp [hv])
        refine ⟨c, hc, .cons h q', fun v hv => ?_, fun v hv hvp => ?_⟩
        · rcases List.mem_cons.mp (Walk.support_cons h q' ▸ hv) with rfl | hv
          exacts [hq _ (by simp), h₁ v hv]
        · rcases List.mem_cons.mp (Walk.support_cons h q' ▸ hv) with rfl | hv
          exacts [absurd hvp ha, h₂ v hv hvp]
  obtain ⟨q, hqX⟩ := hX.exists_walk (hx 2) (hx 0)
  obtain ⟨c, hc, q, hqX, hqp⟩ := hq q p.start_mem_support hqX
  have hspec := p.take_spec hc
  have hpp' : ((p.takeUntil c hc).append (p.dropUntil c hc)).IsPath := hspec.symm ▸ hpp
  have hdis : ∀ v ∈ (p.takeUntil c hc).support, v ∈ (p.dropUntil c hc).support → v = c := by
    intro v hv hv'
    by_contra hne
    exact hpp'.ne_of_mem_support_of_append hne hv hv' rfl
  have s₀ : ∀ v ∈ (p.takeUntil c hc).reverse.support, v ∈ p.support := fun v hv =>
    p.support_takeUntil_subset_support hc (by simpa using hv)
  have s₁ : ∀ v ∈ (p.dropUntil c hc).support, v ∈ p.support := fun v hv =>
    p.support_dropUntil_subset_support hc hv
  have s₂ : ∀ v ∈ q.reverse.bypass.support, v ∈ q.support := fun v hv => by
    simpa using q.reverse.support_bypass_subset_support hv
  refine ⟨c, hp c hc, fun i => match i with
    | 0 => (p.takeUntil c hc).reverse
    | 1 => p.dropUntil c hc
    | 2 => q.reverse.bypass, ?_, ?_, ?_⟩
  · intro i
    fin_cases i
    exacts [(hpp.takeUntil hc).reverse, hpp.dropUntil hc, q.reverse.bypass_isPath]
  · intro i
    fin_cases i
    exacts [fun v hv => hp v (s₀ v hv), fun v hv => hp v (s₁ v hv), fun v hv => hqX v (s₂ v hv)]
  · have h01 : ∀ v ∈ (p.takeUntil c hc).reverse.support, v ∈ (p.dropUntil c hc).support → v = c :=
      fun v hv => hdis v (by simpa using hv)
    intro i j hij
    fin_cases i <;> fin_cases j
    exacts [absurd rfl hij, h01, fun v hv hv' => hqp v (s₂ v hv') (s₀ v hv),
      fun v hv hv' => h01 v hv' hv, absurd rfl hij, fun v hv hv' => hqp v (s₂ v hv') (s₁ v hv),
      fun v hv hv' => hqp v (s₂ v hv) (s₀ v hv'), fun v hv hv' => hqp v (s₂ v hv) (s₁ v hv'),
      absurd rfl hij]

-- A model of `K₃,₃` gives a subdivision, whose branch vertices are the centres of tripods.
private theorem K33.subdivision (h : K33 G S) : HasK33Subdivision G := by
  obtain ⟨X, h⟩ := h
  have ht : ∀ i j : Fin 3, ∃ a ∈ X (false, i), ∃ b ∈ X (true, j), G.Adj a b := fun i j =>
    h.touch (false, i) (true, j) (by simp)
  choose a ha b hb hab using ht
  choose α hα p hp hpX hpd using fun i => (h.conn (false, i)).tripod (ha i)
  choose β hβ q hq hqX hqd using fun j => (h.conn (true, j)).tripod fun i => hb i j
  have hAB : ∀ i j v, v ∈ X (false, i) → v ∉ X (true, j) := fun i j => h.disj _ _ (by simp)
  have hAA : ∀ i j v, v ∈ X (false, i) → v ∈ X (false, j) → i = j := fun i j v hv hv' => by
    by_contra hne
    exact h.disj _ _ (by simp [hne]) v hv hv'
  have hBB : ∀ i j v, v ∈ X (true, i) → v ∈ X (true, j) → i = j := fun i j v hv hv' => by
    by_contra hne
    exact h.disj _ _ (by simp [hne]) v hv hv'
  have hs : ∀ i j v, v ∈ ((p i j).append (.cons (hab i j) (q j i).reverse)).support →
      v ∈ (p i j).support ∨ v ∈ (q j i).support := fun i j v hv => by
    rw [Walk.mem_support_append_iff, Walk.support_cons, List.mem_cons, Walk.support_reverse,
      List.mem_reverse] at hv
    rcases hv with hv | rfl | hv
    exacts [.inl hv, .inl (p i j).end_mem_support, .inr hv]
  refine ⟨α, β, fun i j => (p i j).append (.cons (hab i j) (q j i).reverse), ?_, fun i j => ?_, ?_⟩
  · rintro (i | i) (j | j) hij
    · exact congrArg _ (hAA i j _ (hα i) ((show α i = α j from hij) ▸ hα j))
    · exact absurd ((show α i = β j from hij) ▸ hβ j) (hAB i j _ (hα i))
    · exact absurd ((show β i = α j from hij) ▸ hβ i) (hAB j i _ (hα j))
    · exact congrArg _ (hBB i j _ (hβ i) ((show β i = β j from hij) ▸ hβ j))
  · refine (Walk.isPath_append _ _).mpr
      ⟨hp i j, by simpa using (hq j i).reverse, fun v hv hv' => ?_⟩
    rw [Walk.support_cons, List.tail_cons, Walk.support_reverse, List.mem_reverse] at hv'
    exact hAB i j v (hpX i j v hv) (hqX j i v hv')
  · intro i j k l hne v hv hv'
    rcases hs i j v hv with h₁ | h₁ <;> rcases hs k l v hv' with h₂ | h₂
    · have hik := hAA i k v (hpX i j v h₁) (hpX k l v h₂)
      subst hik
      exact .inl (hpd i j l (fun e => hne (by rw [e])) v h₁ h₂)
    · exact absurd (hqX l k v h₂) (hAB i l v (hpX i j v h₁))
    · exact absurd (hqX j i v h₁) (hAB k j v (hpX k l v h₂))
    · have hjl := hBB j l v (hqX j i v h₁) (hqX l k v h₂)
      subst hjl
      exact .inr (hqd j i k (fun e => hne (by rw [e])) v h₁ h₂)

end Subdivision

section Programs

open MetaMathlibExt BitstringEncoding ComplexityTheory Cslib.Complexity.PolynomialEncoding

private abbrev Edges := List (ℕ × ℕ)

-- Two numbers are joined by a listed pair, in either order.
private def join (E : Edges) (a b : ℕ) : Bool := decide ((a, b) ∈ E) || decide ((b, a) ∈ E)

@[local fun_prop]
private theorem poly_join {α : Type} [BitstringEncoding α] {E : α → Edges} {a b : α → ℕ}
    (hE : PolyRaw E) (ha : PolyRaw a) (hb : PolyRaw b) : PolyRaw fun x => join (E x) (a x)
    (b x) := by
  unfold join
  fun_prop

-- The certificate: edges `H`, pairs `(vertex, index)`, pairs `(attachment vertex, index)`, small
-- pieces `(index, five vertices)`, parities `(index, a, b, c)`.
private abbrev Cert := Edges × List (ℕ × ℕ) × List (ℕ × ℕ) × List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) ×
  List (ℕ × ℕ × ℕ × ℕ)

-- The equation of a parity certificate for the edges `ab` and `cd` of the piece `j`.
private def parity (R : List (ℕ × ℕ × ℕ × ℕ)) (j a b c d : ℕ) : Bool :=
  decide ((((decide ((j, a, b, c) ∈ R)) ^^ (decide ((j, a, b, d) ∈ R))) ^^
    ((decide ((j, c, d, a) ∈ R)) ^^ (decide ((j, c, d, b) ∈ R)))) =
    (((decide (c < a)) ^^ (decide (d < a))) ^^ ((decide (c < b)) ^^ (decide (d < b)))))

@[local fun_prop]
private theorem poly_xor {α : Type} [BitstringEncoding α] {p q : α → Bool} (hp : PolyRaw p)
    (hq : PolyRaw q) : PolyRaw fun x => p x ^^ q x := PolyRaw.boolOp xor hp hq

@[local fun_prop]
private theorem poly_parity {α : Type} [BitstringEncoding α] {R : α → List (ℕ × ℕ × ℕ × ℕ)}
    {j a b c d : α → ℕ} (hR : PolyRaw R) (hj : PolyRaw j) (ha : PolyRaw a) (hb : PolyRaw b)
    (hc : PolyRaw c) (hd : PolyRaw d) :
    PolyRaw fun x => parity (R x) (j x) (a x) (b x) (c x) (d x) := by
  unfold parity
  fun_prop

end Programs

section Checker

/-! ### The checker -/

attribute [local fun_prop] poly_join poly_xor poly_parity

-- The bit of a Boolean.
private def bv (b : Bool) : ZMod 2 := cond b 1 0

private theorem parity_iff {R : List (ℕ × ℕ × ℕ × ℕ)} {j a b c d : ℕ} : parity R j a b c d = true ↔
    bv (decide ((j, a, b, c) ∈ R)) + bv (decide ((j, a, b, d) ∈ R)) +
      (bv (decide ((j, c, d, a) ∈ R)) + bv (decide ((j, c, d, b) ∈ R))) =
    bv (decide (c < a)) + bv (decide (d < a)) + (bv (decide (c < b)) + bv (decide (d < b))) := by
  have key : ∀ p q r s p' q' r' s' : Bool,
      decide (((p ^^ q) ^^ (r ^^ s)) = ((p' ^^ q') ^^ (r' ^^ s'))) = true ↔
        bv p + bv q + (bv r + bv s) = bv p' + bv q' + (bv r' + bv s') := by decide
  exact key _ _ _ _ _ _ _ _

-- The graph of a list of pairs.
private def gr (E : Edges) : SimpleGraph ℕ := SimpleGraph.fromRel fun a b => (a, b) ∈ E

private theorem gr_adj {E : Edges} {a b : ℕ} : (gr E).Adj a b ↔ a ≠ b ∧ ((a, b) ∈ E ∨ (b, a) ∈ E) :=
  SimpleGraph.fromRel_adj _ _ _

private theorem join_iff {E : Edges} {a b : ℕ} : join E a b = true ↔ (a, b) ∈ E ∨ (b, a) ∈ E := by
  simp [join]

-- The certificate names five vertices that contain the piece `j`; `M` lists the pairs
-- `(vertex, index)` of all pieces.
private def small (F : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ)) (M : Edges) (j : ℕ) : Bool :=
  F.any fun f => decide (f.1 = j) && M.all fun y => !decide (y.2 = j) || (decide (y.1 = f.2.1) ||
    decide (y.1 = f.2.2.1) || decide (y.1 = f.2.2.2.1) || decide (y.1 = f.2.2.2.2.1) ||
    decide (y.1 = f.2.2.2.2.2))

-- All equations of the parity certificate of the piece `j` hold.
private def good (R : List (ℕ × ℕ × ℕ × ℕ)) (H M : Edges) (j : ℕ) : Bool :=
  H.all fun e => H.all fun f => !(decide ((e.1, j) ∈ M) && decide ((e.2, j) ∈ M) &&
    decide ((f.1, j) ∈ M) && decide ((f.2, j) ∈ M) && !decide (e.1 = f.1) && !decide (e.1 = f.2) &&
    !decide (e.2 = f.1) && !decide (e.2 = f.2)) || parity R j e.1 e.2 f.1 f.2

-- The five checks: `H` contains `G` and every endpoint has an index; edges enter a piece at its
-- attachment vertices; attachment vertices are adjacent; there are at most two of them; every piece
-- is small or has a parity certificate.
private def check (E : Edges) (c : Cert) : Bool :=
  (E.all fun e => join c.1 e.1 e.2 && (c.2.1.any fun x => decide (x.1 = e.1)) &&
    c.2.1.any fun x => decide (x.1 = e.2)) &&
  (c.2.1.all fun x => c.2.1.all fun y => !(decide (x.2 < y.2) && join c.1 x.1 y.1) ||
    decide ((x.1, y.2) ∈ c.2.2.1)) &&
  (c.2.2.1.all fun x => c.2.2.1.all fun y => !decide (x.2 = y.2) || decide (x.1 = y.1) ||
    join c.1 x.1 y.1) &&
  (c.2.2.1.all fun x => c.2.2.1.all fun y => c.2.2.1.all fun z => !decide (x.2 = y.2) ||
    !decide (y.2 = z.2) || decide (x.1 = y.1) || decide (x.1 = z.1) || decide (y.1 = z.1)) &&
  (c.2.1 ++ c.2.2.1).all fun x => small c.2.2.2.1 (c.2.1 ++ c.2.2.1) x.2 ||
    good c.2.2.2.2 c.1 (c.2.1 ++ c.2.2.1) x.2

open MetaMathlibExt BitstringEncoding Cslib.Complexity.PolynomialEncoding

private theorem poly_check {α : Type} [BitstringEncoding α] {E : α → Edges} {c : α → Cert}
    (hE : PolyRaw E) (hc : PolyRaw c) : PolyRaw fun x => check (E x) (c x) := by
  have hsmall : PolyRaw fun q : α × ℕ × ℕ =>
      small (c q.1).2.2.2.1 ((c q.1).2.1 ++ (c q.1).2.2.1) q.2.2 := by
    unfold small
    fun_prop
  have hgood : PolyRaw fun q : α × ℕ × ℕ =>
      good (c q.1).2.2.2.2 (c q.1).1 ((c q.1).2.1 ++ (c q.1).2.2.1) q.2.2 := by
    unfold good
    fun_prop
  unfold check
  refine .and_comp (.and_comp (.and_comp (.and_comp ?_ ?_) ?_) ?_)
    (.all_comp (by fun_prop) (.or_comp hsmall hgood))
  all_goals fun_prop

/-! ### Soundness of the checker -/

private theorem not_K33_of_small {F : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ)} {M : Edges} {j : ℕ}
    (h : small F M j = true) (G : SimpleGraph ℕ) : ¬ K33 G {a | (a, j) ∈ M} := by
  simp only [small, List.any_eq_true, List.all_eq_true, Bool.and_eq_true, Bool.or_eq_true,
    Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not] at h
  obtain ⟨⟨i, a, b, c, d, e⟩, -, -, h⟩ := h
  have hsub : {x | (x, j) ∈ M} ⊆ ({a, b, c, d, e} : Set ℕ) := fun x hx => by
    have := (h _ hx).resolve_left fun h => h rfl
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    tauto
  intro hK
  have h₁ := (hK.mono hsub fun _ _ _ _ h => h).six_le (by simp)
  have h₂ := Set.ncard_insert_le a {b, c, d, e}
  have h₃ := Set.ncard_insert_le b {c, d, e}
  have h₄ := Set.ncard_insert_le c {d, e}
  have h₅ := Set.ncard_insert_le d {e}
  rw [Set.ncard_singleton] at h₅
  omega

private theorem not_K33_of_good {R : List (ℕ × ℕ × ℕ × ℕ)} {H M : Edges} {j : ℕ}
    (h : good R H M j = true) : ¬ K33 (gr H) {a | (a, j) ∈ M} := by
  simp only [good, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq, decide_eq_false_iff_not, Bool.and_eq_false_iff, parity_iff,
    Bool.not_eq_false', Prod.forall] at h
  refine HT.not_K33 ⟨fun u v => bv (decide (u < v)), fun a b c => if (a, b) ∈ H then
    bv (decide ((j, a, b, c) ∈ R)) else bv (decide ((j, b, a, c) ∈ R)), fun u v huv => ?_, ?_⟩
  · rcases lt_or_gt_of_ne huv with h | h <;> simp [bv, h, h.not_gt]
  · intro a ha b hb c hc d hd hac had hbc hbd hab hcd
    have key : ∀ a b c d, (a, b) ∈ H → (c, d) ∈ H → (a, j) ∈ M → (b, j) ∈ M → (c, j) ∈ M →
        (d, j) ∈ M → a ≠ c → a ≠ d → b ≠ c → b ≠ d → _ :=
      fun a b c d h₁ h₂ ma mb mc md e₁ e₂ e₃ e₄ => (h a b h₁ c d h₂).resolve_left (by tauto)
    have ha : (a, j) ∈ M := ha
    have hb : (b, j) ∈ M := hb
    have hc : (c, j) ∈ M := hc
    have hd : (d, j) ∈ M := hd
    have oab : (a, b) ∈ H ∨ ((a, b) ∉ H ∧ (b, a) ∈ H) := by
      have := (gr_adj.mp hab).2
      tauto
    have ocd : (c, d) ∈ H ∨ ((c, d) ∉ H ∧ (d, c) ∈ H) := by
      have := (gr_adj.mp hcd).2
      tauto
    rcases oab with h₁ | ⟨h₁', h₁⟩ <;> rcases ocd with h₂ | ⟨h₂', h₂⟩
    · simp only [h₁, h₂, ite_true]
      exact key a b c d h₁ h₂ ha hb hc hd hac had hbc hbd
    · simp only [h₁, h₂', ite_true, ite_false]
      linear_combination key a b d c h₁ h₂ ha hb hd hc had hac hbd hbc
    · simp only [h₁', h₂, ite_true, ite_false]
      linear_combination key b a c d h₁ h₂ hb ha hc hd hbc hbd hac had
    · simp only [h₁', h₂', ite_false]
      linear_combination key b a d c h₁ h₂ hb ha hd hc hbd hbc had hac

-- Every vertex of a model of `K₃,₃` has a neighbour.
private theorem K33.nonisolated {V : Type*} {G : SimpleGraph V} {S : Set V} (h : K33 G S) :
    K33 G {v | ∃ w, G.Adj v w} := by
  obtain ⟨X, h⟩ := h
  refine ⟨X, fun i v hv => ?_, h.conn, h.disj, h.touch⟩
  obtain ⟨a, ha, b, -, hab⟩ := h.touch i (!i.1, 0) (by simp)
  by_cases hav : a = v
  · exact ⟨b, hav ▸ hab⟩
  · obtain ⟨p, -, hp, q, -, -, hpq⟩ := (h.conn i).cross {v} hv rfl ha hav
    exact ⟨q, (Set.mem_singleton_iff.mp hp) ▸ hpq⟩

-- A list of pairs with an accepted certificate has no `K₃,₃` in its graph.
private theorem check_sound {E : Edges} {c : Cert} (h : check E c = true) :
    ¬ K33 (gr E) Set.univ := by
  obtain ⟨H, T, A, F, R⟩ := c
  simp only [check, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨h₁, h₂⟩, h₃⟩, h₄⟩, h₅⟩ := h
  simp only [List.all_eq_true, List.any_eq_true, Bool.and_eq_true, Bool.or_eq_true,
    Bool.not_eq_true', decide_eq_true_eq, join_iff, ← Bool.not_eq_true] at h₁ h₂ h₃ h₄
  simp only [List.all_eq_true, Bool.or_eq_true] at h₅
  let S : Set ℕ := {p | ∃ j, (p, j) ∈ T}
  have hS : S.Finite := (T.map Prod.fst).finite_toSet.subset fun p ⟨j, hj⟩ =>
    List.mem_map.mpr ⟨_, hj, rfl⟩
  choose! t ht using fun p (hp : p ∈ S) => hp
  have hpiece : ∀ j, piece S t (fun j => {p | (p, j) ∈ A}) j ⊆ {a | (a, j) ∈ T ++ A} := by
    rintro j z (⟨hz, rfl⟩ | hz)
    exacts [List.mem_append.mpr (.inl (ht z hz)), List.mem_append.mpr (.inr hz)]
  have key : ¬ K33 (gr H) S := by
    refine not_K33_of_pieces (t := t) (A := fun j => {p | (p, j) ∈ A}) hS ?_ ?_ ?_ ?_
    · intro p hp q hq hpq hlt
      have := h₂ _ (ht p hp) _ (ht q hq)
      have h := (gr_adj.mp hpq).2
      tauto
    · intro j p hp q hq hpq
      refine gr_adj.mpr ⟨hpq, ?_⟩
      have := h₃ _ hp _ hq
      tauto
    · intro j
      by_cases h : ∃ u v, u ≠ v ∧ (u, j) ∈ A ∧ (v, j) ∈ A
      · obtain ⟨u, v, huv, hu, hv⟩ := h
        refine ⟨u, v, fun z hz => ?_⟩
        have := h₄ _ hz _ hu _ hv
        tauto
      · by_cases h' : ∃ u, (u, j) ∈ A
        · obtain ⟨u, hu⟩ := h'
          exact ⟨u, u, fun z hz => .inl (by_contra fun hne => h ⟨z, u, hne, hz, hu⟩)⟩
        · exact ⟨0, 0, fun z hz => absurd ⟨z, hz⟩ h'⟩
    · intro j hK
      have hK := hK.mono (hpiece j) fun _ _ _ _ h => h
      obtain ⟨z, hz⟩ : ∃ z, (z, j) ∈ T ++ A := by
        obtain ⟨X, h⟩ := hK
        obtain ⟨z, hz⟩ := (h.conn (false, 0)).1
        exact ⟨z, h.sub _ hz⟩
      rcases h₅ _ hz with h | h
      exacts [not_K33_of_small h _ hK, not_K33_of_good h hK]
  intro hK
  refine key (hK.nonisolated.mono ?_ fun a _ b _ hab => ?_)
  · rintro v ⟨w, hvw⟩
    rcases (gr_adj.mp hvw).2 with h | h
    · obtain ⟨x, hx, rfl⟩ := (h₁ _ h).1.2
      exact ⟨x.2, hx⟩
    · obtain ⟨x, hx, rfl⟩ := (h₁ _ h).2
      exact ⟨x.2, hx⟩
  · have h := gr_adj.mp hab
    refine gr_adj.mpr ⟨h.1, ?_⟩
    rcases h.2 with h | h
    · exact (h₁ _ h).1.1
    · exact (h₁ _ h).1.1.symm

end Checker

section Membership

open MetaMathlibExt BitstringEncoding ComplexityTheory Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.PolynomialEncoding.FrameLoop

/-! ### Completeness of the checker -/

-- The tournament of a parity certificate on the natural numbers can be the usual order.
private theorem HT.order {G : SimpleGraph ℕ} {S : Set ℕ} (h : HT G S) :
    ∃ ρ, IsSol G S (fun u v => bv (decide (u < v))) ρ := by
  obtain ⟨ℓ, ρ, h⟩ := h
  have hb : ∀ u v : ℕ, u ≠ v → bv (decide (u < v)) + bv (decide (v < u)) = 1 := fun u v huv => by
    rcases lt_or_gt_of_ne huv with h | h <;> simp [bv, h, h.not_gt]
  -- `δ u v` measures the difference of the tournaments for the pair `u, v`.
  let δ : ℕ → ℕ → ZMod 2 := fun u v => bv (decide (u < v)) * (ℓ u v + 1)
  have hδ : ∀ u v, u ≠ v → δ u v + δ v u = ℓ u v + bv (decide (u < v)) := fun u v huv => by
    have h₁ := h.anti u v huv
    rcases lt_or_gt_of_ne huv with h | h
    · simp [δ, bv, h, h.not_gt]
    · simp only [δ, bv, h, h.not_gt, decide_true, decide_false, Bool.cond_true, Bool.cond_false]
      linear_combination (norm := (ring_nf; reduce_mod_char)) h₁
  refine ⟨fun a b c => ρ a b c + δ a c + δ b c, hb,
    fun a ha b hb' c hc d hd h₁ h₂ h₃ h₄ hab hcd => ?_⟩
  linear_combination (norm := (ring_nf; reduce_mod_char))
    h.eq a ha b hb' c hc d hd h₁ h₂ h₃ h₄ hab hcd + hδ c a h₁.symm + hδ d a h₂.symm +
      hδ c b h₃.symm + hδ d b h₄.symm

private theorem bv_eq_one (z : ZMod 2) : bv (decide (z = 1)) = z := by
  revert z
  decide

-- The endpoints of the listed pairs.
private def verts (E : Edges) : List ℕ := E.map Prod.fst ++ E.map Prod.snd

private theorem length_verts (E : Edges) : (verts E).length = 2 * E.length := by
  simp [verts, two_mul]

private theorem pow_le_four (m : ℕ) {k : ℕ} (h₁ : 1 ≤ k) (h₄ : k ≤ 4) : m ^ k ≤ m ^ 4 := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [Nat.zero_pow (by omega)]
    exact Nat.zero_le _
  · exact Nat.pow_le_pow_right hm h₄

open Classical in
-- A loopless list of pairs without `K₃,₃` in its graph has an accepted certificate, whose entries
-- are endpoints of pairs, zeros and indices below the number of endpoints.
private theorem check_complete {E : Edges} (hloop : ∀ e ∈ E, e.1 ≠ e.2)
    (h : ¬ K33 (gr E) Set.univ) :
    ∃ c, check E c = true ∧ (∀ x ∈ c.1, x.1 ∈ verts E ∧ x.2 ∈ verts E) ∧
      (∀ x ∈ c.2.1, x.1 ∈ verts E ∧ x.2 < (verts E).length) ∧
      (∀ x ∈ c.2.2.1, x.1 ∈ verts E ∧ x.2 < (verts E).length) ∧
      (∀ x ∈ c.2.2.2.1, x.1 < (verts E).length ∧ x.2.1 ∈ 0 :: verts E ∧ x.2.2.1 ∈ 0 :: verts E ∧
        x.2.2.2.1 ∈ 0 :: verts E ∧ x.2.2.2.2.1 ∈ 0 :: verts E ∧ x.2.2.2.2.2 ∈ 0 :: verts E) ∧
      (∀ x ∈ c.2.2.2.2, x.1 < (verts E).length ∧ x.2.1 ∈ verts E ∧ x.2.2.1 ∈ verts E ∧
        x.2.2.2 ∈ verts E) ∧
      c.1.length ≤ (verts E).length ^ 4 ∧ c.2.1.length ≤ (verts E).length ^ 4 ∧
      c.2.2.1.length ≤ (verts E).length ^ 4 ∧ c.2.2.2.1.length ≤ (verts E).length ^ 4 ∧
      c.2.2.2.2.length ≤ (verts E).length ^ 4 := by
  let S : Set ℕ := {v | v ∈ verts E}
  have hS : S.Finite := List.finite_toSet _
  have hn : S.ncard ≤ (verts E).length := by
    have : S = ((verts E).toFinset : Set ℕ) := by
      ext
      simp [S]
    rw [this, Set.ncard_coe_finset]
    exact List.toFinset_card_le _
  obtain ⟨H, hGH, t, A, hF⟩ := exists_flat _ (gr E) S hS rfl
    fun hK => h (hK.mono (Set.subset_univ _) fun _ _ _ _ h => h)
  generalize hv : verts E = vs at hn
  have hSv : ∀ v, v ∈ S ↔ v ∈ vs := fun v => by rw [← hv]; rfl
  have hpS : ∀ j, piece S t A j ⊆ S := fun j => by
    rintro z (hz | hz)
    exacts [hz.1, hF.sub j hz]
  -- Five names for every small piece.
  have hsm : ∀ j, ∃ f : ℕ × ℕ × ℕ × ℕ × ℕ, (f.1 ∈ 0 :: vs ∧ f.2.1 ∈ 0 :: vs ∧ f.2.2.1 ∈ 0 :: vs ∧
      f.2.2.2.1 ∈ 0 :: vs ∧ f.2.2.2.2 ∈ 0 :: vs) ∧ ((piece S t A j).ncard ≤ 5 → ∀ z ∈ piece S t A j,
        z = f.1 ∨ z = f.2.1 ∨ z = f.2.2.1 ∨ z = f.2.2.2.1 ∨ z = f.2.2.2.2) := by
    intro j
    have hf := hS.subset (hpS j)
    let l := hf.toFinset.toList
    have hl : l.length = (piece S t A j).ncard := by
      rw [Finset.length_toList, Set.ncard_eq_toFinset_card _ hf]
    have hlm : ∀ z, z ∈ l ↔ z ∈ piece S t A j := fun z => by simp [l]
    have hg : ∀ i, l.getD i 0 ∈ 0 :: vs := fun i => by
      by_cases hi : i < l.length
      · rw [List.getD_eq_getElem _ _ hi]
        exact List.mem_cons_of_mem _ ((hSv _).mp (hpS j ((hlm _).mp (List.getElem_mem hi))))
      · rw [List.getD_eq_default _ _ (not_lt.mp hi)]
        exact List.mem_cons_self
    refine ⟨(l.getD 0 0, l.getD 1 0, l.getD 2 0, l.getD 3 0, l.getD 4 0),
      ⟨hg 0, hg 1, hg 2, hg 3, hg 4⟩, fun h5 z hz => ?_⟩
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ((hlm z).mpr hz)
    have hi5 : i < 5 := by omega
    rw [← List.getD_eq_getElem _ 0 hi]
    interval_cases i <;> simp
  choose f hfm hf using hsm
  have hso : ∀ j, ∃ ρ, HT H (piece S t A j) →
      IsSol H (piece S t A j) (fun u v => bv (decide (u < v))) ρ := fun j => by
    by_cases h : HT H (piece S t A j)
    · obtain ⟨ρ, hρ⟩ := h.order
      exact ⟨ρ, fun _ => hρ⟩
    · exact ⟨fun _ _ _ => 0, fun h' => absurd h' h⟩
  choose ρ hρ using hso
  let LH : Edges := (vs ×ˢ vs).filter fun e => decide (H.Adj e.1 e.2)
  let LT : Edges := vs.map fun v => (v, t v)
  let LA : Edges := (vs ×ˢ List.range vs.length).filter fun x => decide (x.1 ∈ A x.2)
  let LF : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := (List.range vs.length).map fun j => (j, f j)
  let LR : List (ℕ × ℕ × ℕ × ℕ) :=
    (List.range vs.length ×ˢ vs ×ˢ vs ×ˢ vs).filter
      fun x => decide (ρ x.1 x.2.1 x.2.2.1 x.2.2.2 = 1)
  have mH : ∀ a b, (a, b) ∈ LH ↔ a ∈ vs ∧ b ∈ vs ∧ H.Adj a b := fun a b => by
    simp [LH, List.mem_filter, and_assoc]
  have mT : ∀ a j, (a, j) ∈ LT ↔ a ∈ vs ∧ t a = j := fun a j => by
    simp only [LT, List.mem_map, Prod.mk.injEq]
    exact ⟨by rintro ⟨v, hv, rfl, rfl⟩; exact ⟨hv, rfl⟩, fun h => ⟨a, h.1, rfl, h.2⟩⟩
  have mA : ∀ a j, (a, j) ∈ LA ↔ a ∈ vs ∧ j < vs.length ∧ a ∈ A j := fun a j => by
    simp [LA, List.mem_filter, and_assoc]
  have mR : ∀ j a b c, (j, a, b, c) ∈ LR ↔
      j < vs.length ∧ a ∈ vs ∧ b ∈ vs ∧ c ∈ vs ∧ ρ j a b c = 1 := fun j a b c => by
    simp [LR, List.mem_filter, and_assoc]
  have hjoin : ∀ a b, a ∈ vs → b ∈ vs → H.Adj a b → join LH a b = true := fun a b ha hb hab =>
    join_iff.mpr (.inl ((mH a b).mpr ⟨ha, hb, hab⟩))
  have hjoin' : ∀ a b, join LH a b = true → H.Adj a b := fun a b h => by
    rcases join_iff.mp h with h | h
    exacts [((mH _ _).mp h).2.2, ((mH _ _).mp h).2.2.symm]
  have hM : ∀ a j, (a, j) ∈ LT ++ LA → a ∈ piece S t A j ∧ j < vs.length := fun a j h => by
    rcases List.mem_append.mp h with h | h
    · obtain ⟨h₁, h₂⟩ := (mT a j).mp h
      have haS := (hSv a).mpr h₁
      exact ⟨.inl ⟨haS, h₂⟩, h₂ ▸ (hF.bound a haS).trans_le hn⟩
    · obtain ⟨-, h₂, h₃⟩ := (mA a j).mp h
      exact ⟨.inr h₃, h₂⟩
  refine ⟨(LH, LT, LA, LF, LR), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hE : ∀ a b, (a, b) ∈ E → a ∈ vs ∧ b ∈ vs := fun a b h => by
      rw [← hv]
      exact ⟨List.mem_append.mpr (.inl (List.mem_map.mpr ⟨_, h, rfl⟩)),
        List.mem_append.mpr (.inr (List.mem_map.mpr ⟨_, h, rfl⟩))⟩
    simp only [check, Bool.and_eq_true]
    refine ⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩
    · refine List.all_eq_true.mpr fun ⟨a, b⟩ hab => ?_
      obtain ⟨ha, hb⟩ := hE a b hab
      simp only [Bool.and_eq_true, List.any_eq_true, decide_eq_true_eq]
      exact ⟨⟨hjoin a b ha hb (hGH (gr_adj.mpr ⟨hloop _ hab, .inl hab⟩)),
        (a, t a), (mT a _).mpr ⟨ha, rfl⟩, rfl⟩, (b, t b), (mT b _).mpr ⟨hb, rfl⟩, rfl⟩
    · refine List.all_eq_true.mpr fun ⟨p, i⟩ hp' => List.all_eq_true.mpr fun ⟨q, j⟩ hq' => ?_
      obtain ⟨hp, rfl⟩ := (mT p i).mp hp'
      obtain ⟨hq, rfl⟩ := (mT q j).mp hq'
      by_cases hc : t p < t q ∧ join LH p q = true
      · have := hF.attach p ((hSv p).mpr hp) q ((hSv q).mpr hq) (hjoin' p q hc.2) hc.1
        have := (mA p (t q)).mpr ⟨hp, (hF.bound q ((hSv q).mpr hq)).trans_le hn, this⟩
        simp [this]
      · rw [not_and_or, Bool.not_eq_true] at hc
        rcases hc with hc | hc <;> simp [hc]
    · refine List.all_eq_true.mpr fun ⟨p, i⟩ hp' => List.all_eq_true.mpr fun ⟨q, j⟩ hq' => ?_
      obtain ⟨hp, -, hpA⟩ := (mA p i).mp hp'
      obtain ⟨hq, -, hqA⟩ := (mA q j).mp hq'
      by_cases hij : i = j
      · subst hij
        by_cases hpq : p = q
        · simp [hpq]
        · simp [hjoin p q hp hq (hF.clique i p hpA q hqA hpq)]
      · simp [hij]
    · refine List.all_eq_true.mpr fun ⟨p, i⟩ hp => List.all_eq_true.mpr fun ⟨q, j⟩ hq =>
        List.all_eq_true.mpr fun ⟨r, k⟩ hr => ?_
      have hp := ((mA p i).mp hp).2.2
      have hq := ((mA q j).mp hq).2.2
      have hr := ((mA r k).mp hr).2.2
      by_cases hij : i = j
      · subst hij
        by_cases hik : i = k
        · subst hik
          obtain ⟨u, v, huv⟩ := hF.two i
          have h₁ := huv p hp
          have h₂ := huv q hq
          have h₃ := huv r hr
          have : p = q ∨ p = r ∨ q = r := by grind
          rcases this with h | h | h <;> simp [h]
        · simp [hik]
      · simp [hij]
    · refine List.all_eq_true.mpr fun ⟨p, j⟩ hp => ?_
      have hj := (hM p j hp).2
      rw [Bool.or_eq_true]
      rcases hF.leaf j with h5 | hHT
      · refine .inl (List.any_eq_true.mpr ⟨(j, f j), List.mem_map.mpr
          ⟨j, List.mem_range.mpr hj, rfl⟩, ?_⟩)
        simp only [decide_true, Bool.true_and]
        refine List.all_eq_true.mpr fun ⟨z, k⟩ hz => ?_
        by_cases hkj : k = j
        · subst hkj
          have := hf k h5 z (hM z k hz).1
          simp only [Bool.or_eq_true, decide_eq_true_eq]
          tauto
        · simp [hkj]
      · refine .inr (List.all_eq_true.mpr fun ⟨a, b⟩ hab => List.all_eq_true.mpr
          fun ⟨c, d⟩ hcd => ?_)
        obtain ⟨ha, hb, hab'⟩ := (mH a b).mp hab
        obtain ⟨hc, hd, hcd'⟩ := (mH c d).mp hcd
        by_cases hall : ((a, j) ∈ LT ++ LA ∧ (b, j) ∈ LT ++ LA ∧ (c, j) ∈ LT ++ LA ∧
          (d, j) ∈ LT ++ LA) ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d
        · obtain ⟨⟨pa, pb, pc, pd⟩, e₁, e₂, e₃, e₄⟩ := hall
          have := (hρ j hHT).eq a (hM a j pa).1 b (hM b j pb).1 c (hM c j pc).1 d (hM d j pd).1
            e₁ e₂ e₃ e₄ hab' hcd'
          have hpar : parity LR j a b c d = true := by
            rw [parity_iff]
            simp only [mR, hj, ha, hb, hc, hd, true_and, bv_eq_one]
            exact this
          simp only [hpar, Bool.or_true]
        · simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
            decide_eq_false_iff_not, Bool.not_eq_false', decide_eq_true_eq]
          left
          tauto
  · rintro ⟨a, b⟩ h
    exact ⟨((mH a b).mp h).1, ((mH a b).mp h).2.1⟩
  · rintro ⟨a, j⟩ h
    exact ⟨((mT a j).mp h).1, (hM a j (List.mem_append.mpr (.inl h))).2⟩
  · rintro ⟨a, j⟩ h
    exact ⟨((mA a j).mp h).1, ((mA a j).mp h).2.1⟩
  · intro x hx
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hx
    exact ⟨List.mem_range.mp hj, hfm j⟩
  · rintro ⟨j, a, b, c⟩ h
    have := (mR j a b c).mp h
    exact ⟨this.1, this.2.1, this.2.2.1, this.2.2.2.1⟩
  · refine (List.length_filter_le _ _).trans ?_
    rw [List.length_product, ← pow_two]
    exact pow_le_four _ (by omega) (by omega)
  · simp only [LT, List.length_map]
    exact (pow_one _).symm.le.trans (pow_le_four _ le_rfl (by omega))
  · refine (List.length_filter_le _ _).trans ?_
    rw [List.length_product, List.length_range, ← pow_two]
    exact pow_le_four _ (by omega) (by omega)
  · simp only [LF, List.length_map, List.length_range]
    exact (pow_one _).symm.le.trans (pow_le_four _ le_rfl (by omega))
  · refine (List.length_filter_le _ _).trans ?_
    simp only [List.length_product, List.length_range]
    exact le_of_eq (by ring)

/-! ### The certificate length -/

private theorem length_pair_le {α β : Type} [BitstringEncoding α] [BitstringEncoding β] {x : α × β}
    {m n : ℕ} (h₁ : (bitEncode x.1).length ≤ m) (h₂ : (bitEncode x.2).length ≤ n) :
    (bitEncode x).length ≤ 2 * m + 1 + n := by
  rw [PolyRaw.length_encode_prod]
  omega

private theorem length_list_le {α : Type} [BitstringEncoding α] {l : List α} {m B : ℕ}
    (h₁ : l.length ≤ m) (h₂ : ∀ x ∈ l, (bitEncode x).length ≤ B) :
    (bitEncode l).length ≤ m * (2 * B + 1) :=
  (PolyRaw.length_encode_list_le l B h₂).trans (Nat.mul_le_mul_right _ h₁)

-- Such a certificate has an encoding of polynomial length.
private theorem cert_length {E : Edges} {c : Cert}
    (h₁ : ∀ x ∈ c.1, x.1 ∈ verts E ∧ x.2 ∈ verts E)
    (h₂ : ∀ x ∈ c.2.1, x.1 ∈ verts E ∧ x.2 < (verts E).length)
    (h₃ : ∀ x ∈ c.2.2.1, x.1 ∈ verts E ∧ x.2 < (verts E).length)
    (h₄ : ∀ x ∈ c.2.2.2.1, x.1 < (verts E).length ∧ x.2.1 ∈ 0 :: verts E ∧
      x.2.2.1 ∈ 0 :: verts E ∧ x.2.2.2.1 ∈ 0 :: verts E ∧ x.2.2.2.2.1 ∈ 0 :: verts E ∧
      x.2.2.2.2.2 ∈ 0 :: verts E)
    (h₅ : ∀ x ∈ c.2.2.2.2, x.1 < (verts E).length ∧ x.2.1 ∈ verts E ∧ x.2.2.1 ∈ verts E ∧
      x.2.2.2 ∈ verts E)
    (l₁ : c.1.length ≤ (verts E).length ^ 4) (l₂ : c.2.1.length ≤ (verts E).length ^ 4)
    (l₃ : c.2.2.1.length ≤ (verts E).length ^ 4) (l₄ : c.2.2.2.1.length ≤ (verts E).length ^ 4)
    (l₅ : c.2.2.2.2.length ≤ (verts E).length ^ 4) {L : ℕ} (hL : (bitEncode E).length ≤ L) :
    (bitEncode c).length ≤ 9 * ((2 * L) ^ 4 * (44 * L + 11)) + 4 := by
  have hlen : (verts E).length ≤ 2 * L := by
    rw [length_verts]
    have := PolyRaw.length_le_encode_list E
    omega
  have hvert : ∀ v ∈ verts E, (bitEncode v).length ≤ 2 * L := fun v hv => by
    have key : ∀ e ∈ E, (bitEncode e.1).length ≤ 2 * L ∧ (bitEncode e.2).length ≤ 2 * L :=
      fun e he => by
        have h := (PolyRaw.length_encode_mem_le he).trans hL
        have h' := PolyRaw.length_encode_fst_le e
        have h'' := PolyRaw.length_encode_snd_le e
        omega
    rcases List.mem_append.mp hv with hv | hv <;> obtain ⟨e, he, rfl⟩ := List.mem_map.mp hv
    exacts [(key e he).1, (key e he).2]
  have hvert' : ∀ v ∈ 0 :: verts E, (bitEncode v).length ≤ 2 * L := fun v hv => by
    rcases List.mem_cons.mp hv with rfl | hv
    · simp
    · exact hvert v hv
  have hidx : ∀ j < (verts E).length, (bitEncode j).length ≤ 2 * L := fun j hj => by
    rw [BinaryNatEncoding.length_bitEncode]
    have : j.size ≤ j := Nat.size_le.mpr Nat.lt_two_pow_self
    omega
  have hm : (verts E).length ^ 4 ≤ (2 * L) ^ 4 := Nat.pow_le_pow_left hlen 4
  have hB : ∀ {α : Type} [BitstringEncoding α] {l : List α}, l.length ≤ (verts E).length ^ 4 →
      (∀ x ∈ l, (bitEncode x).length ≤ 22 * L + 5) →
      (bitEncode l).length ≤ (2 * L) ^ 4 * (44 * L + 11) := fun {α} _ {l} hl hx => by
    have := length_list_le (hl.trans hm) hx
    rwa [show 2 * (22 * L + 5) + 1 = 44 * L + 11 by ring] at this
  have b₁ := hB l₁ fun x hx => (length_pair_le (hvert _ (h₁ x hx).1) (hvert _ (h₁ x hx).2)).trans
    (by omega)
  have b₂ := hB l₂ fun x hx => (length_pair_le (hvert _ (h₂ x hx).1) (hidx _ (h₂ x hx).2)).trans
    (by omega)
  have b₃ := hB l₃ fun x hx => (length_pair_le (hvert _ (h₃ x hx).1) (hidx _ (h₃ x hx).2)).trans
    (by omega)
  have b₄ := hB l₄ fun x hx => by
    obtain ⟨p₀, p₁, p₂, p₃, p₄, p₅⟩ := h₄ x hx
    exact (length_pair_le (hidx _ p₀) (length_pair_le (hvert' _ p₁) (length_pair_le (hvert' _ p₂)
      (length_pair_le (hvert' _ p₃) (length_pair_le (hvert' _ p₄) (hvert' _ p₅)))))).trans
      (by omega)
  have b₅ := hB l₅ fun x hx => by
    obtain ⟨p₀, p₁, p₂, p₃⟩ := h₅ x hx
    exact (length_pair_le (hidx _ p₀) (length_pair_le (hvert _ p₁) (length_pair_le (hvert _ p₂)
      (hvert _ p₃)))).trans (by omega)
  refine (length_pair_le b₁ (length_pair_le b₂ (length_pair_le b₃ (length_pair_le b₄ b₅)))).trans ?_
  omega

/-! ### Membership in NP -/

open MetaMathlibExt.Complexity.NPComplete

-- The graph of an instance and the graph of its list of pairs on all natural numbers.
private theorem K33_graph_iff {n K : ℕ} {E : Edges} (h : ∀ e ∈ E, e.1 < n ∧ e.2 < n) :
    HasK33Subdivision (Graph (n, E, K)) ↔ K33 (gr E) Set.univ := by
  have hadj : ∀ a b : Fin n, (Graph (n, E, K)).Adj a b ↔ (gr E).Adj a b := fun a b => by
    rw [gr_adj]
    exact (SimpleGraph.fromRel_adj _ _ _).trans (by simp [Fin.ext_iff])
  constructor
  · intro hs
    refine (K33.of_subdivision hs).lift (fun z : Fin n => {(z : ℕ)}) (fun _ _ => Set.subset_univ _)
      (fun _ _ => conn_singleton _) (fun z _ w _ v hz hw => ?_) fun z _ w _ hzw =>
        ⟨z, rfl, w, rfl, (hadj z w).mp hzw⟩
    exact Fin.ext ((Set.mem_singleton_iff.mp hz).symm.trans (Set.mem_singleton_iff.mp hw))
  · intro hK
    have hlt : ∀ z ∈ {v | ∃ w, (gr E).Adj v w}, z < n := by
      rintro z ⟨w, hzw⟩
      rcases (gr_adj.mp hzw).2 with hE | hE
      exacts [(h _ hE).1, (h _ hE).2]
    refine K33.subdivision (S := Set.univ) (hK.nonisolated.lift (fun z => {w : Fin n | (w : ℕ) = z})
      (fun _ _ => Set.subset_univ _) (fun z hz => ?_) (fun z _ w _ v hz hw => ?_)
      fun z hz w hw hzw => ?_)
    · have : {w : Fin n | (w : ℕ) = z} = {⟨z, hlt z hz⟩} := by
        ext w
        simp [Fin.ext_iff]
      rw [this]
      exact conn_singleton _
    · exact (show (v : ℕ) = z from hz).symm.trans hw
    · exact ⟨⟨z, hlt z hz⟩, rfl, ⟨w, hlt w hw⟩, rfl, (hadj _ _).mpr hzw⟩

-- The verifier: the pairs are loopless edges between vertices, and the certificate is correct.
private def verify (q : PartitionIntoCliquesInstance × Cert) : Bool :=
  (q.1.2.1.all fun e => decide (e.1 < q.1.1) && decide (e.2 < q.1.1) && !decide (e.1 = e.2)) &&
    check q.1.2.1 q.2

private theorem poly_verify : PolyRaw fun q => verify q := by
  unfold verify
  exact .and_comp (by fun_prop) (poly_check (by fun_prop) (by fun_prop))

open Classical in
-- The instances with a loopless edge list whose graph has no subdivision of `K₃,₃` form a problem
-- in NP.
private theorem k33Free_mem_NP : (fun x : List Bool =>
    match bitDecode (α := PartitionIntoCliquesInstance) x with
    | some i => decide ((∀ e ∈ i.2.1, e.1 < i.1 ∧ e.2 < i.1 ∧ e.1 ≠ e.2) ∧
        ¬ HasK33Subdivision (Graph i))
    | none => false) ∈ ComplexityTheory.NP := by
  have cn := polyCanonical_nat
  have dn := polyDecodable_nat
  have cp := polyCanonical_prod cn cn
  have dp := polyDecodable_prod dn dn
  have c4 := polyCanonical_prod cn (polyCanonical_prod cn cp)
  have d4 := polyDecodable_prod dn (polyDecodable_prod dn dp)
  refine mem_NP_of_polyRaw (α := PartitionIntoCliquesInstance) (β := Cert)
    (polyCanonical_prod cn (polyCanonical_prod (polyCanonical_list cp) cn))
    (polyDecodable_prod dn (polyDecodable_prod (polyDecodable_list dp) dn))
    (polyCanonical_prod (polyCanonical_list cp) (polyCanonical_prod (polyCanonical_list cp)
      (polyCanonical_prod (polyCanonical_list cp) (polyCanonical_prod (polyCanonical_list
        (polyCanonical_prod cn (polyCanonical_prod cn c4))) (polyCanonical_list c4)))))
    (polyDecodable_prod (polyDecodable_list dp) (polyDecodable_prod (polyDecodable_list dp)
      (polyDecodable_prod (polyDecodable_list dp) (polyDecodable_prod (polyDecodable_list
        (polyDecodable_prod dn (polyDecodable_prod dn d4))) (polyDecodable_list d4)))))
    (P := fun i => (∀ e ∈ i.2.1, e.1 < i.1 ∧ e.2 < i.1 ∧ e.1 ≠ e.2) ∧
      ¬ HasK33Subdivision (Graph i))
    (fun x => ?_) poly_verify ?_
    (9 * ((2 * Polynomial.X) ^ 4 * (44 * Polynomial.X + 11)) + 4) ?_
  · cases h : bitDecode (α := PartitionIntoCliquesInstance) x <;> simp
  · rintro ⟨n, E, K⟩ c h
    simp only [verify, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, Bool.not_eq_true',
      decide_eq_false_iff_not] at h
    have hE : ∀ e ∈ E, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2 := fun e he =>
      ⟨(h.1 e he).1.1, (h.1 e he).1.2, (h.1 e he).2⟩
    refine ⟨hE, ?_⟩
    rw [K33_graph_iff fun e he => ⟨(hE e he).1, (hE e he).2.1⟩]
    exact check_sound h.2
  · rintro ⟨n, E, K⟩ ⟨hE, hK⟩
    rw [K33_graph_iff fun e he => ⟨(hE e he).1, (hE e he).2.1⟩] at hK
    obtain ⟨c, hc, h₁, h₂, h₃, h₄, h₅, l₁, l₂, l₃, l₄, l₅⟩ :=
      check_complete (fun e he => (hE e he).2.2) hK
    refine ⟨c, ?_, ?_⟩
    · simp only [verify, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, Bool.not_eq_true',
        decide_eq_false_iff_not]
      exact ⟨fun e he => ⟨⟨(hE e he).1, (hE e he).2.1⟩, (hE e he).2.2⟩, hc⟩
    · have hL : (bitEncode E).length ≤ (bitEncode ((n, E, K) : ℕ × Edges × ℕ)).length :=
        (PolyRaw.length_encode_fst_le (E, K)).trans (PolyRaw.length_encode_snd_le (n, E, K))
      simpa using cert_length h₁ h₂ h₃ h₄ h₅ l₁ l₂ l₃ l₄ l₅ hL

end Membership

/-- **PARTITION INTO CLIQUES for K₃,₃-free graphs belongs to NP.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem partitionIntoCliquesK33Free_mem_NP :
    partitionIntoCliquesK33FreeDec ∈ Cslib.Complexity.NP := by
  have h : PartitionIntoCliques.partitionIntoCliquesDec ∈ Cslib.Complexity.NP :=
    PartitionIntoCliquesSparseCertificate.mem_NP_of_edgeCheck (P := fun _ => True)
      (ok := fun _ => true)
      (fun _ => (Cslib.Complexity.PolynomialEncoding.PolyRaw.const true).isPolyTime) (by simp)
      (fun x i hx => by simp [PartitionIntoCliques.partitionIntoCliquesDec, hx])
      fun x hx => by simp [PartitionIntoCliques.partitionIntoCliquesDec, hx]
  refine (congrArg (· ∈ Cslib.Complexity.NP) (funext fun x => ?_)).mpr
    (Cslib.Complexity.and_mem_NP h k33Free_mem_NP)
  cases hx : BitstringEncoding.bitDecode (α := PartitionIntoCliquesInstance) x with
  | none => simp [partitionIntoCliquesK33FreeDec, hx]
  | some i =>
    refine Bool.eq_iff_iff.mpr ?_
    simp only [partitionIntoCliquesK33FreeDec, PartitionIntoCliques.partitionIntoCliquesDec, hx,
      Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨⟨hw, hs⟩, hf⟩
      exact ⟨⟨hw, hf⟩, fun e he => ⟨(hw.1.2 e he).1, (hw.1.2 e he).2.1, (hw.1.2 e he).2.2.1⟩, hs⟩
    · rintro ⟨⟨hw, hf⟩, -, hs⟩
      exact ⟨⟨hw, hs⟩, hf⟩

end MetaMathlibExt.Complexity.NPComplete.PartitionIntoCliquesK33Free
