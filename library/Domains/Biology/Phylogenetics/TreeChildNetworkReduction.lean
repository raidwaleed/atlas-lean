/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Phylogenetics.TreeChildNetworkReduction.Surgery

/-!
# Unique generation up to leaf-preserving isomorphism

For a presentation on $n+1$ leaves with $k+1$ reticulations, the last leaf determines the
decorated predecessor up to isomorphism. The forward insertion induces the bijection on
isomorphism classes for tree-child networks and its restriction to normal networks. The latter
tests the forbidden arc on the smaller network.

Source: [ATLAS, *Unique generation of tree-child and normal networks by leaf and reticulation
insertion* (tree-child and normal generation)][atlasTreeChildGeneration].
-/

@[expose] public section

namespace Domains.Biology.Phylogenetics.TreeChildNetworkReduction

open WantedExt.Biology.TreeChildNetworkGrowthWanted
open Domains.Biology.Phylogenetics.TreeChildNetworkGeneration Relation

variable {V : Type*} [Fintype V]

namespace Move

/-- **Renaming an insertion description.**
Write a move as $K(\mathbf v;t)$ with type $K\in\{L,S,P\}$,
vertex tuple $\mathbf v=(v_1,\ldots,v_m)$ and rotation flag $t$ (absent for $L$). Renaming by a
bijection $e$ is $e_*K(\mathbf v;t)=K((e(v_1),\ldots,e(v_m));t)$: it changes neither the
constructor nor the flag.

Source: [ATLAS, *Unique generation of tree-child and normal networks by leaf and reticulation
insertion* (Theorem (tree-child networks))][atlasTreeChildGeneration]. -/
def map {U : Type*} (e : V ≃ U) : Move V → Move U
  | .fork u a w => .fork (e u) (e a) (e w)
  | .one u a p q r t => .one (e u) (e a) (e p) (e q) (e r) t
  | .pair u a v b p q r t => .pair (e u) (e a) (e v) (e b) (e p) (e q) (e r) t

omit [Fintype V] in
private theorem del_map {U : Type*} (e : V ≃ U) {f z : V} {s : Move V} :
    e z ∈ (s.map e).deleted (e f) ↔ z ∈ s.deleted f := by cases s <;> simp [map, deleted]

omit [Fintype V] in
private theorem sites_map {U : Type*} (e : V ≃ U) {x y : V} {s : Move V} :
    (e x, e y) ∈ (s.map e).sites ↔ (x, y) ∈ s.sites := by cases s <;> simp [map, sites]

omit [Fintype V] in
private theorem arcs_map {U : Type*} (e : V ≃ U) {x y f : V} {s : Move V} :
    (e x, e y) ∈ (s.map e).arcs (e f) ↔ (x, y) ∈ s.arcs f := by
  cases s with
  | fork => simp [map, arcs]
  | one _ _ _ _ _ t => cases t <;> simp [map, arcs]
  | pair _ _ _ _ _ _ _ t => cases t <;> simp [map, arcs]

omit [Fintype V] in
open Classical in
private theorem perm_map {U : Type*} (e : V ≃ U) (x : V) (s : Move V) :
    (s.map e).perm (e x) = e (s.perm x) := by
  have swaps (a b z : V) : Equiv.swap (e a) (e b) (e z) = e (Equiv.swap a b z) := by
    by_cases ha : z = a <;> by_cases hb : z = b <;> simp [Equiv.swap_apply_def, ha, hb]
  cases s <;> simp [map, perm, swaps]

omit [Fintype V] in
private theorem distinct_map {U : Type*} (e : V ≃ U) {s : Move V} {f : V} (h : s.Distinct f) :
    (s.map e).Distinct (e f) := by cases s <;> simpa [Distinct, map] using h

omit [Fintype V] in
private theorem matches_map {U : Type*} {G : Digraph V} {H : Digraph U} (e : V ≃ U)
    (he : ∀ x y, G.Adj x y ↔ H.Adj (e x) (e y)) {s : Move V} {f : V} (hm : s.Matches G f) :
    (s.map e).Matches H (e f) := by
  refine ⟨distinct_map e hm.1, ?_⟩
  intro x y hs
  obtain ⟨x, rfl⟩ := e.surjective x
  obtain ⟨y, rfl⟩ := e.surjective y
  rw [← he, arcs_map]
  apply hm.2
  rcases hs with h | h | ⟨z, h⟩
  · exact .inl ((del_map (f := f) (z := x) (s := s) e).mp h)
  · exact .inr (.inl ((del_map (f := f) (z := y) (s := s) e).mp h))
  · obtain ⟨z, rfl⟩ := e.surjective z
    exact .inr (.inr ⟨z, (sites_map (x := z) (y := y) (s := s) e).mp h⟩)

omit [Fintype V] in
private theorem Same.data {s t : Move V} {f : V} (hd : s.Distinct f) (h : s.Same t) :
    s.deleted f = t.deleted f ∧ s.sites = t.sites ∧ s.arcs f = t.arcs f ∧ s.perm = t.perm := by
  rcases h with rfl | ⟨u, a, v, b, p, q, r, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl, rfl⟩
  simp [Distinct] at hd
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext; simp [deleted]; tauto
  · ext; simp [sites]; tauto
  · ext; simp [arcs]; tauto
  · ext; simp [perm, Equiv.swap_apply_def]; grind

private def Correspond {U : Type*} (e : V ≃ U) (f : V) (s : Move V) (t : Move U)
    (M : Digraph {z // z ∉ s.deleted f}) (P : Digraph {z // z ∉ t.deleted (e f)}) : Prop :=
  (s.map e).Same t ∧ ∃ d : {z // z ∉ s.deleted f} ≃ {z // z ∉ t.deleted (e f)},
    (∀ x, (d x).val = e x.val) ∧ ∀ x y, M.Adj x y ↔ P.Adj (d x) (d y)

omit [Fintype V] in
private theorem correspond_reductions {U : Type*} [Finite U] {G : Digraph V} {H : Digraph U}
    {f : V} {s : Move V} {t : Move U} (e : V ≃ U) (he : ∀ x y, G.Adj x y ↔ H.Adj (e x) (e y))
    (hs : s.Matches G f) (ht : t.Matches H (e f)) :
    Correspond e f s t (s.reduce G f) (t.reduce H (e f)) := by
  have same := same_of_matches (matches_map e he hs) ht
  obtain ⟨hD, _, _, hπ⟩ := Same.data (distinct_map e hs.1) same
  let d := e.subtypeEquiv (p := fun x => x ∉ s.deleted f) (q := fun x => x ∉ t.deleted (e f))
    (fun x => by rw [←hD]; exact (del_map (f := f) (z := x) (s := s) e).symm.not)
  refine ⟨same, d, fun _ => rfl, ?_⟩
  intro x y
  change G.Adj x.val (s.perm y.val) ↔ H.Adj (e x.val) (t.perm (e y.val))
  rw [←hπ, perm_map, he]

omit [Fintype V] in
private theorem correspondence_iff {U : Type*} [Finite U] {f : V} {s : Move V} {t : Move U}
    {e : V ≃ U} {M : Digraph {z // z ∉ s.deleted f}} {P : Digraph {z // z ∉ t.deleted (e f)}}
    (hd : s.Distinct f) (hd' : t.Distinct (e f)) (hs : s.TreeSites f M) (ht : t.TreeSites (e f) P) :
    Correspond e f s t M P ↔ ∀ x y, (s.expand f M).Adj x y ↔
      (t.expand (e f) P).Adj (e x) (e y) := by
  constructor
  · rintro ⟨same, d, hval, hrel⟩ x y
    obtain ⟨hD, hS, hA, _⟩ := Same.data (distinct_map e hd) same
    have hdel (x : V) : x ∉ s.deleted f ↔ e x ∉ t.deleted (e f) := by
      rw [←hD]; exact (del_map (f := f) (z := x) (s := s) e).symm.not
    have hedge : (x, y) ∉ s.sites ↔ (e x, e y) ∉ t.sites := by
      rw [←hS]; exact (sites_map (x := x) (y := y) (s := s) e).symm.not
    change ((x, y) ∈ s.arcs f ∨ _) ↔ ((e x, e y) ∈ t.arcs (e f) ∨ _)
    rw [←hA, arcs_map]
    apply or_congr_right
    constructor
    · rintro ⟨hx, hy, hxy, hsite⟩
      have dx : d ⟨x, hx⟩ = ⟨e x, (hdel x).mp hx⟩ := Subtype.ext (hval _)
      have dy : d ⟨y, hy⟩ = ⟨e y, (hdel y).mp hy⟩ := Subtype.ext (hval _)
      exact ⟨_, _, dx ▸ dy ▸ (hrel _ _).mp hxy, hedge.mp hsite⟩
    · rintro ⟨hx, hy, hxy, hsite⟩
      have dx : d ⟨x, (hdel x).mpr hx⟩ = ⟨e x, hx⟩ := Subtype.ext (hval _)
      have dy : d ⟨y, (hdel y).mpr hy⟩ = ⟨e y, hy⟩ := Subtype.ext (hval _)
      exact ⟨_, _, (hrel _ _).mpr (dx.symm ▸ dy.symm ▸ hxy), hedge.mpr hsite⟩
  · intro he
    have h := correspond_reductions e he (matches_expand hd hs) (matches_expand hd' ht)
    rwa [reduce_expand hd hs, reduce_expand hd' ht] at h

end Move

/-- **Names for a target presentation.**
Put $m=2((n+1)+(k+1))-1$. The vertex names form the disjoint
union $V_{n,k}=\{\rho\}\sqcup\{i\in\mathbb N:i<m\}$, with one planted root and $m$ numbered
nonroot vertices.

Source: [ATLAS, *Unique generation of tree-child and normal networks by leaf and reticulation
insertion* (Theorem (tree-child networks))][atlasTreeChildGeneration]. -/
abbrev Names (n k : ℕ) := Option (Fin (2 * ((n + 1) + (k + 1)) - 1))

/-- **Decorated smaller graph.** For the target vertex names $V=V_{n,k}$, a description is
a triple $d=(\ell,s,M)$ with $\ell:[n+1]\hookrightarrow V$, $s\in\mathcal M(V)$, and
$E(M)\subseteq W\times W$ for $W=V\setminus D_{\ell(n+1)}(s)$. The last label names the new
leaf. Admissibility, not this record, imposes the network conditions on $M$.

Source: [ATLAS, *Unique generation of tree-child and normal networks by leaf and reticulation
insertion* (Theorem (tree-child networks))][atlasTreeChildGeneration]. -/
structure Description (n k : ℕ) where
  /-- **Target leaf names.** The labelling is an embedding $\ell:[n+1]\hookrightarrow V$.

Source: [ATLAS, *Unique generation of tree-child and normal networks by leaf and reticulation
insertion* (Operations)][atlasTreeChildGeneration]. -/
  labels : Fin (n + 1) ↪ Names n k
  /-- **Insertion choice.** The local datum is $s=L,S$, or $P$ with its specified endpoints and
rotation.

Source: [ATLAS, *Unique generation of tree-child and normal networks by leaf and reticulation
insertion* (Operations)][atlasTreeChildGeneration]. -/
  move : Move (Names n k)
  /-- **Retained adjacency.** The smaller digraph has vertex set $V\setminus D_s$.

Source: [ATLAS, *Unique generation of tree-child and normal networks by leaf and reticulation
insertion* (Operations)][atlasTreeChildGeneration]. -/
  graph : Digraph {v // v ∉ move.deleted (labels (Fin.last n))}

namespace Description

/-- **Choice of input class.** For $d=(\ell,s,M)$ with planted root $\rho$ and target
reticulation count $k+1$, the two modes are defined by
$A_0(d)\iff T_{\rho,k}(d)$ and $A_1(d)\iff N_{\rho,k}(d)$.
Here $T$ is tree-child input admissibility and $N$ is normal input admissibility, both tested
on the smaller graph and its selected move.

Source: [ATLAS, *Unique generation of tree-child and normal networks by leaf and reticulation
insertion* (Theorem (tree-child networks))][atlasTreeChildGeneration]. -/
def Allowed {n k : ℕ} (d : Description n k) (normal : Bool) : Prop :=
  if normal then d.move.NormalInput none d.labels k d.graph else d.move.TreeInput none d.labels k
    d.graph

/-- **Root- and label-preserving isomorphism of decorated graphs.**
For $d=(\ell,s,M)$ and $d'=(\ell',s',M')$, let $W,W'$ be the
retained vertex sets. The defining condition is
$d\cong d'\iff\exists e:V\simeq V,\ e(\rho)=\rho\land e\circ\ell=\ell'
\land e_*s\sim s'\land\exists h:W\simeq W',\ h=e|_W\land
(\forall x,y\in W,\ M(x,y)\iff M'(h(x),h(y)))$.
The move relation $\sim$ allows swapping the sites only for an unrotated pair.

Source: [ATLAS, *Unique generation of tree-child and normal networks by leaf and reticulation
insertion* (Theorem (tree-child networks))][atlasTreeChildGeneration]. -/
def Iso {n k : ℕ} (d t : Description n k) : Prop :=
  ∃ e : Equiv.Perm (Names n k), e none = none ∧ (∀ i, e (d.labels i) = t.labels i) ∧
    (d.move.map e).Same t.move ∧
    ∃ h : {v // v ∉ d.move.deleted (d.labels (Fin.last n))} ≃ {v // v ∉ t.move.deleted (t.labels
      (Fin.last n))},
      (∀ x, (h x).val = e x.val) ∧ ∀ x y, d.graph.Adj x y ↔ t.graph.Adj (h x) (h y)

private theorem tree {n k : ℕ} {d : Description n k} {normal : Bool} (h : d.Allowed normal) :
    d.move.TreeInput none d.labels k d.graph := by cases normal <;> first | exact h | exact h.1

/-- **Tree-child closure of labelled generation.** The expanded adjacency relation of every
admissible description presents $n+1$ labelled leaves and $k+1$ reticulations, at the planted
root with all specified labels.

Source: [ATLAS, *Unique generation of tree-child and normal networks by leaf and reticulation
insertion* (Theorem (tree-child networks))][atlasTreeChildGeneration]. -/
theorem generated_presents {n k : ℕ} {normal : Bool} (d :
    {v : Description n k // v.Allowed normal}) :
    Presents (d.val.move.expand (d.val.labels (Fin.last n)) d.val.graph) none d.val.labels
      (k + 1) :=
  Move.target_of_input (tree d.property)

/-- **Labelled forward insertion.** An admissible description $(\ell,s,M)$ is sent to the
presentation with arcs $(E(M)\setminus S_s)\cup A_s$, root $\rho$ and labels $\ell$.

Source: [ATLAS, *Unique generation of tree-child and normal networks by leaf and reticulation
insertion* (Theorem (tree-child networks))][atlasTreeChildGeneration]. -/
def generate {n k : ℕ} {normal : Bool} (d : {v : Description n k // v.Allowed normal}) :
    LeafLabelledPresentation (n + 1) (k + 1) := by
  let v := d.val
  let G := v.move.expand (v.labels (Fin.last n)) v.graph
  obtain ⟨hc, h₀, h₁, hr, ht, htc, hk, hl⟩ := generated_presents d
  exact ⟨(G, v.labels), ⟨hc, h₀, h₁, hr, ht, htc⟩, hk, hl⟩

/-- **Normal closure of labelled generation.** Distinct parents in the expanded presentation of
any admissible normal input are incomparable.

Source: [ATLAS, *Unique generation of tree-child and normal networks by leaf and reticulation
insertion* (Theorem (normal networks))][atlasTreeChildGeneration]. -/
theorem generated_normal {n k : ℕ} (d : {v : Description n k // v.Allowed true}) :
    Separated (generate d).val.1 := by
  obtain ⟨h, sep, guard⟩ := (show d.val.move.NormalInput none d.val.labels k d.val.graph from
    d.property)
  obtain ⟨hd, ht, _, _, _, _, hm⟩ := h
  exact (Move.normal_expand_iff hd ht hm.1).mpr ⟨sep, guard⟩

/-- **Labelled forward insertion on normal networks.**
For an admissible normal input $d$, let $F(d)$ be its
tree-child expansion. The map into the normal subtype is
$F_{\rm N}(d)=(F(d),h_d)$, where $h_d$ proves $\operatorname{Sep}(F(d))$, the incomparability
of the parents of each reticulation. The underlying arcs are exactly $(E(M)\setminus S_s)\cup A_s$.

Source: [ATLAS, *Unique generation of tree-child and normal networks by leaf and reticulation
insertion* (Theorem (normal networks))][atlasTreeChildGeneration]. -/
def generateNormal {n k : ℕ} (d : {v : Description n k // v.Allowed true}) :
    {N : LeafLabelledPresentation (n + 1) (k + 1) // Separated N.val.1} :=
  ⟨generate d, generated_normal d⟩

private theorem realize {n k : ℕ} (N : LeafLabelledPresentation (n + 1) (k + 1)) (normal : Bool)
    (hn : normal = true → Separated N.val.1) : ∃ d : {v : Description n k // v.Allowed normal},
      generate d = N := by
  obtain ⟨s, hs⟩ := exists_matching_move N
  let f := N.val.2 (Fin.last n)
  let M := s.reduce N.val.1 f
  let d : Description n k := ⟨N.val.2, s, M⟩
  have h := Move.input_of_match (presents_canonical N) hs
  have eqH := Move.expand_reduce hs
  have hd : d.Allowed normal := by
    cases normal with
    | false => exact h
    | true =>
      obtain ⟨ds, site, _, _, _, _, hp⟩ := h
      refine ⟨Move.input_of_match (presents_canonical N) hs, ?_⟩
      apply (Move.normal_expand_iff ds site hp.1).mp
      rw [eqH]
      exact hn rfl
  exact ⟨⟨d, hd⟩, Subtype.ext (Prod.ext eqH rfl)⟩

private theorem iso_transfer {U W : Type*} [Finite W] {e : U ≃ W} {f : U} {g : W}
    (hef : e f = g) {s : Move U} {t : Move W}
    {M : Digraph {z // z ∉ s.deleted f}} {P : Digraph {z // z ∉ t.deleted g}}
    (hd : s.Distinct f) (hd' : t.Distinct g) (hs : s.TreeSites f M) (ht : t.TreeSites g P) :
    ((s.map e).Same t ∧ ∃ d : {z // z ∉ s.deleted f} ≃ {z // z ∉ t.deleted g},
      (∀ x, (d x).val = e x.val) ∧ ∀ x y, M.Adj x y ↔ P.Adj (d x) (d y)) ↔
      ∀ x y, (s.expand f M).Adj x y ↔ (t.expand g P).Adj (e x) (e y) := by
  subst g
  exact Move.correspondence_iff (e := e) hd hd' hs ht

private theorem iso_iff {n k : ℕ} {normal : Bool} {d t :
    {v : Description n k // v.Allowed normal}} :
    d.val.Iso t.val ↔ LeafLabelledIso (n + 1) (k + 1) (generate d) (generate t) := by
  have h := tree d.property
  have h' := tree t.property
  constructor
  · rintro ⟨e, hr, hl, he⟩
    exact ⟨e, hr, hl, (iso_transfer (e := e) (hl (Fin.last n)) h.1 h'.1 h.2.1 h'.2.1).mp he⟩
  · rintro ⟨e, hr, hl, he⟩
    exact ⟨e, hr, hl, (iso_transfer (e := e) (hl (Fin.last n)) h.1 h'.1 h.2.1 h'.2.1).mpr he⟩

end Description

private theorem induced_bijection {A B : Type*} {R : A → A → Prop} {S : B → B → Prop}
    (F : A → B) (onto : Function.Surjective F) (h : ∀ x y, R x y ↔ S (F x) (F y))
    (hr : ∀ b, S b b) : ∃ e : Quot R ≃ Quot S, ∀ a, e (Quot.mk R a) = Quot.mk S (F a) := by
  choose g hg using onto
  let φ : Quot R → Quot S := Quot.map F (fun {a b} hab => (h a b).mp hab)
  let ψ : Quot S → Quot R := Quot.map g (fun {a b} hab =>
    (h (g a) (g b)).mpr (by simpa only [hg] using hab))
  refine ⟨⟨φ, ψ, ?_, ?_⟩, fun _ => rfl⟩
  · intro z
    induction z using Quot.inductionOn with
    | h a => exact Quot.sound ((h (g (F a)) a).mpr (by rw [hg]; exact hr _))
  · intro z
    induction z using Quot.inductionOn with
    | h b => exact congrArg (Quot.mk S) (hg b)

private theorem iso_self {n k : ℕ} (N : LeafLabelledPresentation n k) : LeafLabelledIso n k N N :=
  ⟨Equiv.refl _, rfl, fun _ => rfl, fun _ _ => Iff.rfl⟩

/-- **Unique generation of tree-child networks.** Forward generation bijects admissible
descriptions modulo root- and label-preserving isomorphism with $\mathrm{TCN}_{k+1}(n+1)$. A
fork uses a tree edge of a member of $\mathrm{TCN}_{k+1}(n)$; the other inputs lie in
$\mathrm{TCN}_k(n)$ and use one or two tree edges, with or without the specified rotation. On
a pair the rotated head $a$ must satisfy $a\not<b$ for the other head $b$. On each
representative the bijection is the actual insertion, not an abstract equality of
cardinalities.

Source: [ATLAS, *Unique generation of tree-child and normal networks by leaf and reticulation
insertion* (Theorem (tree-child networks))][atlasTreeChildGeneration]. -/
theorem treeChild_unique_generation (n k : ℕ) :
    ∃ e : Quot (fun x y : {d : Description n k // d.Allowed false} => x.val.Iso y.val) ≃
        Quot (LeafLabelledIso (n + 1) (k + 1)),
      ∀ d, e (Quot.mk _ d) = Quot.mk _ (Description.generate d) :=
  induced_bijection Description.generate (fun N => Description.realize N false (by simp))
    (fun _ _ => Description.iso_iff) iso_self

/-- **Unique generation of normal networks.** The same insertion map bijects admissible normal
predecessors modulo root- and label-preserving isomorphism with the normal members of
$\mathrm{TCN}_{k+1}(n+1)$. Besides a fork, only incomparable tree-edge pairs are admitted. For
rotation onto $a$ exclude exactly the inputs having a reticulate arc $(x,y)$ with $a<y$,
$x\not<a$ and $x<b$, and symmetrically for rotation onto $b$.

Source: [ATLAS, *Unique generation of tree-child and normal networks by leaf and reticulation
insertion* (Theorem (normal networks))][atlasTreeChildGeneration]. -/
theorem normal_unique_generation (n k : ℕ) :
    ∃ e : Quot (fun x y : {d : Description n k // d.Allowed true} => x.val.Iso y.val) ≃
        Quot (fun x y : {N : LeafLabelledPresentation (n + 1) (k + 1) // Separated N.val.1} =>
          LeafLabelledIso _ _ x.val y.val),
      ∀ d, e (Quot.mk _ d) = Quot.mk _ (Description.generateNormal d) := by
  apply induced_bijection (R := fun x y : {d : Description n k // d.Allowed true} =>
    x.val.Iso y.val)
    (S := fun x y : {N : LeafLabelledPresentation (n + 1) (k + 1) // Separated N.val.1} =>
      LeafLabelledIso _ _ x.val y.val) Description.generateNormal
  · rintro ⟨N, hn⟩
    obtain ⟨d, hd⟩ := Description.realize N true (fun _ => hn)
    exact ⟨d, Subtype.ext hd⟩
  · exact fun _ _ => Description.iso_iff
  · exact fun N => iso_self N.val

omit [Fintype V] in
private theorem Move.size {s : Move V} {f : V} (hd : s.Distinct f) :
    (s.deleted f).card = 2 + 2 * s.increment := by
  cases s <;> simp_all [Distinct, deleted, increment, ret]

/-- **Canonical smaller presentation.** For every admissible description the retained graph is
isomorphic to a standard numbered presentation on $[n]$ with $j=k+1-\delta$ reticulations. The
bijection fixes the designated root and every old leaf label and preserves adjacency in both
directions. In normal mode the resulting presentation is normal.

Source: [ATLAS, *Unique generation of tree-child and normal networks by leaf and reticulation
insertion* (Theorem (tree-child networks))][atlasTreeChildGeneration]. -/
theorem Description.smaller_presentation {n k : ℕ} {normal : Bool} (I :
    {d : Description n k // d.Allowed normal}) :
    let d := I.val
    let f := d.labels (Fin.last n)
    let j := k + 1 - d.move.increment
    ∃ (M : LeafLabelledPresentation n j) (e : {x // x ∉ d.move.deleted f} ≃ Option (Fin (2 *
      (n + j) - 1)))
      (hr : none ∉ d.move.deleted f), e ⟨none, hr⟩ = none ∧
        (∀ i : Fin n, ∃ hi, e ⟨d.labels i.castSucc, hi⟩ = M.val.2 i) ∧
        (∀ x y, d.graph.Adj x y ↔ M.val.1.Adj (e x) (e y)) ∧
        (normal = true → Separated M.val.1) := by
  let instDecNames : DecidableEq (Names n k) := fun x y => Classical.propDecidable (x = y)
  let d := I.val
  let f := d.labels (Fin.last n)
  let j := k + 1 - d.move.increment
  let W := {x // x ∉ d.move.deleted f}
  let U := Option (Fin (2 * (n + j) - 1))
  obtain ⟨hd, _, _, hr, labels, hl, hP⟩ := Description.tree I.property
  have hw : 0 < Fintype.card W := Fintype.card_pos_iff.mpr ⟨⟨none, hr⟩⟩
  have card : Fintype.card W = Fintype.card U := by
    have hc : Fintype.card W = Fintype.card (Names n k) - (d.move.deleted f).card := by
      simp [W]
    rw [Move.size hd] at hc
    have hb := (show d.move.increment ≤ 1 by unfold Move.increment; split <;> decide)
    simp only [Names, Fintype.card_option, Fintype.card_fin] at hc
    simp only [U, j, Fintype.card_option, Fintype.card_fin]
    dsimp only [d] at hb hc ⊢
    omega
  let e₀ : W ≃ U := Fintype.equivOfCardEq card
  let e := e₀.trans (Equiv.swap (e₀ ⟨none, hr⟩) none)
  have er : e ⟨none, hr⟩ = none := by simp [e]
  let H : Digraph U := ⟨fun x y => d.graph.Adj (e.symm x) (e.symm y)⟩
  have adj (x y : W) : d.graph.Adj x y ↔ H.Adj (e x) (e y) := by simp [H]
  obtain ⟨hc, h₀, h₁, hw', ht, htc, hk, hleaf⟩ := (Presents.relabel hP e adj).1
  rw [er] at h₀ h₁ hw' ht
  let P : LeafLabelledPresentation n j := ⟨(H, labels.trans e.toEmbedding), ⟨hc, h₀, h₁, hw', ht,
    htc⟩, hk, hleaf⟩
  refine ⟨P, e, hr, er, ?_, adj, ?_⟩
  · intro i
    have hi : d.labels i.castSucc ∉ d.move.deleted f := by rw [←hl]; exact (labels i).property
    exact ⟨hi, congrArg e (Subtype.ext (hl i).symm)⟩
  · rintro rfl
    exact (Presents.relabel hP e adj).2.mp I.property.2.1

/-- **Delete the last leaf and recover its source.** Every $N\in\mathrm{TCN}_{k+1}(n+1)$ admits a
matching move at leaf $n+1$. Suppression gives a valid smaller tree-child network on $[n]$
with $k+1-\delta$ reticulations; it is an admissible normal input when $N$ is normal.
Reinsertion restores $N$ on its original vertex names, and every matching description agrees
up to exchange of an unrotated edge pair.

Source: [ATLAS, *Unique generation of tree-child and normal networks by leaf and reticulation
insertion* (Theorem (tree-child networks))][atlasTreeChildGeneration]. -/
theorem delete_largest {n k : ℕ} (N : LeafLabelledPresentation (n + 1) (k + 1)) :
    let G := N.val.1
    let l := N.val.2
    let f := l (Fin.last n)
    ∃ s : Move (Names n k), s.Matches G f ∧ s.TreeInput none l k (s.reduce G f) ∧
      s.expand f (s.reduce G f) = G ∧ (Separated G → s.NormalInput none l k (s.reduce G f)) ∧
      ∀ t, t.Matches G f → s.Same t := by
  obtain ⟨s, marked⟩ := exists_matching_move N
  have hi := Move.input_of_match (presents_canonical N) marked
  have rightInv := Move.expand_reduce marked
  refine ⟨s, marked, hi, rightInv, ?_, fun _ h => Move.same_of_matches marked h⟩
  intro hn
  obtain ⟨hd, ht, _, _, _, _, hp⟩ := hi
  refine ⟨Move.input_of_match (presents_canonical N) marked, ?_⟩
  apply (Move.normal_expand_iff hd ht hp.1).mp
  rwa [rightInv]

attribute [inherit_doc Move.map] Move.map.eq_1
attribute [inherit_doc Move.map] Move.map.eq_2
attribute [inherit_doc Move.map] Move.map.eq_3

end Domains.Biology.Phylogenetics.TreeChildNetworkReduction
