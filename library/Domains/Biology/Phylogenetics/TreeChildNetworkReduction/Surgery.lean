/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Phylogenetics.TreeChildNetworkReduction.Neighborhood

/-!
# Validity of deletion and expansion

If $D$ is the set of vertices being removed, switching the entry columns gives $M(x,y) =
G(x,\sigma(y))$ on $V\setminus D$. Degrees, labelled leaves, reticulation counts and
acyclicity transfer across the surgery. Parent incomparability imposes the exact additional
restriction on a normal rotation.

Source: [ATLAS, *Unique generation of tree-child and normal networks by leaf and reticulation
insertion* (tree-child and normal generation)][atlasTreeChildGeneration].
-/

@[expose] public section

namespace Domains.Biology.Phylogenetics.TreeChildNetworkReduction

open WantedExt.Biology.TreeChildNetworkGrowthWanted
open Domains.Biology.Phylogenetics.TreeChildNetworkGeneration Relation

variable {V : Type*} [Fintype V]

/-- **Restriction after incoming arcs are redirected.** On the retained vertex set $W=V\setminus
D$ define $E_W(x,y)\iff E_G(x,\sigma(y))$. Switching incoming heads collapses a marked
insertion without changing the names of old vertices.

Source: [ATLAS, *Unique generation of tree-child and normal networks by leaf and reticulation
insertion* (Theorem (tree-child networks))][atlasTreeChildGeneration]. -/
def cutGraph (G : Digraph V) (D : Finset V) (σ : Equiv.Perm V) : Digraph {v // v ∉ D} where
  Adj x y := G.Adj x.val (σ y.val)

open Classical in
private theorem inCard (G : Digraph V) (y : V) : inDegree G y = Nat.card {x // G.Adj x y} := by
  classical
  rw [inDegree, Nat.card_eq_fintype_card, Fintype.card_subtype]
  congr 1

open Classical in
private theorem cutOut {G : Digraph V} {D : Finset V} {σ : Equiv.Perm V}
    (hblock : ∀ x y, G.Adj x (σ y) → (x ∈ D ↔ y ∈ D)) (x : {v // v ∉ D}) :
    outDegree (cutGraph G D σ) x = outDegree G x.val := by
  classical
  apply Nat.card_congr
  exact {
    toFun := fun y => ⟨σ y.val.val, y.property⟩
    invFun := fun z => ⟨⟨σ.symm z.val, fun h => x.property ((hblock x.val (σ.symm z.val)
      (by simpa using z.property)).mpr h)⟩, by simpa [cutGraph] using z.property⟩
    left_inv := fun _ => Subtype.ext (Subtype.ext (Equiv.symm_apply_apply _ _))
    right_inv := fun _ => Subtype.ext (Equiv.apply_symm_apply _ _) }

open Classical in
private theorem cutIn {G : Digraph V} {D : Finset V} {σ : Equiv.Perm V}
    (hblock : ∀ x y, G.Adj x (σ y) → (x ∈ D ↔ y ∈ D)) (y : {v // v ∉ D}) :
    inDegree (cutGraph G D σ) y = inDegree G (σ y.val) := by
  classical
  rw [inCard, inCard]
  apply Nat.card_congr
  exact {
    toFun := fun x => ⟨x.val.val, x.property⟩
    invFun := fun x => ⟨⟨x.val, fun h => y.property ((hblock _ _ x.property).mp h)⟩, x.property⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }

omit [Fintype V] in
private theorem cutLift {G : Digraph V} {D : Finset V} {σ : Equiv.Perm V}
    (hwalk : ∀ y ∉ D, ReflTransGen G.Adj (σ y) y) {x y : {v // v ∉ D}}
    (hp : TransGen (cutGraph G D σ).Adj x y) : TransGen G.Adj x.val y.val := by
  induction hp with
  | @single z he => exact .head' he (hwalk z.val z.property)
  | @tail z y _ he ih => exact ih.trans (.head' he (hwalk _ y.property))

private structure AdmissibleCut (G : Digraph V) (D : Finset V) (σ : Equiv.Perm V) : Prop where
  block : ∀ x y, G.Adj x (σ y) → (x ∈ D ↔ y ∈ D)
  ordinary : ∀ y, σ y ≠ y → inDegree G y = 1 ∧ inDegree G (σ y) = 1
  walk : ∀ y ∉ D, ReflTransGen G.Adj (σ y) y

open Classical in
private theorem AdmissibleCut.indeg {G : Digraph V} {D : Finset V} {σ : Equiv.Perm V}
    (h : AdmissibleCut G D σ) (y : {v // v ∉ D}) : inDegree (cutGraph G D σ) y = inDegree G y := by
  rw [cutIn h.block]
  by_cases he : σ y = y
  · rw [he]
  exact (h.ordinary y he).2.trans (h.ordinary y he).1.symm

private theorem AdmissibleCut.acyclic {G : Digraph V} {D : Finset V} {σ : Equiv.Perm V}
    (h : AdmissibleCut G D σ) (hc : G.IsAcyclic) : (cutGraph G D σ).IsAcyclic :=
  fun x hp => hc x.val (cutLift h.walk hp)

private theorem AdmissibleCut.separated {G : Digraph V} {D : Finset V} {σ : Equiv.Perm V}
    (h : AdmissibleCut G D σ) (hn : Separated G) : Separated (cutGraph G D σ) :=
  fun x z y hx hz hne hp => hn x.val z.val (σ y.val) hx hz (fun he => hne (Subtype.ext he))
    (cutLift h.walk hp)

open Classical in
private theorem AdmissibleCut.count {G : Digraph V} {D : Finset V} {σ : Equiv.Perm V}
    (h : AdmissibleCut G D σ) : reticulationCount G = reticulationCount (cutGraph G D σ) +
      Nat.card {v // inDegree G v = 2 ∧ v ∈ D} := by
  let S := {v : V // inDegree G v = 2}
  let keep : {v : S // v.val ∉ D} ≃ {v // inDegree (cutGraph G D σ) v = 2} := {
    toFun := fun x => ⟨⟨x.val.val, x.property⟩, (h.indeg _).trans x.val.property⟩
    invFun := fun x => ⟨⟨x.val.val, (h.indeg _).symm.trans x.property⟩, x.val.property⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
  let drop : {v : S // ¬ v.val ∉ D} ≃ {v // inDegree G v = 2 ∧ v ∈ D} := {
    toFun := fun x => ⟨x.val.val, x.val.property, not_not.mp x.property⟩
    invFun := fun x => ⟨⟨x.val, x.property.1⟩, not_not.mpr x.property.2⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
  change Nat.card S = _
  rw [← Nat.card_congr (Equiv.sumCompl (fun v : S => v.val ∉ D)), Nat.card_sum,
    Nat.card_congr keep, Nat.card_congr drop, reticulationCount]

open Classical in
private theorem reachable {U : Type*} [Fintype U] (G : Digraph U) {root : U}
    (hc : G.IsAcyclic) (hn : ∀ v ≠ root, 0 < inDegree G v) (v : U) :
    ReflTransGen G.Adj root v := by
  induction v using (Digraph.isAcyclic_iff_wellFounded.mp hc).induction with
  | h v ih =>
    by_cases he : v = root
    · rw [he]
    have hpos := hn v he
    obtain ⟨p, hp⟩ := Finset.card_pos.mp hpos
    have ha : G.Adj p v := Digraph.mem_parentsOf.mp hp
    exact (ih _ ha).tail ha

open Classical in
private theorem AdmissibleCut.presents {G : Digraph V} {D : Finset V} {σ : Equiv.Perm V}
    {n k m : ℕ} {root : V} {label : Fin (n + 1) ↪ V} (h : AdmissibleCut G D σ)
    (hN : Presents G root label k) (hrD : root ∉ D) (hfD : label (Fin.last n) ∈ D)
    (honly : ∀ v ∈ D, outDegree G v = 0 → v = label (Fin.last n))
    (hremoved : Nat.card {v // inDegree G v = 2 ∧ v ∈ D} = m) :
    ∃ l : Fin n ↪ {v // v ∉ D}, (∀ i, (l i).val = label i.castSucc) ∧
      Presents (cutGraph G D σ) ⟨root, hrD⟩ l (k - m) := by
  obtain ⟨hc, h₀, h₁, _, ht, htc, hk, hl⟩ := hN
  have retained (i : Fin n) : label i.castSucc ∉ D := by
    intro hi
    exact i.castSucc_ne_last (label.injective (honly _ hi ((hl _).2 ⟨i.castSucc, rfl⟩)))
  let l : Fin n ↪ {v // v ∉ D} := {
    toFun := fun i => ⟨label i.castSucc, retained i⟩
    inj' := fun _ _ he => Fin.castSucc_injective _ (label.injective (congrArg Subtype.val he)) }
  let ρ : {v // v ∉ D} := ⟨root, hrD⟩
  have old {v : {v // v ∉ D}} (hv : v ≠ ρ) : v.val ≠ root := fun he => hv (Subtype.ext he)
  refine ⟨l, fun _ => rfl, h.acyclic hc, (h.indeg ρ).trans h₀, (cutOut h.block ρ).trans h₁,
    reachable _ (h.acyclic hc) ?_, ?_, ?_, ?_, ?_⟩
  · intro v hv
    rw [h.indeg]
    rcases ht _ (old hv) with hw | hw <;> omega
  · intro v hv
    rw [h.indeg, cutOut h.block]
    exact ht _ (old hv)
  · intro v hv
    obtain ⟨z, hz, hd⟩ := htc v.val (fun he => hv ((cutOut h.block _).trans he))
    let y := σ.symm z
    have he : G.Adj v.val (σ y) := by simpa [y] using hz
    have hy : y ∉ D := fun hD => v.property ((h.block _ _ he).mpr hD)
    refine ⟨⟨y, hy⟩, he, ?_⟩
    rw [cutIn h.block]
    simpa [y] using hd
  · have hsum := h.count
    omega
  · intro v
    rw [cutOut h.block, hl, Fin.exists_iff_castSucc]
    constructor
    · rintro (he | ⟨i, hi⟩)
      · exact (v.property (he ▸ hfD)).elim
      · exact ⟨i, Subtype.ext hi⟩
    · rintro ⟨i, rfl⟩
      exact Or.inr ⟨i, rfl⟩

namespace Move

local macro "ports" : tactic => `(tactic|
  simp_all [Distinct, deleted, sites, arcs, perm, ret, Equiv.swap_apply_def,
    Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq])

omit [Fintype V] in
private theorem perm_invol {s : Move V} {f : V} (hd : s.Distinct f) (z : V) :
    s.perm (s.perm z) = z := by
  cases s <;> ports <;> grind

omit [Fintype V] in
private theorem perm_deleted {s : Move V} {f z : V} (hd : s.Distinct f) (hz : z ∈ s.deleted f) :
    s.perm z ∈ s.deleted f ∨ ∃ u, (u, s.perm z) ∈ s.sites := by
  cases s <;> ports <;> grind

omit [Fintype V] in
private theorem fixed_outside {s : Move V} {f z : V} (hd : s.Distinct f)
    (hz : z ∉ s.deleted f) (ho : ¬ ∃ u, (u, z) ∈ s.sites) : s.perm z = z := by
  cases s <;> ports

omit [Fintype V] in
private theorem split_arcs {s : Move V} {f x y : V} (hd : s.Distinct f)
    (he : (x, s.perm y) ∈ s.arcs f) : x ∈ s.deleted f ↔ y ∈ s.deleted f := by
  cases s with
  | fork => ports; grind
  | one _ _ _ _ _ t => cases t <;> ports <;> grind
  | pair _ _ _ _ _ _ _ t => cases t <;> ports <;> grind

omit [Fintype V] in
private theorem block_of_matches {G : Digraph V} {f : V} {s : Move V} (h : Matches G f s)
    {x y : V} (he : G.Adj x (s.perm y)) : x ∈ s.deleted f ↔ y ∈ s.deleted f := by
  constructor
  · intro hx
    exact (split_arcs h.1 ((h.2 _ _ (.inl hx)).mp he)).mp hx
  · intro hy
    exact (split_arcs h.1 ((h.2 _ _ (.inr (perm_deleted h.1 hy))).mp he)).mpr hy

end Move

namespace Move

omit [Fintype V] in
private theorem added {G : Digraph V} {f : V} {s : Move V} (h : Matches G f s) :
    ∀ e ∈ s.arcs f, G.Adj e.1 e.2 := by
  rintro ⟨x, y⟩ he
  apply (h.2 x y ?_).mpr he
  cases s with
  | fork => simp_all [arcs, deleted]; grind
  | one _ _ _ _ _ t => cases t <;> simp_all [arcs, deleted] <;> grind
  | pair _ _ _ _ _ _ _ t => cases t <;> simp_all [arcs, deleted] <;> grind

omit [Fintype V] in
private theorem entrance_walk {G : Digraph V} {f : V} {s : Move V} (h : Matches G f s)
    {y : V} (hy : y ∉ s.deleted f) : ReflTransGen G.Adj (s.perm y) y := by
  have he := added h
  have hd := h.1
  cases s with
  | fork => simp_all [arcs, deleted, Distinct, perm,
    Equiv.swap_apply_def]; grind [ReflTransGen.single]
  | one u a p q r t =>
    have hp : ReflTransGen G.Adj p a := by
      cases t <;> simp only [arcs, Bool.false_eq_true, ite_false, ite_true,
        Finset.forall_mem_insert,
        Finset.mem_singleton, forall_eq] at he
      · exact (ReflTransGen.single he.2.1).tail he.2.2.2.2.1
      · exact (ReflTransGen.single he.2.2.1).tail he.2.2.2.2.2
    simp_all [deleted, Distinct, perm, Equiv.swap_apply_def]; grind
  | pair u a v b p q r t =>
    have hp : ReflTransGen G.Adj p a ∧ ReflTransGen G.Adj q b := by
      cases t <;> simp only [arcs, Bool.false_eq_true, ite_false, ite_true,
        Finset.forall_mem_insert,
        Finset.mem_singleton, forall_eq] at he
      · exact ⟨.single he.2.2.2.2.1, .single he.2.2.2.2.2.1⟩
      · exact ⟨(ReflTransGen.single he.2.2.1).tail he.2.2.2.2.2.2, .single he.2.2.2.2.2.1⟩
    simp_all [deleted, Distinct, perm, Equiv.swap_apply_def]; grind
private theorem incision {G : Digraph V} {f : V} {s : Move V} (h : Matches G f s) :
    AdmissibleCut G (s.deleted f) s.perm := by
  have hd := h.1
  refine ⟨fun _ _ => block_of_matches h, ?_, fun _ => entrance_walk h⟩
  have ord (y : V) (hm : s.perm y ≠ y) : inDegree G y = 1 := by
    by_cases hD : y ∈ s.deleted f
    · rw [(neighborhood_laws h).2.1 _ hD]
      have hn : s.ret ≠ some y := by
        cases s <;> simp_all [Distinct, perm, ret, deleted, Equiv.swap_apply_def] <;> grind
      simp [hn]
    · apply (neighborhood_laws h).1
      by_contra none
      exact hm (fixed_outside hd hD none)
  intro y hm
  exact ⟨ord y hm, ord _ (by rw [perm_invol hd]; exact Ne.symm hm)⟩

private theorem count_removed {G : Digraph V} {f : V} {s : Move V} (h : Matches G f s) :
    Nat.card {z // inDegree G z = 2 ∧ z ∈ s.deleted f} = if s.ret.isSome then 1 else 0 := by
  cases he : s.ret with
  | none =>
    have empty : IsEmpty {z // inDegree G z = 2 ∧ z ∈ s.deleted f} := ⟨fun ⟨z, hz, hD⟩ => by
      have hd := (neighborhood_laws h).2.1 z hD
      simp_all⟩
    simp
  | some r =>
    have hr : r ∈ s.deleted f := by cases s <;> simp_all [ret, deleted]
    have eqr (z : V) (hd : inDegree G z = 2) (hD : z ∈ s.deleted f) : z = r := by
      have heq := (neighborhood_laws h).2.1 z hD
      grind
    apply Nat.card_eq_one_iff_unique.mpr
    exact ⟨⟨fun x y => Subtype.ext ((eqr _ x.property.1 x.property.2).trans
      (eqr _ y.property.1 y.property.2).symm)⟩, ⟨⟨r, by simp [(neighborhood_laws h).2.1 r hr,
        he], hr⟩⟩⟩

end Move

namespace Move

/-- **Backward deletion at the last leaf.** Delete $D$ and on the remaining vertices set
$M(x,y)\iff G(x,\sigma(y))$, with $\sigma$ the head permutation of the chosen move. In a
rotated move this restores the old child below the subdivision site.

Source: [ATLAS, *Unique generation of tree-child and normal networks by leaf and reticulation
insertion* (Theorem (tree-child networks))][atlasTreeChildGeneration]. -/
noncomputable def reduce (G : Digraph V) (f : V) (s : Move V) := cutGraph G (s.deleted f) s.perm

omit [Fintype V] in
private theorem endpoints_old {f : V} {s : Move V} (hd : s.Distinct f) {x y : V}
    (he : (x, y) ∈ s.sites) : x ∉ s.deleted f ∧ y ∉ s.deleted f := by
  cases s <;> simp_all [Distinct, sites, deleted] <;> grind

omit [Fintype V] in
private theorem head_deleted {f : V} {s : Move V} (hd : s.Distinct f) {y : V}
    (hy : ∃ u, (u, y) ∈ s.sites) : s.perm y ∈ s.deleted f := by
  cases s <;> simp_all [Distinct, sites, deleted, perm, Equiv.swap_apply_def]; grind

omit [Fintype V] in
private theorem touches {f : V} {s : Move V} {x y : V} (he : (x, y) ∈ s.arcs f) :
    x ∈ s.deleted f ∨ y ∈ s.deleted f := by
  cases s with
  | fork => simp_all [arcs, deleted]; grind
  | one _ _ _ _ _ t => cases t <;> simp_all [arcs, deleted] <;> grind
  | pair _ _ _ _ _ _ _ t => cases t <;> simp_all [arcs, deleted] <;> grind

omit [Fintype V] in
private theorem redirected {f : V} {s : Move V} (hd : s.Distinct f) {x y : V}
    (hx : x ∉ s.deleted f) (hy : y ∉ s.deleted f) :
    (x, s.perm y) ∈ s.arcs f ↔ (x, y) ∈ s.sites := by
  cases s with
  | fork => simp_all [Distinct, sites, arcs, deleted, perm, Equiv.swap_apply_def]
  | one _ _ _ _ _ t => cases t <;> simp_all [Distinct, sites, arcs, deleted, perm,
    Equiv.swap_apply_def]
  | pair _ _ _ _ _ _ _ t => cases t <;>
    simp_all [Distinct, sites, arcs, deleted, perm, Equiv.swap_apply_def] <;> grind

omit [Fintype V] in
private theorem treeSites_reduce {G : Digraph V} {f : V} {s : Move V} (h : s.Matches G f) :
    s.TreeSites f (s.reduce G f) := by
  intro x y hy
  exact (h.2 _ _ (.inr (.inl (head_deleted h.1 hy)))).trans (redirected h.1 x.property y.property)

omit [Fintype V] in
/-- **Reinsertion reconstructs the target.** Whenever the local description matches $G$ at $f$,
expansion of its reduced graph is exactly $G$ on the same vertex names.

Source: [ATLAS, *Unique generation of tree-child and normal networks by leaf and reticulation
insertion* (Theorem (tree-child networks))][atlasTreeChildGeneration]. -/
theorem expand_reduce {G : Digraph V} {f : V} {s : Move V} (h : s.Matches G f) :
    s.expand f (s.reduce G f) = G := by
  ext x y
  change ((x, y) ∈ s.arcs f ∨ ∃ (hx : x ∉ _) (hy : y ∉ _), G.Adj x (s.perm y) ∧ (x,
    y) ∉ s.sites) ↔ _
  by_cases patch : x ∈ s.deleted f ∨ y ∈ s.deleted f ∨ ∃ u, (u, y) ∈ s.sites
  · rw [h.2 _ _ patch]
    refine or_iff_left_of_imp ?_
    rintro ⟨hx, hy, hxy, hs⟩
    have head := (patch.resolve_left hx).resolve_left hy
    exact (hs ((treeSites_reduce h ⟨x, hx⟩ ⟨y, hy⟩ head).mp hxy)).elim
  · push Not at patch
    obtain ⟨hx, hy, hs⟩ := patch
    have hfix := fixed_outside h.1 hy (by simpa using hs)
    have hno : (x, y) ∉ s.arcs f := fun he => (touches he).elim hx hy
    simp [hno, hx, hy, hfix, hs x]

omit [Fintype V] in
/-- **A valid site realizes its local incidence table.** For distinct local vertices and a graph
$M$ with the specified tree edges, the graph $(E(M)\setminus S)\cup A$ matches the description
at the new leaf $f$.

Source: [ATLAS, *Unique generation of tree-child and normal networks by leaf and reticulation
insertion* (Theorem (tree-child networks))][atlasTreeChildGeneration]. -/
theorem matches_expand {f : V} {s : Move V} (hd : s.Distinct f)
    {M : Digraph {z // z ∉ s.deleted f}} (ht : s.TreeSites f M) : s.Matches (s.expand f M) f := by
  refine ⟨hd, fun x y patch => or_iff_left_of_imp ?_⟩
  rintro ⟨hx, hy, he, hs⟩
  exact (hs ((ht ⟨x, hx⟩ ⟨y, hy⟩ ((patch.resolve_left hx).resolve_left hy)).mp he)).elim

omit [Fintype V] in
/-- **Suppression recovers the input.** For distinct local vertices and the specified tree edges,
reducing an expansion gives exactly $M$ on $V\setminus D$.

Source: [ATLAS, *Unique generation of tree-child and normal networks by leaf and reticulation
insertion* (Theorem (tree-child networks))][atlasTreeChildGeneration]. -/
theorem reduce_expand {f : V} {s : Move V} (hd : s.Distinct f)
    {M : Digraph {z // z ∉ s.deleted f}} (ht : s.TreeSites f M) : s.reduce
      (s.expand f M) f = M := by
  ext x y
  by_cases head : ∃ u, (u, y.val) ∈ s.sites
  · exact (treeSites_reduce (matches_expand hd ht) x y head).trans (ht x y head).symm
  · change (s.expand f M).Adj x.val (s.perm y.val) ↔ _
    rw [fixed_outside hd y.property head]
    have hno : (x.val, y.val) ∉ s.arcs f := fun he => (touches he).elim x.property y.property
    have hs : (x.val, y.val) ∉ s.sites := fun he => head ⟨_, he⟩
    simp [expand, hno, hs, x.property, y.property]

end Move

namespace Move

/-- **Change in reticulation count.** The increment is $\delta=0$ for a leaf fork and $\delta=1$
for a reticulation insertion, whether or not it is followed by rotation.

Source: [ATLAS, *Unique generation of tree-child and normal networks by leaf and reticulation
insertion* (Theorem (tree-child networks))][atlasTreeChildGeneration]. -/
def increment (s : Move V) : ℕ := if s.ret.isSome then 1 else 0

open Classical in
/-- **Admissible tree-child input.** Let $f=\ell(n+1)$, $W=V\setminus D_f(s)$ and
$\iota:W\hookrightarrow V$. For $d=(\ell,s,M)$ set
$T_{\rho,k}(d)\iff\operatorname{Distinct}_f(s)\land\operatorname{TreeSites}_f(s,M)
\land G_f(s,M)\land C$, where $G_f$ is the tree-child rotation guard and
$C\iff\rho\in W\land\exists\lambda:[n]\hookrightarrow W,
\iota\circ\lambda=\ell|_{[n]}\land\operatorname{Presents}(M,\rho,\lambda,k+1-\delta_s)$.
Thus the smaller presentation retains the root and exactly the old leaf labels.

Source: [ATLAS, *Unique generation of tree-child and normal networks by leaf and reticulation
insertion* (Theorem (tree-child networks))][atlasTreeChildGeneration]. -/
def TreeInput {n : ℕ} (ρ : V) (l : Fin (n + 1) ↪ V) (k : ℕ) (s : Move V)
    (M : Digraph {v // v ∉ s.deleted (l (Fin.last n))}) : Prop :=
  let f := l (Fin.last n)
  s.Distinct f ∧ s.TreeSites f M ∧ s.Guard f M ∧
    ∃ (hr : ρ ∉ s.deleted f) (labels : Fin n ↪ {v // v ∉ s.deleted f}),
      (∀ i, (labels i).val = l i.castSucc) ∧ Presents M ⟨ρ, hr⟩ labels (k + 1 - s.increment)

/-- **Admissible normal input.** For $d=(\ell,s,M)$ and $f=\ell(n+1)$, the defining
conjunction is
$N_{\rho,k}(d)\iff T_{\rho,k}(d)\land\operatorname{Sep}(M)\land H_f(s,M)$.
Here $T$ tests the tree-child input, $\operatorname{Sep}$ tests incomparability of parents in
$M$, and $H_f$ is the normal guard on the chosen sites and rotation. None of the three tests
assumes normality of the output.

Source: [ATLAS, *Unique generation of tree-child and normal networks by leaf and reticulation
insertion* (Theorem (normal networks))][atlasTreeChildGeneration]. -/
def NormalInput {n : ℕ} (ρ : V) (l : Fin (n + 1) ↪ V) (k : ℕ) (s : Move V)
    (M : Digraph {v // v ∉ s.deleted (l (Fin.last n))}) : Prop :=
  s.TreeInput ρ l k M ∧ Separated M ∧ s.NormalGuard (l (Fin.last n)) M

omit [Fintype V] in
private theorem inc_bound (s : Move V) : s.increment ≤ 1 := by unfold increment; split <;> decide

omit [Fintype V] in
private theorem last_mem (s : Move V) (f : V) : f ∈ s.deleted f := by cases s <;> simp [deleted]

omit [Fintype V] in
private theorem retained_walk {G : Digraph V} {f : V} {s : Move V} (h : s.Matches G f)
    {x y : {v // v ∉ s.deleted f}} (hw : ReflTransGen (s.reduce G f).Adj x y) :
    ReflTransGen G.Adj x.val y.val := by
  rcases reflTransGen_iff_eq_or_transGen.mp hw with rfl | hp
  · exact .refl
  · exact (cutLift (fun _ => entrance_walk h) hp).to_reflTransGen

omit [Fintype V] in
private theorem hit_entrance {G : Digraph V} {f : V} {s : Move V} (h : s.Matches G f)
    {x y : {v // v ∉ s.deleted f}} (hp : TransGen (s.reduce G f).Adj x y) :
    TransGen G.Adj x.val (s.perm y.val) := by
  obtain ⟨z, hz, he⟩ := TransGen.tail'_iff.mp hp
  exact TransGen.tail' (retained_walk h hz) he

omit [Fintype V] in
private theorem guard_reduce {G : Digraph V} {f : V} {s : Move V} (h : s.Matches G f)
    (hc : G.IsAcyclic) : s.Guard f (s.reduce G f) := by
  cases s with
  | fork | one => trivial
  | pair u a v b p q r turn =>
    cases turn with
    | false => trivial
    | true =>
      intro ha hb hp
      have hh := hit_entrance h hp
      have hd := h.1
      have he := added h
      simp only [arcs, ite_true, Finset.forall_mem_insert,
        Finset.mem_singleton, forall_eq] at he
      have hqa : TransGen G.Adj q a := (TransGen.single he.2.2.2.1).tail he.2.2.2.2.2.2
      have hσ : (pair u a v b p q r true).perm b = q := by
        simp [Distinct] at hd
        simp [perm, Equiv.swap_apply_def]; grind
      rw [show (⟨b, hb⟩ : {v // v ∉ _}).val = b from rfl, hσ] at hh
      exact hc _ (hqa.trans hh)

/-- **Validity after deletion and suppression.** For every matching description in
$\mathrm{TCN}_{k+1}(n+1)$ the reduced graph is an admissible input: its old labels are $[n]$,
its reticulation count is $k+1-\delta$, and it meets the guarded insertion conditions.

Source: [ATLAS, *Unique generation of tree-child and normal networks by leaf and reticulation
insertion* (Theorem (tree-child networks))][atlasTreeChildGeneration]. -/
theorem input_of_match {G : Digraph V} {n k : ℕ} {ρ : V} {l : Fin (n + 1) ↪ V}
    {s : Move V} (hN : Presents G ρ l (k + 1)) (h : Matches G (l (Fin.last n)) s) :
    s.TreeInput ρ l k (s.reduce G (l (Fin.last n))) := by
  let f := l (Fin.last n)
  have h₀ := hN.2.1
  have hr : ρ ∉ s.deleted f := by
    intro hm
    have hd := (neighborhood_laws h).2.1 ρ hm
    split at hd <;> omega
  obtain ⟨labels, hl, hP⟩ := (incision h).presents hN hr (s.last_mem f) (fun v hD hv => by
    have dout := (neighborhood_laws h).2.2.1 v hD
    grind) (count_removed h)
  exact ⟨h.1, treeSites_reduce h, guard_reduce h hN.1, hr, labels, hl, hP⟩

open Classical in
/-- **Validity after expansion.** Every admissible tree-child input with $n$ old leaves and
$k+1-\delta$ reticulations expands to a tree-child presentation with $n+1$ leaves and $k+1$
reticulations.

Source: [ATLAS, *Unique generation of tree-child and normal networks by leaf and reticulation
insertion* (Theorem (tree-child networks))][atlasTreeChildGeneration]. -/
theorem target_of_input {n k : ℕ} {ρ : V} {l : Fin (n + 1) ↪ V} {s : Move V}
    {M : Digraph {v // v ∉ s.deleted (l (Fin.last n))}} (hi : s.TreeInput ρ l k M) :
    Presents (s.expand (l (Fin.last n)) M) ρ l (k + 1) := by
  let f := l (Fin.last n)
  let H := s.expand f M
  change Presents H ρ l (k + 1)
  obtain ⟨hd, ht, hg, hr, labels, hl, hM⟩ := hi
  change s.Distinct f at hd
  have hm : Matches H f s := matches_expand hd ht
  have stats := neighborhood_laws hm
  have cut := incision hm
  have eqM : cutGraph H (s.deleted f) s.perm = M := reduce_expand hd ht
  have iw (x : {z // z ∉ s.deleted f}) : inDegree M x = inDegree H x.val :=
    eqM ▸ cut.indeg x
  have ow (x : {z // z ∉ s.deleted f}) : outDegree M x = outDegree H x.val :=
    eqM ▸ cutOut cut.block x
  obtain ⟨hc, h₀, h₁, _, hT, hC, hk, hL⟩ := hM
  have ac : H.IsAcyclic := expand_acyclic hd ht hc hg
  have typ (v : V) (hne : v ≠ ρ) :
      (inDegree H v = 1 ∧ (outDegree H v = 0 ∨ outDegree H v = 2)) ∨
      (inDegree H v = 2 ∧ outDegree H v = 1) := by
    by_cases hv : v ∈ s.deleted f
    · have di := stats.2.1 v hv
      have dout := stats.2.2.1 v hv
      have df : s.ret ≠ some f := by cases s <;> simp_all [ret, Distinct]
      grind
    · exact (iw ⟨v, hv⟩) ▸ (ow ⟨v, hv⟩) ▸ hT ⟨v, hv⟩ (fun eq => hne (congrArg Subtype.val eq))
  refine ⟨ac, (iw ⟨ρ, hr⟩).symm.trans h₀, (ow ⟨ρ, hr⟩).symm.trans h₁, reachable _ ac ?_, typ, ?_,
    ?_, ?_⟩
  · intro v hv
    rcases typ v hv with ht' | ht' <;> omega
  · intro v hp
    by_cases hv : v ∈ s.deleted f
    · exact stats.2.2.2 _ hv (fun he => hp (by simpa [he] using stats.2.2.1 v hv))
    · obtain ⟨w, he, hw⟩ := hC ⟨v, hv⟩ (fun hz => hp ((ow _).symm.trans hz))
      have hh : (cutGraph H (s.deleted f) s.perm).Adj ⟨v, hv⟩ w := eqM.symm ▸ he
      exact ⟨_, hh, (cutIn cut.block w).symm.trans (eqM.symm ▸ hw)⟩
  · have c := cut.count
    rw [eqM, count_removed hm] at c
    have hbound := inc_bound s
    change reticulationCount H = reticulationCount M + s.increment at c
    omega
  · intro v
    by_cases hv : v ∈ s.deleted f
    · rw [stats.2.2.1 v hv, Fin.exists_iff_castSucc]
      have hout (i : Fin n) : l i.castSucc ≠ v := fun he => (labels i).property (by rwa [hl i, he])
      change (if v = f then 0 else if s.ret = some v then 1 else 2) = 0 ↔ f = v ∨ _
      grind
    · rw [← ow ⟨v, hv⟩, hL, Fin.exists_iff_castSucc]
      constructor
      · rintro ⟨i, hi'⟩
        exact Or.inr ⟨i, (hl i).symm.trans (congrArg Subtype.val hi')⟩
      · rintro (he | ⟨i, hi'⟩)
        · exact (hv (he ▸ s.last_mem f)).elim
        · exact ⟨i, Subtype.ext ((hl i).trans hi')⟩

end Move

private def Move.Simple (s : Move V) := match s with
  | .fork .. | .pair _ _ _ _ _ _ _ false => True
  | _ => False

private def Move.Above (f : V) (s : Move V) (v : V) (a : {z // z ∉ s.deleted f}) : Prop :=
  v = a.val ∨ v = s.perm a.val

omit [Fintype V] in
private theorem Move.eq_of_above {s : Move V} {f v : V} (hd : s.Distinct f)
    {x y : {z // z ∉ s.deleted f}} (hx : s.Above f v x) (hy : s.Above f v y) : x = y := by
  have fixed (z : {v // v ∉ s.deleted f}) (hm : s.perm z ∉ s.deleted f) : s.perm z = z :=
    fixed_outside hd z.property (fun hs => hm (head_deleted hd hs))
  apply Subtype.ext
  rcases hx with hx | hx <;> rcases hy with hy | hy
  · exact hx.symm.trans hy
  · have he : s.perm y = y := fixed y (fun he => x.property ((hy.symm.trans hx) ▸ he))
    exact hx.symm.trans (hy.trans he)
  · have he : s.perm x = x := fixed x (fun he => y.property ((hx.symm.trans hy) ▸ he))
    exact he.symm.trans (hx.symm.trans hy)
  · exact s.perm.injective (hx.symm.trans hy)

omit [Fintype V] in
private theorem Move.simple_arc {s : Move V} {f x y z : V} (hd : s.Distinct f) (hc : s.Simple)
    (hz : z ∉ s.deleted f) (he : (x, y) ∈ s.arcs f) (hy : y = z ∨ y = s.perm z) :
    x = s.perm z ∨ (x, z) ∈ s.sites := by
  cases s with
  | fork => simp_all [Move.Distinct, deleted, arcs, sites, perm, Equiv.swap_apply_def]; grind
  | one => contradiction
  | pair _ _ _ _ _ _ _ t => cases t <;> simp_all [Simple, Distinct, deleted, arcs, sites, perm,
      Equiv.swap_apply_def]; grind

omit [Fintype V] in
private theorem Move.project_step {s : Move V} {f x y : V} {M : Digraph {z // z ∉ s.deleted f}}
    (hd : s.Distinct f) (ht : s.TreeSites f M) (hc : s.Simple) {w : {z // z ∉ s.deleted f}}
    (he : (s.expand f M).Adj x y) (hy : s.Above f y w) :
    ∃ v, s.Above f x v ∧ ReflTransGen M.Adj v w := by
  rcases he with arc | ⟨hx, hy', edge, _⟩
  · rcases simple_arc hd hc w.property arc hy with he | site
    · exact ⟨w, .inr he, .refl⟩
    · obtain ⟨hx, _⟩ := endpoints_old hd site
      exact ⟨⟨x, hx⟩, .inl rfl, .single ((ht _ w ⟨x, site⟩).mpr site)⟩
  · obtain rfl := eq_of_above hd (Or.inl rfl : s.Above f y ⟨y, hy'⟩) hy
    exact ⟨⟨x, hx⟩, .inl rfl, .single edge⟩

omit [Fintype V] in
private theorem Move.project_walk {s : Move V} {f : V} {M : Digraph {z // z ∉ s.deleted f}}
    (hd : s.Distinct f) (ht : s.TreeSites f M) (hc : s.Simple) {x y : V}
    {v w : {z // z ∉ s.deleted f}} (hx : s.Above f x v) (hy : s.Above f y w)
    (hp : ReflTransGen (s.expand f M).Adj x y) : ReflTransGen M.Adj v w := by
  induction hp generalizing w with
  | refl => rw [eq_of_above hd hx hy]
  | tail _ he ih =>
    obtain ⟨u, hu, hw⟩ := project_step hd ht hc he hy
    exact (ih hu).trans hw

open Classical in
private theorem two_not_one {G : Digraph V} {y x z : V} (hx : G.Adj x y) (hz : G.Adj z y)
    (hne : x ≠ z) : inDegree G y ≠ 1  := by
  intro hd
  obtain ⟨p, hp⟩ := Finset.card_eq_one.mp (show (G.parentsOf y).card = 1 from hd)
  have ex := Digraph.mem_parentsOf.mpr hx
  have ez := Digraph.mem_parentsOf.mpr hz
  rw [hp, Finset.mem_singleton] at ex ez
  exact hne (ex.trans ez.symm)

omit [Fintype V] in
private theorem Move.separate_simple [Finite V] {s : Move V} {f : V} {M : Digraph
    {v // v ∉ s.deleted f}}
    (hd : s.Distinct f) (ht : s.TreeSites f M) (hc : s.Simple) (hn : Separated M)
    (haux : ∀ x z y, y ∈ s.deleted f → (s.expand f M).Adj x y → (s.expand f M).Adj z y →
      x ≠ z → ¬ TransGen (s.expand f M).Adj x z) : Separated (s.expand f M) := by
  let instVertices : Fintype V := Fintype.ofFinite V
  intro x z y hx hz hxz hp
  by_cases hy : y ∈ s.deleted f
  · exact haux x z y hy hx hz hxz hp
  have hm := matches_expand hd ht
  have hs := neighborhood_laws hm
  have hnot : ¬ ∃ u, (u, y) ∈ s.sites := fun h => two_not_one hx hz hxz (hs.1 y h)
  have heq := fixed_outside hd hy hnot
  have hxo : x ∉ s.deleted f := fun h =>
    hy ((block_of_matches hm (x := x) (y := y) (heq.symm ▸ hx)).mp h)
  have hzo : z ∉ s.deleted f := fun h =>
    hy ((block_of_matches hm (x := z) (y := y) (heq.symm ▸ hz)).mp h)
  have edge {u : V} (hu : u ∉ s.deleted f) (he : (s.expand f M).Adj u y) : M.Adj ⟨u, hu⟩ ⟨y,
    hy⟩ := by
    rw [← reduce_expand hd ht]
    change (s.expand f M).Adj u (s.perm y)
    rwa [heq]
  have hw := project_walk hd ht hc (Or.inl rfl : s.Above f x ⟨x, hxo⟩)
    (Or.inl rfl : s.Above f z ⟨z, hzo⟩) hp.to_reflTransGen
  have diff : (⟨x, hxo⟩ : {v // v ∉ s.deleted f}) ≠ ⟨z, hzo⟩ := fun eq =>
    hxz (congrArg Subtype.val eq)
  exact hn _ _ _ (edge hxo hx) (edge hzo hz) diff
    ((reflTransGen_iff_eq_or_transGen.mp hw).resolve_left diff.symm)

open Straddle

open Classical in
private abbrev Rest (p q r f : V) := {v // v ∉ ({p, q, r, f} : Finset V)}

private def untag (p q r f : V) : Straddle (Rest p q r f) → V
  | .old z => z.val
  | .first => p
  | .second => q
  | .hybrid => r
  | .leaf => f

open Classical in
private noncomputable def untagEquiv {p q r f : V} (hd : [p, q, r, f].Nodup) :
    Straddle (Rest p q r f) ≃ V := by
  apply Equiv.ofBijective (untag p q r f)
  have ho (z : Rest p q r f) : z.val ≠ p ∧ z.val ≠ q ∧ z.val ≠ r ∧ z.val ≠ f := by
    simpa using z.property
  constructor
  · intro x y he
    cases x <;> cases y <;> simp_all [untag] <;> grind [Subtype.ext]
  · intro x
    by_cases hx : x ∈ ({p, q, r, f} : Finset V)
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact ⟨first, rfl⟩
      · exact ⟨second, rfl⟩
      · exact ⟨hybrid, rfl⟩
      · exact ⟨leaf, rfl⟩
    · exact ⟨old ⟨x, hx⟩, rfl⟩

private theorem separated_congr {U W : Type*} {A : Digraph U} {B : Digraph W} (e : U ≃ W)
    (he : ∀ x y, A.Adj x y ↔ B.Adj (e x) (e y)) : Separated A ↔ Separated B := by
  have back (x y : W) : B.Adj x y ↔ A.Adj (e.symm x) (e.symm y) := by
    simpa using (he (e.symm x) (e.symm y)).symm
  constructor
  · intro h x z y hx hz hd hp
    exact h _ _ _ ((back _ _).mp hx) ((back _ _).mp hz) (fun eq => hd (e.symm.injective eq))
      (TransGen.lift e.symm (fun a b hh => (back a b).mp hh) _ _ hp)
  · intro h x z y hx hz hd hp
    exact h _ _ _ ((he _ _).mp hx) ((he _ _).mp hz) (fun eq => hd (e.injective eq))
      (TransGen.lift e (fun a b hh => (he a b).mp hh) _ _ hp)

omit [Fintype V] in
open Classical in
private theorem pair_at_heads {u a v b p q r f : V} {M : Digraph (Rest p q r f)}
    (hd : (Move.pair u a v b p q r true).Distinct f) (ht :
      (Move.pair u a v b p q r true).TreeSites f M)
    (ha : a ∉ ({p, q, r, f} : Finset V)) (hb : b ∉ ({p, q, r, f} : Finset V)) :
    (∀ x, M.Adj x ⟨a, ha⟩ ↔ x.val = u) ∧ (∀ x, M.Adj x ⟨b, hb⟩ ↔ x.val = v) := by
  change ∀ x y : Rest p q r f, (∃ z, (z, y.val) ∈ ({(u, a), (v, b)} : Finset (V × V))) →
    (M.Adj x y ↔ (x.val, y.val) ∈ ({(u, a), (v, b)} : Finset (V × V))) at ht
  have hn : a ≠ b := by simp [Move.Distinct] at hd; tauto
  constructor <;> intro x
  · exact (ht x ⟨a, ha⟩ ⟨u, by simp⟩).trans (by simp [hn])
  · exact (ht x ⟨b, hb⟩ ⟨v, by simp⟩).trans (by simp [Ne.symm hn])

omit [Fintype V] in
open Classical in
private theorem pair_old_old {u a v b p q r f : V} {M : Digraph (Rest p q r f)}
    (hd : (Move.pair u a v b p q r true).Distinct f) (ht :
      (Move.pair u a v b p q r true).TreeSites f M)
    (ha : a ∉ ({p, q, r, f} : Finset V)) (hb : b ∉ ({p, q, r, f} : Finset V)) {x y : Rest p q r f} :
    (M.Adj x y ∧ y.val ≠ a ∧ y.val ≠ b) ↔
      ((Move.pair u a v b p q r true).expand f M).Adj x.val y.val := by
  obtain ⟨atA, atB⟩ := pair_at_heads hd ht ha hb
  have hF : (x.val, y.val) ∉ (Move.pair u a v b p q r true).arcs f := fun he =>
    (Move.touches he).elim x.property y.property
  change _ ↔ ((x.val, y.val) ∈ _ ∨ ∃ (hx : x.val ∉ _) (hy : y.val ∉ _), M.Adj ⟨x.val, hx⟩ ⟨y.val,
    hy⟩ ∧ _)
  simp only [hF, false_or, x.property, y.property, Move.sites, Finset.mem_insert,
    Finset.mem_singleton, Prod.mk.injEq]
  by_cases h₁ : y.val = a <;> by_cases h₂ : y.val = b <;> grind [Subtype.ext]

omit [Fintype V] in
open Classical in
private theorem chart_of_signature {u a v b p q r f : V} {M : Digraph (Rest p q r f)}
    {H : Digraph V}
    (hd : (Move.pair u a v b p q r true).Distinct f) (hm :
      (Move.pair u a v b p q r true).Matches H f)
    {ha : a ∉ ({p, q, r, f} : Finset V)} {hb : b ∉ ({p, q, r, f} : Finset V)}
    (atA : ∀ x, M.Adj x ⟨a, ha⟩ ↔ x.val = u) (atB : ∀ x, M.Adj x ⟨b, hb⟩ ↔ x.val = v)
    (oldOld : ∀ x y : Rest p q r f, (M.Adj x y ∧ y.val ≠ a ∧ y.val ≠ b) ↔ H.Adj x.val y.val)
    {x y : Straddle (Rest p q r f)} :
    (rotated M ⟨a, ha⟩ ⟨b, hb⟩).Adj x y ↔ H.Adj (untag p q r f x) (untag p q r f y) := by
  have outside (z : Rest p q r f) : z.val ≠ p ∧ z.val ≠ q ∧ z.val ≠ r ∧ z.val ≠ f := by
    simpa using z.property
  have adj := hm.2
  simp [Move.Distinct] at hd
  simp [Move.arcs, Move.sites, Move.deleted] at adj
  cases x <;> cases y <;> simp only [rotated, untag, Subtype.ext_iff] <;> grind (splits := 24)

omit [Fintype V] in
open Classical in
private theorem pair_conj {u a v b p q r f : V} {M : Digraph (Rest p q r f)}
    (hd : (Move.pair u a v b p q r true).Distinct f) (ht :
      (Move.pair u a v b p q r true).TreeSites f M)
    (ha : a ∉ ({p, q, r, f} : Finset V)) (hb : b ∉ ({p, q, r, f} : Finset V))
    {x y : Straddle (Rest p q r f)} :
    (rotated M ⟨a, ha⟩ ⟨b, hb⟩).Adj x y ↔ ((Move.pair u a v b p q r true).expand f M).Adj
      (untag p q r f x) (untag p q r f y) :=
  chart_of_signature hd (Move.matches_expand hd ht) (pair_at_heads hd ht ha hb).1
    (pair_at_heads hd ht ha hb).2 (fun x y => pair_old_old hd ht ha hb (x := x) (y := y))

omit [Fintype V] in
open Classical in
private theorem separated_rotated {u a v b p q r f : V} {M : Digraph (Rest p q r f)}
    (hd : (Move.pair u a v b p q r true).Distinct f) (ht :
      (Move.pair u a v b p q r true).TreeSites f M)
    (hc : M.IsAcyclic) (hm : Separated M) (ha : a ∉ ({p, q, r, f} : Finset V))
    (hb : b ∉ ({p, q, r, f} : Finset V)) (hab : ¬ TransGen M.Adj ⟨a, ha⟩ ⟨b, hb⟩)
    (hba : ¬ TransGen M.Adj ⟨b, hb⟩ ⟨a, ha⟩) :
    Separated ((Move.pair u a v b p q r true).expand f M) ↔ ¬ Obstructed M ⟨a, ha⟩ ⟨b, hb⟩ := by
  have dn : [p, q, r, f].Nodup ∧ a ≠ b := by simp [Move.Distinct] at hd; simp; tauto
  have sep := separated_congr (untagEquiv dn.1) (fun x y => pair_conj hd ht ha hb (x := x) (y := y))
  rw [←sep]
  apply rotated_separated_iff hc hm _ _ (fun he => dn.2 (congrArg Subtype.val he)) hab hba
  · intro x z hx hz
    have hh := (pair_at_heads hd ht ha hb).1
    exact Subtype.ext (((hh _).mp hx).trans ((hh _).mp hz).symm)
  · intro x z hx hz
    have hh := (pair_at_heads hd ht ha hb).2
    exact Subtype.ext (((hh _).mp hx).trans ((hh _).mp hz).symm)

omit [Fintype V] in
open Classical in
private theorem pair_necessary {u a v b p q r f : V} {turn : Bool} {G : Digraph V}
    (h : (Move.pair u a v b p q r turn).Matches G f) (hn : Separated G)
    (ha : a ∉ ({p, q, r, f} : Finset V)) (hb : b ∉ ({p, q, r, f} : Finset V)) :
    let M := (Move.pair u a v b p q r turn).reduce G f
    ¬ TransGen M.Adj ⟨a, ha⟩ ⟨b, hb⟩ ∧ ¬ TransGen M.Adj ⟨b, hb⟩ ⟨a, ha⟩ := by
  let s := Move.pair u a v b p q r turn
  have hd := h.1
  simp [Move.Distinct] at hd
  have wa : s.perm a = p := by simp [s, Move.perm, Equiv.swap_apply_def]; grind
  have wb : s.perm b = q := by simp [s, Move.perm, Equiv.swap_apply_def]; grind
  have hr₁ : G.Adj p r := Move.added h (p, r) (by simp [Move.arcs])
  have hr₂ : G.Adj q r := Move.added h (q, r) (by simp [Move.arcs])
  have hpa := Move.entrance_walk h ha
  have hqb := Move.entrance_walk h hb
  change ReflTransGen G.Adj (s.perm a) a at hpa
  change ReflTransGen G.Adj (s.perm b) b at hqb
  rw [wa] at hpa
  rw [wb] at hqb
  constructor <;> intro hp
  · have path := Move.hit_entrance h hp
    change TransGen G.Adj a (s.perm b) at path
    rw [wb] at path
    exact hn p q r hr₁ hr₂ (by tauto) (TransGen.trans_right hpa path)
  · have path := Move.hit_entrance h hp
    change TransGen G.Adj b (s.perm a) at path
    rw [wa] at path
    exact hn q p r hr₂ hr₁ (by grind) (TransGen.trans_right hqb path)

omit [Fintype V] in
open Classical in
private theorem simple_pair_normal [Finite V] {u a v b p q r f : V} {M : Digraph (Rest p q r f)}
    (hd : (Move.pair u a v b p q r false).Distinct f) (ht :
      (Move.pair u a v b p q r false).TreeSites f M)
    (hn : Separated M) (ha : a ∉ ({p, q, r, f} : Finset V)) (hb : b ∉ ({p, q, r, f} : Finset V))
    (hab : ¬ TransGen M.Adj ⟨a, ha⟩ ⟨b, hb⟩) (hba : ¬ TransGen M.Adj ⟨b, hb⟩ ⟨a, ha⟩) :
    Separated ((Move.pair u a v b p q r false).expand f M) := by
  let instVertices : Fintype V := Fintype.ofFinite V
  let s := Move.pair u a v b p q r false
  have hm := Move.matches_expand hd ht
  have parents (z : V) : (s.expand f M).Adj z r ↔ z = p ∨ z = q := by
    have hrz := hm.2 z r (.inr (.inl (by simp [Move.deleted])))
    have dd := hd
    simp [Move.Distinct] at dd
    simp [Move.arcs] at hrz
    grind
  have di := hd
  simp [Move.Distinct] at di
  have PA : s.Above f p ⟨a, ha⟩ := Or.inr (by simp [s, Move.perm, Equiv.swap_apply_def]; grind)
  have QB : s.Above f q ⟨b, hb⟩ := Or.inr (by simp [s, Move.perm, Equiv.swap_apply_def]; grind)
  have ne : (⟨a, ha⟩ : Rest p q r f) ≠ ⟨b, hb⟩ := fun he =>
    by have d := congrArg Subtype.val he; grind
  apply Move.separate_simple hd ht trivial hn
  intro x z y hy hx hz hxz hp
  have diY := (Move.neighborhood_laws hm).2.1 y hy
  have hyR : y = r := by
    have htwo := two_not_one hx hz hxz
    simp [Move.ret] at diY
    grind
  subst y
  have h₁ := (parents x).mp hx
  have h₂ := (parents z).mp hz
  rcases h₁ with rfl | rfl <;> rcases h₂ with rfl | rfl
  · exact hxz rfl
  · exact hab ((reflTransGen_iff_eq_or_transGen.mp
      (Move.project_walk hd ht trivial PA QB hp.to_reflTransGen)).resolve_left ne.symm)
  · exact hba ((reflTransGen_iff_eq_or_transGen.mp
      (Move.project_walk hd ht trivial QB PA hp.to_reflTransGen)).resolve_left ne)
  · exact hxz rfl

omit [Fintype V] in
/-- **Normality criterion for an expansion.** For an acyclic input with proper local vertices and
the prescribed tree edges, distinct parents are incomparable after expansion exactly when the
old parents are incomparable and the normal guard holds. In particular, a rotated two-edge
insertion checks for the forbidden reticulate arc in the smaller graph, not in the output.

Source: [ATLAS, *Unique generation of tree-child and normal networks by leaf and reticulation
insertion* (Theorem (normal networks))][atlasTreeChildGeneration]. -/
theorem Move.normal_expand_iff [Finite V] {f : V} {s : Move V} {M : Digraph {z // z ∉ s.deleted f}}
    (hd : s.Distinct f) (ht : s.TreeSites f M) (hc : M.IsAcyclic) :
    Separated (s.expand f M) ↔ Separated M ∧ s.NormalGuard f M := by
  let instVertices : Fintype V := Fintype.ofFinite V
  have hm := matches_expand hd ht
  have hi := incision hm
  have eqM : cutGraph (s.expand f M) (s.deleted f) s.perm = M := reduce_expand hd ht
  constructor
  · intro hn
    have base : Separated M := eqM ▸ hi.separated hn
    refine ⟨base, ?_⟩
    cases s with
    | fork => trivial
    | one u a p q r t =>
      apply hn p q r (added hm (p, r) (by simp [arcs])) (added hm (q, r) (by simp [arcs]))
      · simp [Distinct] at hd; tauto
      · exact .single (added hm (p, q) (by simp [arcs]))
    | pair u a v b p q r t =>
      intro ha hb
      have inc := pair_necessary hm hn ha hb
      dsimp only at inc
      rw [reduce_expand hd ht] at inc
      refine ⟨inc.1, inc.2, ?_⟩
      rintro rfl
      exact (separated_rotated hd ht hc base ha hb inc.1 inc.2).mp hn
  · rintro ⟨hn, hg⟩
    cases s with
    | fork =>
      apply separate_simple hd ht trivial hn
      intro x z y hD hx hz hdif
      have hy := (neighborhood_laws hm).2.1 y hD
      exact (two_not_one hx hz hdif (by simpa [ret] using hy)).elim
    | one => exact hg.elim
    | pair u a v b p q r t =>
      have ha := (endpoints_old hd (show (u, a) ∈ (pair u a v b p q r t).sites by simp [sites])).2
      have hb := (endpoints_old hd (show (v, b) ∈ (pair u a v b p q r t).sites by simp [sites])).2
      rcases hg ha hb with ⟨hab, hba, ho⟩
      cases t with
      | false => exact simple_pair_normal hd ht hn ha hb hab hba
      | true => exact (separated_rotated hd ht hc hn ha hb hab hba).mpr (ho rfl)

open Classical in
/-- **Transport of presentations and parent incomparability.** If a bijection $e$ carries each arc
of a named presentation $G$ exactly to an arc of $H$, then $H$ presents the same leaf and
reticulation counts with root $e(\rho)$ and labels $e\circ\ell$. Distinct parents are
incomparable in $G$ if and only if they are incomparable in $H$.

Source: [ATLAS, *Unique generation of tree-child and normal networks by leaf and reticulation
insertion* (Theorem (tree-child networks))][atlasTreeChildGeneration]. -/
theorem Presents.relabel {U : Type*} [Fintype U] {n k : ℕ} {G : Digraph V} {H : Digraph U}
    {root : V} {l : Fin n ↪ V} (h : Presents G root l k) (e : V ≃ U)
    (he : ∀ x y, G.Adj x y ↔ H.Adj (e x) (e y)) :
    Presents H (e root) (l.trans e.toEmbedding) k ∧ (Separated G ↔ Separated H) := by
  refine ⟨?_, separated_congr e he⟩
  have din (v : V) : inDegree G v = inDegree H (e v) := by
    rw [inCard, inCard]
    exact Nat.card_congr (e.subtypeEquiv (fun x => he x v))
  have dout (v : V) : outDegree G v = outDegree H (e v) := Nat.card_congr (e.subtypeEquiv
    (fun y => he v y))
  have back (x y : U) : H.Adj x y → G.Adj (e.symm x) (e.symm y) := by
    simpa using (he (e.symm x) (e.symm y)).mpr
  obtain ⟨hc, h₀, h₁, hr, ht, hc', hk, hl⟩ := h
  refine ⟨fun x hp => hc _ (TransGen.lift e.symm back _ _ hp), (din root).symm.trans h₀,
    (dout root).symm.trans h₁, ?_, ?_, ?_, ?_, ?_⟩
  · intro y
    obtain ⟨x, rfl⟩ := e.surjective y
    exact ReflTransGen.lift e (fun a b ha => (he a b).mp ha) _ _ (hr x)
  · intro y hy
    obtain ⟨x, rfl⟩ := e.surjective y
    rw [←din, ←dout]
    exact ht x (fun eq => hy (congrArg e eq))
  · intro y hy
    obtain ⟨x, rfl⟩ := e.surjective y
    obtain ⟨z, hxz, hz⟩ := hc' x (fun eq => hy ((dout _).symm.trans eq))
    exact ⟨e z, (he _ _).mp hxz, (din _).symm.trans hz⟩
  · exact (Nat.card_congr (e.subtypeEquiv (p := fun x => inDegree G x = 2)
      (q := fun x => inDegree H x = 2) (fun x => by rw [din]))).symm.trans hk
  · intro y
    obtain ⟨x, rfl⟩ := e.surjective y
    rw [←dout, hl]
    simp

attribute [inherit_doc cutGraph] cutGraph.eq_1

attribute [inherit_doc Move.increment] Move.increment.eq_1

end Domains.Biology.Phylogenetics.TreeChildNetworkReduction
