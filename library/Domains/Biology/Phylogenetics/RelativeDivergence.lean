/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Phylogenetics.LaterDivergenceTimeGraphs

/-!
**Relative divergence times in dated gene and species trees.** Let $L$ be a finite nonempty gene
set with species coloring $\sigma$. The comparison of the dates of the two least common ancestors,
$t_{xy}=\tau_T(\operatorname{lca}_T(x,y))$ and
$s_{xy}=\tau_S(\operatorname{lca}_S(\sigma(x),\sigma(y)))$, partitions its unordered pairs.
This module gives the scenario definitions, proves heredity for nonempty restrictions, and
constructs a relaxed reconciliation of dated trees along prescribed leaf lineages. It does not
state a RAM running-time bound.

Source: the graph article *Graph 3-partitions explained by relaxed scenarios*, citing
[D. Schaller et al., *Relative timing information and orthology in evolutionary scenarios*
(Theorems 10 and 13, Corollaries 7–8)][schaller2023relative] (not read; unverified).
-/

@[expose] public section

namespace Domains.Biology.Phylogenetics.RelativeDivergence

open Phylogenetics.LaterDivergence
open Cslib.Bioinformatics.Phylogenetics.Splits
open WantedExt.Biology.AhoTreeCharacterizationWanted (lcaCluster lca_spec)

/-- **Colored graph three-partition.** For a gene set $L$ and a species set $M$, the coloring is
$\sigma:L\to M$. Two disjoint simple graphs specify the classes $E_<$ and $E_=$; the third is
$E_{>}=\binom{L}{2}\setminus(E_<\cup E_=)$.

Source: [D. Schaller et al., *Relative timing information and orthology in evolutionary scenarios*
(§§2–3)][schaller2023relative] (not read; unverified). -/
structure Partition (L M : Type) where
  /-- **Species labels.** The map $\sigma:L\to M$ assigns a species to each gene.

Source: [D. Schaller et al., *Relative timing information and orthology in evolutionary scenarios*
(§§2–3)][schaller2023relative] (not read; unverified). -/
  color : L → M
  /-- **Later pairs.** The graph with edge set $E_<$ on $L$.

Source: [D. Schaller et al., *Relative timing information and orthology in evolutionary scenarios*
(§§2–3)][schaller2023relative] (not read; unverified). -/
  later : SimpleGraph L
  /-- **Equal pairs.** The graph with edge set $E_=$ on $L$.

Source: [D. Schaller et al., *Relative timing information and orthology in evolutionary scenarios*
(§§2–3)][schaller2023relative] (not read; unverified). -/
  equal : SimpleGraph L
  /-- **Disjoint classes.** No pair belongs to $E_<\cap E_=$.

Source: [D. Schaller et al., *Relative timing information and orthology in evolutionary scenarios*
(§§2–3)][schaller2023relative] (not read; unverified). -/
  apart : ∀ x y, later.Adj x y → ¬ equal.Adj x y

/-- **Prior pairs.** The third graph has edge set $\binom{L}{2}\setminus(E_<\cup E_=)$.

Source: [D. Schaller et al., *Relative timing information and orthology in evolutionary scenarios*
(§§2–3)][schaller2023relative] (not read; unverified). -/
def Partition.prior {L M : Type} (G : Partition L M) : SimpleGraph L := (G.later ⊔ G.equal)ᶜ

/-- **Relaxed reconciliation.** The two dated hierarchies have leaf sets $L,M$. A gene cluster
$A$ maps to a species vertex $B$ if $t(A)=s(B)$, and to the edge entering $B$ if $s(B)<t(A)$.
In both cases $t(A)<s(D)$ for every species cluster $D\supsetneq B$. A common plant of date $p$
sits above both trees and maps to the species plant. Each singleton $\{x\}$ maps to the vertex
$\{\sigma(x)\}$, and only singletons map to species leaf vertices. Internal clusters may still
map to open edges entering leaves. No parent–child comparability of images is required.

Source: [D. Schaller et al., *Relative timing information and orthology in evolutionary scenarios*
(§§2–3)][schaller2023relative] (not read; unverified). -/
structure Scenario {L M : Type} [Fintype L] [DecidableEq L] [Fintype M] [DecidableEq M]
    (σ : L → M) where
  /-- **Gene tree.** The dated hierarchy $(T,t)$ on $L$.

Source: [D. Schaller et al., *Relative timing information and orthology in evolutionary scenarios*
(§§2–3)][schaller2023relative] (not read; unverified). -/
  gene : DatedTree L
  /-- **Species tree.** The dated hierarchy $(S,s)$ on $M$.

Source: [D. Schaller et al., *Relative timing information and orthology in evolutionary scenarios*
(§§2–3)][schaller2023relative] (not read; unverified). -/
  species : DatedTree M
  /-- **Plant time.** The date $p$ of both planted roots.

Source: [D. Schaller et al., *Relative timing information and orthology in evolutionary scenarios*
(§§2–3)][schaller2023relative] (not read; unverified). -/
  plant : ℝ
  /-- **Gene stem.** The gene root lies below the plant: $t(L)<p$.

Source: [D. Schaller et al., *Relative timing information and orthology in evolutionary scenarios*
(§§2–3)][schaller2023relative] (not read; unverified). -/
  geneStem : gene.date Finset.univ < plant
  /-- **Species stem.** The species root lies below the plant: $s(M)<p$.

Source: [D. Schaller et al., *Relative timing information and orthology in evolutionary scenarios*
(§§2–3)][schaller2023relative] (not read; unverified). -/
  speciesStem : species.date Finset.univ < plant
  /-- **Reconciliation endpoint.** The cluster $B(A)$ is the lower endpoint of the image of $A$,
  or the image itself if it is a vertex.

Source: [D. Schaller et al., *Relative timing information and orthology in evolutionary scenarios*
(§§2–3)][schaller2023relative] (not read; unverified). -/
  anchor : Finset L → Finset M
  /-- **Image membership.** For every $A\in T$, $B(A)\in S$.

Source: [D. Schaller et al., *Relative timing information and orthology in evolutionary scenarios*
(§§2–3)][schaller2023relative] (not read; unverified). -/
  inSpecies : ∀ A ∈ gene.clusters, anchor A ∈ species.clusters
  /-- **Lower time bound.** The endpoint satisfies $s(B(A))\le t(A)$.

Source: [D. Schaller et al., *Relative timing information and orthology in evolutionary scenarios*
(§§2–3)][schaller2023relative] (not read; unverified). -/
  lower : ∀ A ∈ gene.clusters, species.date (anchor A) ≤ gene.date A
  /-- **Upper time bound.** For $A\in T$ and $B(A)\subsetneq D\in S$, $t(A)<s(D)$.

Source: [D. Schaller et al., *Relative timing information and orthology in evolutionary scenarios*
(§§2–3)][schaller2023relative] (not read; unverified). -/
  upper : ∀ A ∈ gene.clusters, ∀ D ∈ species.clusters, anchor A ⊂ D → gene.date A < species.date D
  /-- **Leaf images.** For each gene $x$, $B(\{x\})=\{\sigma(x)\}$.

Source: [D. Schaller et al., *Relative timing information and orthology in evolutionary scenarios*
(§§2–3)][schaller2023relative] (not read; unverified). -/
  leafAnchor : ∀ x, anchor {x} = {σ x}
  /-- **Leaf dates.** For each gene $x$, $t(\{x\})=s(\{\sigma(x)\})$.

Source: [D. Schaller et al., *Relative timing information and orthology in evolutionary scenarios*
(§§2–3)][schaller2023relative] (not read; unverified). -/
  leafDate : ∀ x, gene.date {x} = species.date {σ x}
  /-- **Only leaves map to leaf vertices.** For $A\in T$, if $t(A)=s(B(A))$ and $|B(A)|=1$,
  then $|A|=1$. The strict inequality $t(A)>s(B(A))$ denotes an edge image instead.

Source: [D. Schaller et al., *Relative timing information and orthology in evolutionary scenarios*
(§§2–3)][schaller2023relative] (not read; unverified). -/
  reflectsLeaf : ∀ A ∈ gene.clusters, gene.date A = species.date (anchor A) →
    (anchor A).card = 1 → A.card = 1

/-- **Explanation by a scenario.** For distinct genes $x,y$, write $t_{xy}$ and $s_{xy}$ for
both divergence dates. The observed classes satisfy $xy\in E_<\iff t_{xy}<s_{xy}$ and
$xy\in E_=\iff t_{xy}=s_{xy}$, so that $xy\in E_>\iff s_{xy}<t_{xy}$.

Source: [D. Schaller et al., *Relative timing information and orthology in evolutionary scenarios*
(§§2–3)][schaller2023relative] (not read; unverified). -/
def Scenario.Explains {L M : Type} [Fintype L] [DecidableEq L] [Fintype M] [DecidableEq M]
    (G : Partition L M) (Q : Scenario G.color) : Prop :=
  Phylogenetics.LaterDivergence.Explains Q.gene Q.species G.later G.color ∧
    ∀ x y, G.equal.Adj x y ↔ x ≠ y ∧
      Q.gene.divergence x y = Q.species.divergence (G.color x) (G.color y)

/-- **Relaxed explainability.** The predicate is $\exists Q,\;\mathscr G(Q)=\mathscr G$, where
$Q$ ranges over relaxed scenarios with the given coloring.

Source: [D. Schaller et al., *Relative timing information and orthology in evolutionary scenarios*
(§§2–3)][schaller2023relative] (not read; unverified). -/
def Partition.Explainable {L M : Type} [Fintype L] [DecidableEq L] [Fintype M] [DecidableEq M]
    (G : Partition L M) : Prop := ∃ Q : Scenario G.color, Scenario.Explains G Q

/-- **Induced partition.** Along an injective inclusion $i:K\hookrightarrow L$, the color map
is $\sigma\circ i$ and $uv\in E_r|_K$ if and only if $i(u)i(v)\in E_r$, for each class $r$.

Source: [D. Schaller et al., *Relative timing information and orthology in evolutionary scenarios*
(Corollary 7)][schaller2023relative] (not read; unverified). -/
def Partition.pull {K L M : Type} (G : Partition L M) (i : K ↪ L) : Partition K M where
  color x := G.color (i x)
  later := G.later.comap i
  equal := G.equal.comap i
  apart x y := G.apart (i x) (i y)

section Restrict

variable {K L M : Type} [Fintype K] [DecidableEq L]

private def trace (i : K ↪ L) (C : Finset L) : Finset K := Finset.univ.filter (fun x => i x ∈ C)

private theorem mem_trace {i : K ↪ L} {C : Finset L} {x : K} : x ∈ trace i C ↔ i x ∈ C := by
  simp [trace]

private theorem trace_mono (i : K ↪ L) {C D : Finset L} (h : C ⊆ D) : trace i C ⊆ trace i D :=
  fun _ hx => mem_trace.2 (h (mem_trace.1 hx))

private theorem trace_single (i : K ↪ L) (x : K) : trace i {i x} = {x} := by
  ext y
  simp [mem_trace, i.injective.eq_iff]

variable [DecidableEq K] [Fintype L]

private def restrictedFamily (T : DatedTree L) (i : K ↪ L) : Finset (Finset K) :=
  (T.clusters.image (trace i)).erase ∅

private theorem mem_family {T : DatedTree L} {i : K ↪ L} {A : Finset K} :
    A ∈ restrictedFamily T i ↔ A.Nonempty ∧ ∃ C ∈ T.clusters, trace i C = A := by
  simp only [restrictedFamily, Finset.mem_erase, Finset.mem_image, Finset.nonempty_iff_ne_empty]

private theorem restrictedHierarchy [Nonempty K] (T : DatedTree L) (i : K ↪ L) :
    IsHierarchy Finset.univ (restrictedFamily T i) := by
  refine ⟨mem_family.2 ⟨Finset.univ_nonempty, Finset.univ, T.hierarchy.1, ?_⟩,
    fun A hA => ⟨(mem_family.1 hA).1, Finset.subset_univ _⟩, ?_, ?_⟩
  · ext x
    simp [mem_trace]
  · intro x _
    exact mem_family.2 ⟨Finset.singleton_nonempty _, {i x},
      T.hierarchy.2.2.1 _ (Finset.mem_univ _), trace_single i x⟩
  · intro A hA B hB
    obtain ⟨_, C, hc, rfl⟩ := mem_family.1 hA
    obtain ⟨_, D, hd, rfl⟩ := mem_family.1 hB
    rcases T.hierarchy.2.2.2 C hc D hd with sub | sub | dis
    · exact Or.inl (trace_mono i sub)
    · exact Or.inr (Or.inl (trace_mono i sub))
    · exact Or.inr (Or.inr (Finset.disjoint_left.mpr fun x hx hy =>
        Finset.disjoint_left.mp dis (mem_trace.1 hx) (mem_trace.1 hy)))

omit [DecidableEq K] in
private theorem minExists (T : DatedTree L) (i : K ↪ L) (A : Finset K) :
    ∃ C ∈ T.clusters, A ⊆ trace i C ∧
      ∀ D ∈ T.clusters, A ⊆ trace i D → C.card ≤ D.card := by
  classical
  have top : A ⊆ trace i Finset.univ := fun _ _ => mem_trace.2 (Finset.mem_univ _)
  obtain ⟨C, hc, hm⟩ := Finset.exists_min_image
    (T.clusters.filter (fun D => A ⊆ trace i D)) Finset.card
    ⟨Finset.univ, Finset.mem_filter.mpr ⟨T.hierarchy.1, top⟩⟩
  exact ⟨C, (Finset.mem_filter.mp hc).1, (Finset.mem_filter.mp hc).2,
    fun D hd h => hm D (Finset.mem_filter.mpr ⟨hd, h⟩)⟩

private noncomputable def origin (T : DatedTree L) (i : K ↪ L) (A : Finset K) : Finset L :=
  (minExists T i A).choose

omit [DecidableEq K] in
private theorem originSpec (T : DatedTree L) (i : K ↪ L) (A : Finset K) (ne : A.Nonempty) :
    origin T i A ∈ T.clusters ∧ A ⊆ trace i (origin T i A) ∧
      ∀ D ∈ T.clusters, A ⊆ trace i D → origin T i A ⊆ D := by
  obtain ⟨hc, sub, hmin⟩ := (minExists T i A).choose_spec
  refine ⟨hc, sub, ?_⟩
  intro D hd h
  obtain ⟨x, hx⟩ := ne
  rcases T.hierarchy.2.2.2 _ hc D hd with le | le | dis
  · exact le
  · exact (Finset.eq_of_subset_of_card_le le (hmin D hd h)).ge
  · exact (Finset.disjoint_left.mp dis ((mem_trace (i := i) (x := x)).1 (sub hx))
      ((mem_trace (i := i) (x := x) (C := D)).1 (h hx))).elim

private theorem trace_origin (T : DatedTree L) (i : K ↪ L) {A : Finset K}
    (hA : A ∈ restrictedFamily T i) : trace i (origin T i A) = A := by
  obtain ⟨ne, D, hd, eq⟩ := mem_family.1 hA
  obtain ⟨_, h, least⟩ := originSpec T i A ne
  exact Finset.Subset.antisymm ((trace_mono i (least D hd eq.ge)).trans eq.le) h

private theorem origin_increasing (T : DatedTree L) (i : K ↪ L) {A B : Finset K}
    (hA : A ∈ restrictedFamily T i) (hB : B ∈ restrictedFamily T i) (sub : A ⊂ B) :
    origin T i A ⊂ origin T i B := by
  obtain ⟨_, _, least⟩ := originSpec T i A (mem_family.1 hA).1
  obtain ⟨hb, cov, _⟩ := originSpec T i B (mem_family.1 hB).1
  apply Finset.ssubset_iff_subset_ne.mpr
  refine ⟨least _ hb (sub.subset.trans cov), fun e => sub.ne ?_⟩
  exact (trace_origin T i hA).symm.trans ((congrArg (trace i) e).trans (trace_origin T i hB))

private noncomputable def restrictedTree [Nonempty K] (T : DatedTree L) (i : K ↪ L) :
    DatedTree K where
  clusters := restrictedFamily T i
  hierarchy := restrictedHierarchy T i
  date A := T.date (origin T i A)
  increasing A hA B hB sub := T.increasing _ ((originSpec T i A (mem_family.1 hA).1).1)
    _ ((originSpec T i B (mem_family.1 hB).1).1) (origin_increasing T i hA hB sub)

omit [DecidableEq K] in
private theorem origin_single (T : DatedTree L) (i : K ↪ L) (x : K) :
    origin T i {x} = {i x} := by
  obtain ⟨_, cov, least⟩ := originSpec T i {x} (Finset.singleton_nonempty _)
  exact Finset.Subset.antisymm (least _ (T.hierarchy.2.2.1 _ (Finset.mem_univ _))
    (trace_single i x).ge) (Finset.singleton_subset_iff.mpr
      ((mem_trace (i := i) (x := x)).1 (cov (Finset.mem_singleton_self x))))

private theorem restrictedDivergence [Nonempty K] (T : DatedTree L) (i : K ↪ L) (x y : K) :
    (restrictedTree T i).divergence x y = T.divergence (i x) (i y) := by
  obtain ⟨hc, hx, hy, hm⟩ := lca_spec T.hierarchy (i x) (i y)
  obtain ⟨ha, hxa, hya, hmin⟩ := lca_spec (restrictedHierarchy T i) x y
  obtain ⟨ho, hsub, least⟩ := originSpec T i _ (mem_family.1 ha).1
  apply congrArg T.date
  apply Finset.Subset.antisymm _ (hm _ ho (mem_trace.1 (hsub hxa))
    (mem_trace.1 (hsub hya)))
  apply least _ hc
  apply hmin _ (mem_family.2 ⟨⟨x, mem_trace.2 hx⟩, _, hc, rfl⟩)
    (mem_trace.2 hx) (mem_trace.2 hy)

variable [Fintype M] [DecidableEq M]

private noncomputable def restrictScenario [Nonempty K] {σ : L → M} (Q : Scenario σ) (i : K ↪ L) :
    Scenario (fun x => σ (i x)) where
  gene := restrictedTree Q.gene i
  species := Q.species
  plant := Q.plant
  geneStem := by
    have mem := (originSpec Q.gene i Finset.univ Finset.univ_nonempty).1
    rcases eq_or_ne (origin Q.gene i Finset.univ) Finset.univ with e | ne
    · exact (congrArg Q.gene.date e).trans_lt Q.geneStem
    · exact (Q.gene.increasing _ mem _ Q.gene.hierarchy.1
        (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, ne⟩)).trans Q.geneStem
  speciesStem := Q.speciesStem
  anchor A := Q.anchor (origin Q.gene i A)
  inSpecies A hA := Q.inSpecies _ (originSpec _ _ A (mem_family.1 hA).1).1
  lower A hA := Q.lower _ (originSpec _ _ A (mem_family.1 hA).1).1
  upper A hA := Q.upper _ (originSpec _ _ A (mem_family.1 hA).1).1
  leafAnchor x := (congrArg Q.anchor (origin_single Q.gene i x)).trans (Q.leafAnchor _)
  leafDate x := (congrArg Q.gene.date (origin_single Q.gene i x)).trans (Q.leafDate _)
  reflectsLeaf A hA time size := by
    have nonempty := (mem_family.1 hA).1
    obtain ⟨member, cover, _⟩ := originSpec Q.gene i A nonempty
    have one := Q.reflectsLeaf _ member time size
    refine le_antisymm (Finset.card_le_one.mpr ?_) nonempty.card_pos
    intro x hx y hy
    exact i.injective (Finset.card_le_one.mp one.le _ (mem_trace.1 (cover hx))
      _ (mem_trace.1 (cover hy)))

/-- **Restricting an explanation.** For a nonempty finite $K$ and an injection $i:K\hookrightarrow
L$, an explanation of $\mathscr G$ restricts to an explanation of $i^*\mathscr G$. Each surviving
cluster keeps the date and reconciliation image of its lowest original representative.

Source: [D. Schaller et al., *Relative timing information and orthology in evolutionary scenarios*
(Corollary 7)][schaller2023relative] (not read; unverified). -/
theorem Partition.Explainable.pull [Nonempty K] {G : Partition L M} (h : G.Explainable)
    (i : K ↪ L) : (G.pull i).Explainable := by
  obtain ⟨Q, hq, heq⟩ := h
  refine ⟨restrictScenario Q i, ⟨(restrictScenario Q i).leafDate, ?_⟩, ?_⟩
  · intro x y
    change G.later.Adj (i x) (i y) ↔ (restrictedTree Q.gene i).divergence x y < _
    rw [restrictedDivergence]
    exact hq.2 _ _
  · intro x y
    change G.equal.Adj (i x) (i y) ↔ x ≠ y ∧ (restrictedTree Q.gene i).divergence x y = _
    rw [restrictedDivergence, heq]
    exact and_congr (not_congr i.injective.eq_iff) Iff.rfl

end Restrict

/-- **Heredity of relaxed explainability.** On a finite nonempty leaf set $L$, $\mathscr G$ has
an explanation if and only if $\mathscr G|_W$ has one for every $\varnothing\ne W\subseteq L$.
The species set is kept fixed and species labels need not be surjective.

Source: [D. Schaller et al., *Relative timing information and orthology in evolutionary scenarios*
(Corollary 7)][schaller2023relative] (not read; unverified). -/
theorem Partition.explainable_iff_all_restrictions {L M : Type} [Fintype L] [Nonempty L]
    [DecidableEq L] [Fintype M] [DecidableEq M] {G : Partition L M} : G.Explainable ↔
      ∀ W : Finset L, W.Nonempty → (G.pull (Function.Embedding.subtype (· ∈ W))).Explainable := by
  constructor
  · intro h W hW
    have hne : Nonempty (↥W) := hW.to_subtype
    exact h.pull _
  · intro h
    exact (h Finset.univ Finset.univ_nonempty).pull
      ⟨fun x : L => ⟨x, Finset.mem_univ x⟩, fun _ _ e => congrArg Subtype.val e⟩

/-- **Informative species triples.** For distinct colors $X,Y,Z$ of genes $x,y,z$, require
$XY\mid Z$ when $xz,yz\in E_<$ but $xy\notin E_<$, or when $xz,yz\notin E_>$ but $xy\in E_>$.

Source: [D. Schaller et al., *Relative timing information and orthology in evolutionary scenarios*
(§§2–3)][schaller2023relative] (not read; unverified). -/
def Partition.required {L M : Type} (G : Partition L M) : Set (Triplet M) :=
  colorTriples G.later G.color ∪ colorTriples (G.later ⊔ G.equal) G.color

/-- **Forbidden species triples.** For distinct colors $X,Y,Z$ of genes $x,y,z$ with
$xz,yz\in E_=$ but $xy\notin E_=$, neither $XZ\mid Y$ nor $YZ\mid X$ may be displayed.
Both orders of each sister pair are included: $XZ\mid Y=ZX\mid Y$ and $YZ\mid X=ZY\mid X$
as rooted tree topologies.

Source: [D. Schaller et al., *Relative timing information and orthology in evolutionary scenarios*
(§§2–3)][schaller2023relative] (not read; unverified). -/
def Partition.forbidden {L M : Type} (G : Partition L M) : Set (Triplet M) :=
  {t | ⟨t.x, t.z, t.y⟩ ∈ colorTriples G.equal G.color ∨
    ⟨t.y, t.z, t.x⟩ ∈ colorTriples G.equal G.color}

/-- **Recognition conditions.** The graphs $G_<$ and $G_=$ are properly colored, the graphs
$G_<$ and $G_>$ have no induced $P_4$, and one species hierarchy $S$ displays every required
triple but no forbidden triple.

Source: [D. Schaller et al., *Relative timing information and orthology in evolutionary scenarios*
(Theorem 10)][schaller2023relative] (not read; unverified). -/
def Partition.Conditions {L M : Type} [Fintype M] (G : Partition L M) : Prop :=
  (∀ x y, (G.later ⊔ G.equal).Adj x y → G.color x ≠ G.color y) ∧
    ¬ (SimpleGraph.pathGraph 4).IsIndContained G.later ∧
    ¬ (SimpleGraph.pathGraph 4).IsIndContained G.prior ∧
    ∃ H, IsHierarchy Finset.univ H ∧ (∀ t ∈ G.required, DisplaysTriplet H t) ∧
      ∀ t ∈ G.forbidden, ¬ DisplaysTriplet H t

/-- **Gene-tree child.** A cluster $B$ is a child of $A$ exactly when $A,B\in T$, $B\subsetneq A$
and no $C\in T$ lies strictly between them. The unary planted stem is suppressed.

Source: [D. Schaller et al., *Relative timing information and orthology in evolutionary scenarios*
(§2)][schaller2023relative] (not read; unverified). -/
def IsChild {L : Type} [Fintype L] [DecidableEq L] (T : DatedTree L) (A B : Finset L) : Prop :=
  A ∈ T.clusters ∧ B ∈ T.clusters ∧ B ⊂ A ∧ ∀ C ∈ T.clusters, ¬ (B ⊂ C ∧ C ⊂ A)

/-- **Horizontal transfer.** For gene clusters $A,C$ with species endpoint clusters $B(A),B(C)$,
$A\to C$ is a transfer exactly when $C$ is a child of $A$ and $B(A)\cap B(C)=\varnothing$.
Disjointness says that the two species locations are incomparable.

Source: [D. Schaller et al., *Relative timing information and orthology in evolutionary scenarios*
(§§2–3)][schaller2023relative] (not read; unverified). -/
def Scenario.IsTransfer {L M : Type} [Fintype L] [DecidableEq L] [Fintype M] [DecidableEq M]
    {σ : L → M} (Q : Scenario σ) (A B : Finset L) : Prop :=
  IsChild Q.gene A B ∧ Disjoint (Q.anchor A) (Q.anchor B)

/-- **Transfer-free witness.** A leaf $x\in A$ witnesses $A$ when the path from $A$ to $x$ has
no transfer edge, i.e. no edge $U\to V$ with $x\in V\subsetneq U\subseteq A$ is a transfer.

Source: [D. Schaller et al., *Relative timing information and orthology in evolutionary scenarios*
(§6)][schaller2023relative] (not read; unverified). -/
def Scenario.Witness {L M : Type} [Fintype L] [DecidableEq L] [Fintype M] [DecidableEq M]
    {σ : L → M} (Q : Scenario σ) (A : Finset L) (x : L) : Prop :=
  x ∈ A ∧ ∀ U V, U ⊆ A → x ∈ V → ¬ Q.IsTransfer U V

/-- **Restricted reconciliation.** Every gene vertex has a transfer-free leaf witness (S4).
If $A$ maps to a species branching vertex $D$, every child maps strictly below $D$ (S5), and
two witnesses $x,y$ satisfy $\operatorname{lca}_T(x,y)=A$ and
$\operatorname{lca}_S(\sigma(x),\sigma(y))=D$ (S6). At a branching vertex the child date is
strictly lower, so containment of its endpoint in $D$ tests descent. The plant is not a
branching vertex and inherits a witness from its only child.

Source: [D. Schaller et al., *Relative timing information and orthology in evolutionary scenarios*
(Theorem 13, §6)][schaller2023relative] (not read; unverified). -/
def Scenario.Restricted {L M : Type} [Fintype L] [DecidableEq L] [Fintype M] [DecidableEq M]
    {σ : L → M} (Q : Scenario σ) : Prop :=
  (∀ A ∈ Q.gene.clusters, ∃ x, Q.Witness A x) ∧
    ∀ A ∈ Q.gene.clusters, 1 < (Q.anchor A).card → Q.gene.date A = Q.species.date (Q.anchor A) →
      (∀ B, IsChild Q.gene A B → Q.anchor B ⊂ Q.anchor A) ∧
      ∃ x y, Q.Witness A x ∧ Q.Witness A y ∧ lcaCluster Q.gene.clusters x y = A ∧
        lcaCluster Q.species.clusters (σ x) (σ y) = Q.anchor A

section Reconciliation

variable {L M : Type} [Fintype L] [DecidableEq L] [Fintype M] [DecidableEq M]

private theorem endpointExists (T : DatedTree L) (S : DatedTree M) (σ : L → M)
    (datesAgree : ∀ x, T.date {x} = S.date {σ x}) {A : Finset L} (ha : A ∈ T.clusters)
    (x : L) (hx : x ∈ A) : ∃ B ∈ S.clusters, σ x ∈ B ∧ S.date B ≤ T.date A ∧
      (∀ C ∈ S.clusters, B ⊂ C → T.date A < S.date C) ∧ ∀ y : L, A = {y} → B = {σ y} := by
  classical
  have hs := S.hierarchy.2.2.1 (σ x) (Finset.mem_univ _)
  have leaf : S.date {σ x} ≤ T.date A := by
    rw [← datesAgree x]
    rcases eq_or_ne {x} A with e | ne
    · exact (congrArg T.date e).le
    · exact (T.increasing _ (T.hierarchy.2.2.1 _ (Finset.mem_univ _)) _ ha
        (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.singleton_subset_iff.mpr hx, ne⟩)).le
  obtain ⟨B, hb, hmax⟩ := Finset.exists_max_image
    (S.clusters.filter fun C => σ x ∈ C ∧ S.date C ≤ T.date A) Finset.card
    ⟨{σ x}, Finset.mem_filter.mpr ⟨hs, Finset.mem_singleton_self _, leaf⟩⟩
  obtain ⟨member, inside, lower⟩ := Finset.mem_filter.mp hb
  refine ⟨B, member, inside, lower, ?_, ?_⟩
  · intro C hc sub
    apply lt_of_not_ge
    intro le
    exact (Finset.card_lt_card sub).not_ge (hmax C
      (Finset.mem_filter.mpr ⟨hc, sub.subset inside, le⟩))
  · rintro y rfl
    obtain rfl := Finset.mem_singleton.mp hx
    by_contra ne
    exact lower.not_gt ((datesAgree x).trans_lt (S.increasing _ hs _ member
      (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.singleton_subset_iff.mpr inside, Ne.symm ne⟩)))

private abbrev Guide (T : DatedTree L) := (A : Finset L) → A ∈ T.clusters → {x // x ∈ A}

private noncomputable def endpoint (T : DatedTree L) (S : DatedTree M) (σ : L → M)
    (hd : ∀ x, T.date {x} = S.date {σ x}) (g : Guide T) (A : Finset L) : Finset M :=
  if ha : A ∈ T.clusters then (endpointExists T S σ hd ha (g A ha) (g A ha).2).choose else ∅

private theorem endpointSpec (T : DatedTree L) (S : DatedTree M) (σ : L → M)
    (hd : ∀ x, T.date {x} = S.date {σ x}) (g : Guide T) {A : Finset L} (ha : A ∈ T.clusters) :
    endpoint T S σ hd g A ∈ S.clusters ∧ σ (g A ha) ∈ endpoint T S σ hd g A ∧
      S.date (endpoint T S σ hd g A) ≤ T.date A ∧
      (∀ C ∈ S.clusters, endpoint T S σ hd g A ⊂ C → T.date A < S.date C) ∧
      ∀ y : L, A = {y} → endpoint T S σ hd g A = {σ y} := by
  simpa only [endpoint, dite_eq_left ha] using (endpointExists T S σ hd ha (g A ha)
    (g A ha).2).choose_spec

private noncomputable def reconcile (T : DatedTree L) (S : DatedTree M) (σ : L → M)
    (hd : ∀ x, T.date {x} = S.date {σ x}) (g : Guide T) : Scenario σ where
  gene := T
  species := S
  plant := max (T.date Finset.univ) (S.date Finset.univ) + 1
  geneStem := (le_max_left ..).trans_lt (lt_add_one _)
  speciesStem := (le_max_right ..).trans_lt (lt_add_one _)
  anchor := endpoint T S σ hd g
  inSpecies _ ha := (endpointSpec T S σ hd g ha).1
  lower _ ha := (endpointSpec T S σ hd g ha).2.2.1
  upper _ ha := (endpointSpec T S σ hd g ha).2.2.2.1
  leafAnchor x := (endpointSpec T S σ hd g (T.hierarchy.2.2.1 x (Finset.mem_univ _))).2.2.2.2 x rfl
  leafDate := hd
  reflectsLeaf A ha time size := by
    obtain ⟨m, singleton⟩ := Finset.card_eq_one.mp size
    have member := (endpointSpec T S σ hd g ha).2.1
    rw [singleton] at member time
    have label := Finset.mem_singleton.mp member
    have same := (hd (g A ha)).trans ((congrArg (fun z => S.date {z}) label).trans time.symm)
    rcases eq_or_ne {(g A ha).val} A with eq | ne
    · exact (congrArg Finset.card eq).symm.trans (Finset.card_singleton _)
    · exact (same.not_lt (T.increasing _ (T.hierarchy.2.2.1 _ (Finset.mem_univ _)) _ ha
        (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.singleton_subset_iff.mpr (g A ha).2, ne⟩))).elim

/-- **Reconciliation along chosen leaf lineages.** Given two dated trees with matching leaf dates
and a representative $g(A)\in A$ at each gene cluster, there is a relaxed reconciliation of
these very trees with $\sigma(g(A))\in B(A)$ for every cluster. Its image is the location at
height $t(A)$ on the species lineage of $g(A)$; the two plants can both have date
$1+\max(t(L),s(M))$.

Source: construction derived here for [D. Schaller et al., *Relative timing information and
orthology in evolutionary scenarios* (§§2–3)][schaller2023relative] (not read; unverified). -/
theorem exists_reconciliation (T : DatedTree L) (S : DatedTree M) (σ : L → M)
    (hd : ∀ x, T.date {x} = S.date {σ x}) (g : (A : Finset L) → A ∈ T.clusters → {x // x ∈ A}) :
    ∃ Q : Scenario σ, Q.gene = T ∧ Q.species = S ∧ ∀ A (ha : A ∈ T.clusters), σ (g A ha) ∈
      Q.anchor A := ⟨reconcile T S σ hd g, rfl, rfl, fun _ ha => (endpointSpec T S σ hd g ha).2.1⟩

end Reconciliation

end Domains.Biology.Phylogenetics.RelativeDivergence
