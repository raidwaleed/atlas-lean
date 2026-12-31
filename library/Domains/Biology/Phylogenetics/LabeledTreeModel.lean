/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Phylogenetics.RobinsonFouldsLCA

/-!
# **Edit distance on node-labeled trees.**

The same hierarchy represents a rooted tree on $L$ and an unrooted tree with one more
leaf, the reference taxon attached to the root. In the unrooted interpretation **every**
cluster indexes one edge, by its side away from that taxon. In particular $L$ indexes the
reference taxon's pendant edge. Internal vertices in both interpretations are precisely
the nonsingleton clusters, including $L$ when it is not a singleton.

The hierarchy, labels, and edits keep their original names.

Source: [S. Briand et al., *A generalized Robinson–Foulds distance for labeled trees*
(Definition 1 and Lemmas 1–5) (not read; unverified)][briand2020labeledRF].
-/

@[expose] public section

namespace WantedExt.Biology.Phylogenetics.LabeledRobinsonFoulds

open MathlibExt.Biology.Phylogenetics.UnrootedTreeCount (UnrootedBinaryTree IsBinaryHierarchy
  clusterSet)
open Cslib.Bioinformatics.Phylogenetics.Splits (IsHierarchy rfDist)
open Domains.Biology.Phylogenetics.RobinsonFouldsLCA (internalClusters)
open scoped ENat

variable {X Λ : Type} [DecidableEq X] {L : Finset X}

-- Clusters give canonical vertex names. There is no label data outside internal vertices.
/-- **Node-labeled phylogenetic tree.** A tree $(H,\lambda)$ consists of a hierarchy $H$ on $L$
and a label function with $\lambda(C)\ne\bot$ exactly for $C\in H$ with $|C|\ge 2$.

Source: [S. Briand et al., *A generalized Robinson–Foulds distance for labeled trees*
(Definition 1 and Lemmas 1–5) (not read; unverified)][briand2020labeledRF]. -/
structure Tree (L : Finset X) (Λ : Type) where
  /-- **Cluster set.** The hierarchy is the finite family $H$.

Source: [S. Briand et al., *A generalized Robinson–Foulds distance for labeled trees*
  (Definition 1) (not read; unverified)][briand2020labeledRF]. -/
  clusters : Finset (Finset X)
  /-- **Hierarchy condition.** The family contains $L$ and every singleton in $L$; each $A\in H$
  is nonempty and contained in $L$. For $A,B\in H$, either $A\subseteq B$, $B\subseteq A$, or
  $A\cap B=\varnothing$.

Source: [S. Briand et al., *A generalized Robinson–Foulds distance for labeled trees*
  (Definition 1) (not read; unverified)][briand2020labeledRF]. -/
  hierarchy : IsHierarchy L clusters
  /-- **Internal label.** The value $\lambda(C)$ is optional.

Source: [S. Briand et al., *A generalized Robinson–Foulds distance for labeled trees*
  (Definition 1) (not read; unverified)][briand2020labeledRF]. -/
  label : Finset X → Option Λ
  /-- **Label support.** $\lambda(C)\ne\bot$ if and only if $C\in H$ and $|C|\ge2$.

Source: [S. Briand et al., *A generalized Robinson–Foulds distance for labeled trees*
  (Definition 1) (not read; unverified)][briand2020labeledRF]. -/
  labeled : ∀ C, label C ≠ none ↔ C ∈ clusters ∧ 2 ≤ C.card

namespace Tree

-- The endpoints of the edge indexed by C are C and its immediate strict superset P.
-- The merged vertex retains P's cluster and label. All other surviving labels stay fixed.
/-- **Contraction.** A nonroot internal cluster $C$ can be deleted when
$\lambda_T(C)=\lambda_T(P)$ for its least strict supercluster $P$. The output satisfies
$H_U=H_T\setminus\{C\}$ and $\lambda_U(D)=\lambda_T(D)$ for $D\ne C$.

Source: [S. Briand et al., *A generalized Robinson–Foulds distance for labeled trees*
(Definition 1 and Lemmas 1–5) (not read; unverified)][briand2020labeledRF]. -/
def Contracts (T : Tree L Λ) (C : Finset X) (U : Tree L Λ) : Prop :=
  C ∈ internalClusters L T.clusters ∧
  (∃ P, IsLeast {D | D ∈ T.clusters ∧ C ⊂ D} P ∧ T.label C = T.label P) ∧
  U.clusters = T.clusters.erase C ∧ ∀ D ≠ C, U.label D = T.label D

-- A flip changes exactly one internal label, with no change of topology.
/-- **Single flip.** The hierarchies agree and $|\{C:\lambda_T(C)\ne\lambda_U(C)\}|=1$.

Source: [S. Briand et al., *A generalized Robinson–Foulds distance for labeled trees*
(Definition 1 and Lemmas 1–5) (not read; unverified)][briand2020labeledRF]. -/
def Flips (T U : Tree L Λ) : Prop :=
  T.clusters = U.clusters ∧ ∃! C, T.label C ≠ U.label C

-- The reverse of a contraction is an extension. The new proper subcluster of P groups
-- at least two but not all of P's former children, with the same label as P.
/-- **Undirected graph of unit edits.** $T\sim U$ when $T\ne U$ and a contraction or single flip
takes one endpoint to the other. Traversing a contraction backwards is an extension.

Source: [S. Briand et al., *A generalized Robinson–Foulds distance for labeled trees*
(Definition 1 and Lemmas 1–5) (not read; unverified)][briand2020labeledRF]. -/
def editGraph (L : Finset X) (Λ : Type) : SimpleGraph (Tree L Λ) :=
  SimpleGraph.fromRel fun T U => (∃ C, T.Contracts C U) ∨ T.Flips U

-- Shortest edit length, with infinity for an unreachable pair.
/-- **Labeled edit distance.** $\delta(T,U)=\inf\{|w|:w\text{ is an edit walk from }T\text{ to
}U\}$. The empty infimum is $\infty$.

Source: [S. Briand et al., *A generalized Robinson–Foulds distance for labeled trees*
(Definition 1 and Lemmas 1–5) (not read; unverified)][briand2020labeledRF]. -/
noncomputable def δ (T U : Tree L Λ) : ℕ∞ := (editGraph L Λ).edist T U

/-- **Bad internal edges.** $B(T,U)=I(T)\setminus H_U$, where $I(T)=\{C\in H_T:|C|\ge2,\;C\ne L\}$
is the proper internal edge set.

Source: [S. Briand et al., *A generalized Robinson–Foulds distance for labeled trees*
(Definition 1 and Lemmas 1–5) (not read; unverified)][briand2020labeledRF]. -/
def badEdges (T U : Tree L Λ) : Finset (Finset X) :=
  internalClusters L T.clusters \ U.clusters

-- S has edges on both sides of the cut at C: a strict descendant edge and an edge
-- outside the descendant branch. Neither witness can be C itself.
/-- **Straddling a cut.** A family $S$ straddles $C$ when both $\exists A\in S,\;A\subsetneq C$
and $\exists B\in S,\;B\not\subseteq C$ hold.

Source: [S. Briand et al., *A generalized Robinson–Foulds distance for labeled trees*
(Definition 1 and Lemmas 1–5) (not read; unverified)][briand2020labeledRF]. -/
def Straddles (S : Finset (Finset X)) (C : Finset X) : Prop :=
  (∃ A ∈ S, A ⊂ C) ∧ ∃ B ∈ S, ¬ B ⊆ C

-- A nonempty connected edge set: it contains every edge separating two of its edges.
/-- **Connected edge family.** A subtree is a nonempty $S\subseteq H_T$ such that $C\in H_T$ and
$S$ straddling $C$ imply $C\in S$.

Source: [S. Briand et al., *A generalized Robinson–Foulds distance for labeled trees*
(Definition 1 and Lemmas 1–5) (not read; unverified)][briand2020labeledRF]. -/
def Subtree (T : Tree L Λ) (S : Finset (Finset X)) : Prop :=
  S.Nonempty ∧ S ⊆ T.clusters ∧ ∀ C ∈ T.clusters, Straddles S C → C ∈ S

-- In a subtree the straddled edges are internal and the others terminal. The terminal
-- edges of a bad subtree are therefore exactly the members of S ∩ U.clusters.
/-- **Bad subtree.** A connected family $S$ is bad relative to $U$ when $\{C\in S:S\text{
straddles }C\}=S\setminus H_U$. Thus its internal edges are bad and its terminal edges are shared.

Source: [S. Briand et al., *A generalized Robinson–Foulds distance for labeled trees*
(Definition 1 and Lemmas 1–5) (not read; unverified)][briand2020labeledRF]. -/
def BadSubtree (T U : Tree L Λ) (S : Finset (Finset X)) : Prop :=
  T.Subtree S ∧ ∀ C ∈ S, Straddles S C ↔ C ∉ U.clusters

end Tree

end WantedExt.Biology.Phylogenetics.LabeledRobinsonFoulds
