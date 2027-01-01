/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Phylogenetics.LabeledTreeModel

/-!
# **Contraction costs for labeled phylogenetic trees.**

For a mixed two-label tree, the minimum number of flips on the way to a star is
$\lceil\operatorname{diam}(T)/2\rceil-1$. Counting label changes between two fixed leaves yields
the lower bound. Flipping a center and merging its neighbors strictly decreases its maximum
internal distance to a leaf. For odd diameter and at least two non-reference leaves there are
exactly two centers, with different labels, and starting from the suitable one gives either label
at the star with that number of flips.

For two labels, contracting a monochromatic bad edge decreases $\delta$ by exactly one.
Cutting at shared splits gives paired maximal bad subtrees. Gluing their greedy reductions
and label matches produces an edit walk of length $d\le2\delta(T,U)$ on arbitrary inputs.
The lower bound counts distinct cluster discrepancies; it does not presume that an optimal
walk preserves shared splits.

Source: [S. Briand et al., *A generalized Robinson–Foulds distance for labeled trees*
(Lemmas 4, 6–7 and Theorems 1–2) (not read; unverified)][briand2020labeledRF].
-/

@[expose] public section

namespace Domains.Biology.Phylogenetics.MixedTreeContraction

open WantedExt.Biology.Phylogenetics.LabeledRobinsonFoulds (Tree)
open Domains.Biology.Phylogenetics.RobinsonFouldsLCA (internalClusters)
open scoped ENat

variable {X Λ : Type} [DecidableEq X] {L : Finset X}

/-- **Flip and contraction counts.** A sequence from $T$ to $U$ with counts $(f,c)$
consists of $f$ single-vertex label changes and $c$ contractions of equally labeled
internal neighbors, with no extensions.

Source: [S. Briand et al., *A generalized Robinson–Foulds distance for labeled trees*
(Definition 1) (not read; unverified)][briand2020labeledRF]. -/
inductive Reduction : Tree L Λ → Tree L Λ → ℕ → ℕ → Prop
  /-- **Empty sequence.** The counts are $(0,0)$.

Source: [S. Briand et al., *A generalized Robinson–Foulds distance for labeled trees*
  (Definition 1 and Lemmas 6–7) (not read; unverified)][briand2020labeledRF]. -/
  | nil (T : Tree L Λ) : Reduction T T 0 0
  /-- **Initial flip.** Prepending a flip adds $(1,0)$ to the counts.

Source: [S. Briand et al., *A generalized Robinson–Foulds distance for labeled trees*
  (Definition 1 and Lemmas 6–7) (not read; unverified)][briand2020labeledRF]. -/
  | flip {T U V : Tree L Λ} {f c : ℕ} (step : T.Flips U) (tail : Reduction U V f c) :
      Reduction T V (f + 1) c
  /-- **Initial contraction.** Prepending a contraction adds $(0,1)$ to the counts.

Source: [S. Briand et al., *A generalized Robinson–Foulds distance for labeled trees*
  (Definition 1 and Lemmas 6–7) (not read; unverified)][briand2020labeledRF]. -/
  | contract {T U V : Tree L Λ} {C : Finset X} {f c : ℕ}
      (step : T.Contracts C U) (tail : Reduction U V f c) : Reduction T V f (c + 1)

private theorem internal_erase {T U : Tree L Λ} {C : Finset X} (h : T.Contracts C U) :
    internalClusters L U.clusters = (internalClusters L T.clusters).erase C := by
  ext A
  unfold internalClusters
  simp [h.2.2.1, and_assoc]

private theorem internal_balance {T U : Tree L Λ} {f c : ℕ} (r : Reduction T U f c) :
    (internalClusters L T.clusters).card = (internalClusters L U.clusters).card + c := by
  induction r with
  | nil => simp
  | flip step _ ih => rwa [step.1]
  | contract step _ ih =>
    have hc := Finset.card_erase_add_one step.1
    rw [← internal_erase step, ih] at hc
    omega

/-- **Number of contractions to a star.** If a sequence of flips and contractions ends
with no proper internal clusters, its contraction count equals the initial number of
internal edges: $c=|E_{\mathrm{int}}(T)|$.

Source: [S. Briand et al., *A generalized Robinson–Foulds distance for labeled trees*
(Lemmas 6–7) (not read; unverified)][briand2020labeledRF]. -/
theorem contractions_to_star {T U : Tree L Λ} {f c : ℕ} (r : Reduction T U f c)
    (star : internalClusters L U.clusters = ∅) : c = (internalClusters L T.clusters).card := by
  simpa [star] using (internal_balance r).symm

/-- **Length of an edit trace.** A reduction using $f$ flips and $c$ contractions gives a walk
of exactly $f+c$ unit edits in the graph defining the labeled edit distance.

Source: [S. Briand et al., *A generalized Robinson–Foulds distance for labeled trees*
(Definition 1) (not read; unverified)][briand2020labeledRF]; derived here. -/
theorem reduction_walk {T U : Tree L Λ} {f c : ℕ} (r : Reduction T U f c) :
    ∃ w : (Tree.editGraph L Λ).Walk T U, w.length = f + c := by
  induction r with
  | nil => exact ⟨.nil, rfl⟩
  | @flip T U V f c step _ ih =>
    obtain ⟨w, hw⟩ := ih
    have ne : T ≠ U := fun h => step.2.exists.elim fun v hv => hv (h ▸ rfl)
    have adj : (Tree.editGraph L Λ).Adj T U := ⟨ne, Or.inl (Or.inr step)⟩
    exact ⟨.cons adj w, by simp [hw, Nat.add_right_comm]⟩
  | @contract T U V C f c step _ ih =>
    obtain ⟨w, hw⟩ := ih
    have ne : T ≠ U := by
      rintro rfl
      have op := Finset.mem_filter.mp step.1
      exact Finset.notMem_erase C T.clusters (step.2.2.1 ▸ op.1)
    have adj : (Tree.editGraph L Λ).Adj T U := ⟨ne, Or.inl (Or.inl ⟨C, step⟩)⟩
    exact ⟨.cons adj w, by simp [hw, Nat.add_assoc]⟩


/-- **Leaf set with reference taxon.** The terminal taxa are $L\cup\{\rho\}$, adding a
distinguished reference leaf.

Source: [S. Briand et al., *A generalized Robinson–Foulds distance for labeled trees*
(Definition 1 and Lemmas 6–7) (not read; unverified)][briand2020labeledRF]. -/
def terminals (L : Finset X) : Finset (Option X) := insert none (L.image some)

/-- **Side of a terminal taxon.** For the split at $C$ the side indicator is
$s_a(C)=\mathbf{1}_{a\in C}$ when $a\in L$, and $s_\rho(C)=0$ for the reference taxon.

Source: [S. Briand et al., *A generalized Robinson–Foulds distance for labeled trees*
(Definition 1 and Lemmas 6–7) (not read; unverified)][briand2020labeledRF]. -/
def leafSide (a : Option X) (C : Finset X) : Bool := a.any (· ∈ C)

/-- **Separating splits.** For positions described by indicators $s,t$, the number of separating
edges of $E$ is $|\{C\in E:s(C)\ne t(C)\}|$.

Source: [S. Briand et al., *A generalized Robinson–Foulds distance for labeled trees*
(Definition 1 and Lemmas 6–7) (not read; unverified)][briand2020labeledRF]. -/
def differentSides (E : Finset (Finset X)) (s t : Finset X → Bool) : ℕ :=
  (E.filter fun C => s C != t C).card

/-- **Diameter in edges.** Write $N(a,b)$ for the number of proper internal splits separating
leaves $a,b$, counting the reference taxon among the leaves. For $|L|\ge2$,
$\operatorname{diam}(T)=\max_{a\ne b}(2+N(a,b))$; the two extra edges are pendant. The single-edge
tree has diameter one.

Source: [S. Briand et al., *A generalized Robinson–Foulds distance for labeled trees*
(Lemmas 6–7) (not read; unverified)][briand2020labeledRF]. -/
def diameter (T : Tree L Λ) : ℕ :=
  if L.card < 2 then 1 else (terminals L).sup fun a => (terminals L).sup fun b =>
    if a = b then 0 else
      2 + differentSides (internalClusters L T.clusters) (leafSide a) (leafSide b)

/-- **Eccentricity of an internal vertex.** $e(v)=1+\max_a N(v,a)$, where $N(v,a)$ counts the
internal splits separating $v$ and leaf $a$. On the split at $C$ the vertex lies on the descendant
side exactly when $v\subseteq C$.

Source: [S. Briand et al., *A generalized Robinson–Foulds distance for labeled trees*
(Definition 1 and Lemmas 6–7) (not read; unverified)][briand2020labeledRF]. -/
def eccentricity (T : Tree L Λ) (v : Finset X) : ℕ :=
  1 + (terminals L).sup fun a => differentSides (internalClusters L T.clusters) (leafSide a)
    (fun C => decide (v ⊆ C))

/-- **Internal centers.** The internal vertices minimizing the greatest number of edges
to any leaf: $\{v:\forall w,\; e(v)\le e(w)\}$, where $v,w$ are internal and
$e(v)=\max_a d(v,a)$.

Source: [S. Briand et al., *A generalized Robinson–Foulds distance for labeled trees*
(Lemmas 6–7) (not read; unverified)][briand2020labeledRF]. -/
def centers (T : Tree L Λ) : Finset (Finset X) :=
  let nodes := T.clusters.filter fun C => 2 ≤ C.card
  nodes.filter fun v => ∀ w ∈ nodes, eccentricity T v ≤ eccentricity T w

/-- **Immediate supercluster.** The parent relation $p(C)=P$ means $P\in H$, $C\subsetneq P$, and
$P\subseteq D$ for every $D\in H$ with $C\subsetneq D$.

Source: [S. Briand et al., *A generalized Robinson–Foulds distance for labeled trees*
(Definition 1 and Lemmas 6–7) (not read; unverified)][briand2020labeledRF]. -/
def parentOf (T : Tree L Λ) (C P : Finset X) : Bool :=
  decide (P ∈ T.clusters ∧ C ⊂ P ∧ ∀ D ∈ T.clusters, C ⊂ D → P ⊆ D)

/-- **Edges at an internal vertex.** The full neighborhood to contract at a center $v$ has
internal edge set $\{C\in I(T):C=v\text{ or }p(C)=v\}$, counting the parent edge only when $v$ is
not the root.

Source: [S. Briand et al., *A generalized Robinson–Foulds distance for labeled trees*
(Definition 1 and Lemmas 6–7) (not read; unverified)][briand2020labeledRF]. -/
def incident (T : Tree L Λ) (v : Finset X) : Finset (Finset X) :=
  (internalClusters L T.clusters).filter fun C => C = v ∨ parentOf T C v

/-- **Mixed internal edges.** Every proper internal cluster has a label distinct from
its immediate strict supercluster's label: $\lambda(C)\ne\lambda(p(C))$.

Source: [S. Briand et al., *A generalized Robinson–Foulds distance for labeled trees*
(Lemmas 6–7) (not read; unverified)][briand2020labeledRF]. -/
def Mixed (T : Tree L Λ) : Prop :=
  ∀ C ∈ internalClusters L T.clusters, ∀ P ∈ T.clusters, parentOf T C P → T.label C ≠ T.label P

/-- **Greedy contraction to a star.** The base run has $(f,c)=(0,0)$ at a star. A round selects a
center $v$, flips it, then removes precisely its nonempty incident internal edge set. If this
takes $k$ contractions, the run has counts $(1+f',k+c')$ for tail counts
$(f',c')$. Every deletion is a legal unit contraction.

Source: [S. Briand et al., *A generalized Robinson–Foulds distance for labeled trees*
(Lemmas 6–7) (not read; unverified)][briand2020labeledRF]. -/
inductive ContractTree : Tree L Λ → Tree L Λ → ℕ → ℕ → Prop
  /-- **Star case.** The empty run on a star has counts $(0,0)$.

Source: [S. Briand et al., *A generalized Robinson–Foulds distance for labeled trees*
  (Definition 1 and Lemmas 6–7) (not read; unverified)][briand2020labeledRF]. -/
  | star {T : Tree L Λ} (stop : internalClusters L T.clusters = ∅) : ContractTree T T 0 0
  /-- **Center round.** A flip followed by $k$ incident contractions adds $(1,k)$.

Source: [S. Briand et al., *A generalized Robinson–Foulds distance for labeled trees*
  (Definition 1 and Lemmas 6–7) (not read; unverified)][briand2020labeledRF]. -/
  | round {T U V W : Tree L Λ} {v : Finset X} {f k c : ℕ} (center : v ∈ centers T)
      (neighbors : (incident T v).Nonempty) (flip : T.Flips U) (atCenter : T.label v ≠ U.label v)
      (collapse : Reduction U V 0 k) (erase : V.clusters = T.clusters \ incident T v)
      (tail : ContractTree V W f c) : ContractTree T W (f + 1) (k + c)

private theorem concatenate {T U V : Tree L Λ} {f k g c : ℕ} (a : Reduction T U f k)
    (b : Reduction U V g c) : Reduction T V (f + g) (k + c) := by
  induction a with
  | nil => simpa using b
  | flip step _ ih => simpa [Nat.add_right_comm] using Reduction.flip step (ih b)
  | contract step _ ih => simpa [Nat.add_right_comm] using Reduction.contract step (ih b)

/-- **Edits in the greedy trace.** Each run with counts $(f,c)$ gives an actual sequence
of those flips and contractions ending at the same star, with $c=|E_{\rm int}(T)|$.

Source: [S. Briand et al., *A generalized Robinson–Foulds distance for labeled trees*
(Lemmas 6–7) (not read; unverified)][briand2020labeledRF]. -/
theorem greedy_edits {T W : Tree L Λ} {f c : ℕ} (run : ContractTree T W f c) :
    Reduction T W f c ∧ internalClusters L W.clusters = ∅ ∧
      c = (internalClusters L T.clusters).card := by
  suffices ends : Reduction T W f c ∧ internalClusters L W.clusters = ∅ from
    ⟨ends.1, ends.2, contractions_to_star ends.1 ends.2⟩
  induction run with
  | star stop => exact ⟨.nil _, stop⟩
  | round _ _ flip _ collapse _ _ ih =>
    exact ⟨.flip flip (by simpa using concatenate collapse ih.1), ih.2⟩


private abbrev Parent (T : Tree L Λ) (D P : Finset X) : Prop :=
  IsLeast {C | C ∈ T.clusters ∧ D ⊂ C} P

private theorem parent_iff {T : Tree L Λ} {D P : Finset X} :
    parentOf T D P ↔ Parent T D P := by
  change decide _ = true ↔ _
  simp only [decide_eq_true_eq, IsLeast, lowerBounds, Set.mem_ofPred_eq, and_assoc]
  exact and_congr_right fun _ => and_congr_right fun _ => ⟨fun h C hc => h C hc.1 hc.2,
    fun h C hc hs => h ⟨hc, hs⟩⟩

private theorem exists_parent (T : Tree L Λ) {D : Finset X}
    (hD : D ∈ internalClusters L T.clusters) : ∃ P, Parent T D P := by
  obtain ⟨hd, _, hne⟩ := Finset.mem_filter.mp hD
  have strict : D ⊂ L := Finset.ssubset_iff_subset_ne.mpr ⟨(T.hierarchy.2.1 D hd).2, hne⟩
  obtain ⟨P, hP, hmin⟩ := (T.clusters.filter (D ⊂ ·)).exists_min_image Finset.card
    ⟨L, Finset.mem_filter.mpr ⟨T.hierarchy.1, strict⟩⟩
  obtain ⟨hp, hs⟩ := Finset.mem_filter.mp hP
  refine ⟨P, ⟨hp, hs⟩, ?_⟩
  intro Q hq
  obtain ⟨x, hx⟩ := (T.hierarchy.2.1 D hd).1
  rcases T.hierarchy.2.2.2 P hp Q hq.1 with pq | qp | dis
  · exact pq
  · exact (Finset.eq_of_subset_of_card_le qp (hmin Q (Finset.mem_filter.mpr hq))).ge
  · exact (Finset.disjoint_left.mp dis (hs.1 hx) (hq.2.1 hx)).elim

private noncomputable def marked (T : Tree L Λ) (a b : Option X) : Finset (Finset X) := by
  classical
  exact (internalClusters L T.clusters).filter fun C => leafSide a C ≠ leafSide b C ∧
    ∃ P, Parent T C P ∧ T.label C ≠ T.label P

private theorem marked_mem {T : Tree L Λ} {a b : Option X} {C : Finset X} :
    C ∈ marked T a b ↔ C ∈ internalClusters L T.clusters ∧ leafSide a C ≠ leafSide b C ∧
    ∃ P, Parent T C P ∧ T.label C ≠ T.label P := by
  classical
  simp [marked]

private theorem parent_after {T U : Tree L Λ} {D P E Q : Finset X} (step : T.Contracts E U)
    (par : Parent T D P) (ep : Parent T E Q) : Parent U D (if P = E then Q else P) := by
  by_cases hpe : P = E
  · subst P
    simp only
    refine ⟨⟨step.2.2.1 ▸ Finset.mem_erase.mpr ⟨ep.1.2.ne.symm, ep.1.1⟩,
      par.1.2.trans ep.1.2⟩, ?_⟩
    intro R hr
    obtain ⟨hne, hm⟩ := Finset.mem_erase.mp (step.2.2.1 ▸ hr.1)
    exact ep.2 ⟨hm, Finset.ssubset_iff_subset_ne.mpr ⟨par.2 ⟨hm, hr.2⟩, hne.symm⟩⟩
  · simp only [ite_eq_right hpe]
    refine ⟨⟨step.2.2.1 ▸ Finset.mem_erase.mpr ⟨hpe, par.1.1⟩, par.1.2⟩, ?_⟩
    intro R hr
    exact par.2 ⟨Finset.mem_of_mem_erase (step.2.2.1 ▸ hr.1), hr.2⟩

private theorem contraction_preserves {T U : Tree L Λ} {E : Finset X} (step : T.Contracts E U)
    (a b : Option X) : marked T a b ⊆ marked U a b := by
  intro C hc
  obtain ⟨hi, sep, P, par, diff⟩ := marked_mem.mp hc
  obtain ⟨Q, ep, eqLab⟩ := step.2.1
  have hce : C ≠ E := by
    rintro rfl
    exact diff (par.unique ep ▸ eqLab)
  have hU : C ∈ internalClusters L U.clusters := by
    obtain ⟨hm, rest⟩ := Finset.mem_filter.mp hi
    exact Finset.mem_filter.mpr ⟨step.2.2.1 ▸ Finset.mem_erase.mpr ⟨hce, hm⟩, rest⟩
  refine marked_mem.mpr ⟨hU, sep, _, parent_after step par ep, ?_⟩
  rw [step.2.2.2 C hce]
  split
  · rename_i he
    subst P
    rw [step.2.2.2 Q ep.1.2.ne.symm, ← eqLab]
    exact diff
  · rename_i he
    rw [step.2.2.2 P he]
    exact diff

private noncomputable def toward (T : Tree L Λ) (v : Finset X) (a : Option X) :
    Finset (Finset X) := by
  classical
  exact (internalClusters L T.clusters).filter fun D =>
    (D = v ∧ leafSide a v = false) ∨ (Parent T D v ∧ leafSide a D = true)

private theorem terminal_some {x : X} : some x ∈ terminals L ↔ x ∈ L := by
  change some x ∈ insert none (L.image some) ↔ _
  simp

private theorem toward_one (T : Tree L Λ) (v : Finset X) (a : Option X) :
    (toward T v a).card ≤ 1 := by
  classical
  apply Finset.card_le_one.mpr
  intro C hc D hd
  unfold toward internalClusters at hc hd
  simp only [Finset.mem_filter] at hc hd
  rcases a with _ | x
  · unfold leafSide at hc hd
    simp only [Option.any, Bool.false_eq_true, and_false, or_false, and_true] at hc hd
    exact hc.2.trans hd.2.symm
  · unfold leafSide at hc hd
    simp only [Option.any, decide_eq_true_eq, decide_eq_false_iff_not] at hc hd
    rcases hc.2 with ⟨rfl, outside⟩ | ⟨cp, xc⟩ <;> rcases hd.2 with ⟨eqD, dx⟩ | ⟨dp, xd⟩
    · exact eqD.symm
    · exact (outside (dp.1.2.1 xd)).elim
    · exact (dx (cp.1.2.1 xc)).elim
    · by_contra ne
      rcases T.hierarchy.2.2.2 C hc.1.1 D hd.1.1 with cd | dc | dis
      · exact dp.1.2.2 (cp.2 ⟨hd.1.1, Finset.ssubset_iff_subset_ne.mpr ⟨cd, ne⟩⟩)
      · exact cp.1.2.2 (dp.2 ⟨hc.1.1, Finset.ssubset_iff_subset_ne.mpr ⟨dc, Ne.symm ne⟩⟩)
      · exact Finset.disjoint_left.mp dis xc xd

private theorem flip_loses_two {T U : Tree L Λ} (flip : T.Flips U) (a b : Option X) :
    (marked T a b).card ≤ (marked U a b).card + 2 := by
  classical
  obtain ⟨topo, v, _, onlyV⟩ := flip
  have incl : marked T a b ⊆ marked U a b ∪ toward T v a ∪ toward T v b := by
    intro D hD
    obtain ⟨hi, sep, P, par, diff⟩ := marked_mem.mp hD
    simp only [Finset.mem_union, toward, Finset.mem_filter]
    by_cases dv : D = v
    · subst v
      cases ha : leafSide a D <;> cases hb : leafSide b D <;> simp_all
    by_cases pv : P = v
    · subst v
      cases ha : leafSide a D <;> cases hb : leafSide b D <;> simp_all
    have dsame : T.label D = U.label D := not_ne_iff.mp fun hd => dv (onlyV D hd)
    have psame : T.label P = U.label P := not_ne_iff.mp fun hp => pv (onlyV P hp)
    have upar : Parent U D P := by simpa [Parent, ← topo] using par
    exact Or.inl (Or.inl (marked_mem.mpr ⟨topo ▸ hi, sep, P, upar, dsame ▸ psame ▸ diff⟩))
  have bound := Finset.card_le_card incl
  have union1 := Finset.card_union_le (marked U a b) (toward T v a)
  have union2 := Finset.card_union_le (marked U a b ∪ toward T v a) (toward T v b)
  have smallA := toward_one T v a
  have smallB := toward_one T v b
  omega

private theorem marked_balance {T U : Tree L Λ} {f c : ℕ} (r : Reduction T U f c) (a b : Option X) :
    (marked T a b).card ≤ 2 * f + (marked U a b).card := by
  induction r with
  | nil => simp
  | flip step _ ih =>
    have loss := flip_loses_two step a b
    omega
  | contract step _ ih => exact (Finset.card_le_card (contraction_preserves step a b)).trans ih

/-- **Diameter lower bound for every reduction.** If all internal edges of $T$ are mixed,
any sequence of flips and contractions taking $T$ to a star uses at least
$\lceil\operatorname{diam}(T)/2\rceil-1$ flips. The bound does not require a greedy sequence.

Source: [S. Briand et al., *A generalized Robinson–Foulds distance for labeled trees*
(Lemmas 6–7) (not read; unverified)][briand2020labeledRF]. -/
theorem diameter_flip_lower_bound {T U : Tree L Λ} {f c : ℕ} (mix : Mixed T)
    (r : Reduction T U f c) (star : internalClusters L U.clusters = ∅) :
    (diameter T + 1) / 2 - 1 ≤ f := by
  classical
  suffices dist : diameter T ≤ 2 + 2 * f by omega
  unfold diameter
  split
  · omega
  apply Finset.sup_le
  intro a ha
  apply Finset.sup_le
  intro b hb
  split
  · omega
  apply Nat.add_le_add_left
  have counted : marked T a b = (internalClusters L T.clusters).filter
      (fun C => leafSide a C != leafSide b C) := by
    ext C
    rw [marked_mem, Finset.mem_filter]
    simp only [bne_iff_ne]
    constructor
    · rintro ⟨hi, sep, _⟩
      exact ⟨hi, sep⟩
    · rintro ⟨hi, sep⟩
      obtain ⟨P, par⟩ := exists_parent T hi
      exact ⟨hi, sep, P, par, mix C hi P par.1.1 (parent_iff.mpr par)⟩
  have balance := marked_balance r a b
  have emptyMark : marked U a b = ∅ := by simp [marked, star]
  rw [emptyMark, counted] at balance
  unfold differentSides
  simpa using balance

private def relabel (T : Tree L Λ) (C : Finset X) (h : C ∈ T.clusters ∧ 2 ≤ C.card)
    (a : Option Λ) (ha : a ≠ none) : Tree L Λ where
  clusters := T.clusters
  hierarchy := T.hierarchy
  label D := if D = C then a else T.label D
  labeled D := by
    split
    · rename_i eqn
      subst D
      exact iff_of_true ha h
    · exact T.labeled D

private theorem relabel_flip {T : Tree L Λ} {C : Finset X} {h : C ∈ T.clusters ∧ 2 ≤ C.card}
    {a : Option Λ} {ha : a ≠ none} (hne : T.label C ≠ a) : T.Flips (relabel T C h a ha) := by
  refine ⟨rfl, C, by simpa [relabel] using hne, ?_⟩
  intro D hd
  by_contra eqn
  simp [relabel, eqn] at hd

private def eraseNode (T : Tree L Λ) (C : Finset X) (h : C ∈ internalClusters L T.clusters) :
    Tree L Λ where
  clusters := T.clusters.erase C
  hierarchy := by
    obtain ⟨_, hc, hL⟩ := Finset.mem_filter.mp h
    refine ⟨Finset.mem_erase.mpr ⟨hL.symm, T.hierarchy.1⟩,
      fun D hd => T.hierarchy.2.1 D (Finset.mem_of_mem_erase hd), ?_, ?_⟩
    · intro x hx
      refine Finset.mem_erase.mpr ⟨?_, T.hierarchy.2.2.1 x hx⟩
      rintro rfl
      simp at hc
    · intro D hd E he
      exact T.hierarchy.2.2.2 D (Finset.mem_of_mem_erase hd) E (Finset.mem_of_mem_erase he)
  label D := if D = C then none else T.label D
  labeled D := by
    by_cases e : D = C
    · simp [e]
    · simp [e, T.labeled]

private theorem delete_if_equal {T : Tree L Λ} {C P : Finset X}
    (h : C ∈ internalClusters L T.clusters) (ep : IsLeast {D | D ∈ T.clusters ∧ C ⊂ D} P)
    (eqLab : T.label C = T.label P) : T.Contracts C (eraseNode T C h) :=
  ⟨h, ⟨P, ep, eqLab⟩, rfl, fun D ne => by simp [eraseNode, ne]⟩


private def edgeRel (T : Tree L Λ) (D : Finset X) (r : Option Λ → Option Λ → Prop) :=
  ∃ P, Parent T D P ∧ r (T.label D) (T.label P)

private theorem moves_edge {T U : Tree L Λ} {C D : Finset X} (step : T.Contracts C U)
    (dc : D ≠ C) {r : Option Λ → Option Λ → Prop} (given : edgeRel T D r) : edgeRel U D r := by
  obtain ⟨P, par, pair⟩ := given
  obtain ⟨Q, ep, eqLab⟩ := step.2.1
  refine ⟨_, parent_after step par ep, ?_⟩
  rw [step.2.2.2 D dc]
  split
  · rename_i eqn
    subst P
    rw [step.2.2.2 Q ep.1.2.ne.symm, ← eqLab]
    exact pair
  · rename_i ne
    rwa [step.2.2.2 P ne]

private theorem collapse_equal_set (H : Finset (Finset X)) (T : Tree L Λ)
    (good : ∀ C ∈ H, C ∈ internalClusters L T.clusters ∧ edgeRel T C Eq) :
    ∃ U k, Reduction T U 0 k ∧ U.clusters = T.clusters \ H ∧
      ∀ D ∉ H, ∀ r : Option Λ → Option Λ → Prop, edgeRel T D r → edgeRel U D r := by
  classical
  induction H using Finset.induction_on generalizing T with
  | empty => exact ⟨T, 0, .nil _, by simp, fun _ _ _ h => h⟩
  | @insert C H fresh ih =>
    obtain ⟨hc, P, par, equal⟩ := good C (Finset.mem_insert_self ..)
    let V := eraseNode T C hc
    have step : T.Contracts C V := delete_if_equal hc par equal
    have remaining : ∀ D ∈ H, D ∈ internalClusters L V.clusters ∧ edgeRel V D Eq := by
      intro D hd
      have dc : D ≠ C := fun e => fresh (e ▸ hd)
      obtain ⟨hin, same⟩ := good D (Finset.mem_insert_of_mem hd)
      refine ⟨?_, moves_edge step dc same⟩
      obtain ⟨hm, rest⟩ := Finset.mem_filter.mp hin
      exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨dc, hm⟩, rest⟩
    obtain ⟨U, k, run, erase, carry⟩ := ih V remaining
    refine ⟨U, k + 1, .contract step run, ?_, ?_⟩
    · rw [erase, step.2.2.1]
      ext D
      simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_insert]
      tauto
    · intro D hd r pair
      have ne : D ≠ C ∧ D ∉ H := by simpa using hd
      exact carry D ne.2 r (moves_edge step ne.1 pair)

private theorem any_incident {T : Tree L Λ} {v : Finset X} (mem : v ∈ T.clusters ∧ 2 ≤ v.card)
    (more : (internalClusters L T.clusters).Nonempty) : (incident T v).Nonempty := by
  obtain ⟨D, hd⟩ := more
  by_cases root : v = L
  · subst v
    obtain ⟨C, hc, best⟩ := (internalClusters L T.clusters).exists_max_image Finset.card ⟨D, hd⟩
    obtain ⟨P, p⟩ := exists_parent T hc
    have eqn : P = L := by
      by_contra ne
      have hp : P ∈ internalClusters L T.clusters := Finset.mem_filter.mpr
        ⟨p.1.1, (Finset.mem_filter.mp hc).2.1.trans (Finset.card_le_card p.1.2.1), ne⟩
      exact (Nat.not_le_of_lt (Finset.card_lt_card p.1.2)) (best _ hp)
    exact ⟨C, Finset.mem_filter.mpr ⟨hc, Or.inr (eqn ▸ parent_iff.mpr p)⟩⟩
  · exact ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨mem.1, mem.2, root⟩, Or.inl rfl⟩⟩

private theorem center_with_incident (T : Tree L Λ)
    (more : (internalClusters L T.clusters).Nonempty) :
    ∃ v ∈ centers T, (incident T v).Nonempty := by
  classical
  obtain ⟨D, hD⟩ := more
  let N := T.clusters.filter fun C => 2 ≤ C.card
  obtain ⟨hDmem, hDsize, _⟩ := Finset.mem_filter.mp hD
  obtain ⟨v, hv, best⟩ :=
    N.exists_min_image (eccentricity T) ⟨D, Finset.mem_filter.mpr ⟨hDmem, hDsize⟩⟩
  exact ⟨v, Finset.mem_filter.mpr ⟨hv, best⟩, any_incident (Finset.mem_filter.mp hv) ⟨D, hD⟩⟩

private theorem bool_partner {a b : Bool} (h : some a ≠ some b) : (!a) = b := by
  cases a <;> cases b <;> simp_all

private theorem one_round {T : Tree L Bool} (mix : Mixed T) (v : Finset X)
    (center : v ∈ centers T) :
    ∃ V U k, T.Flips V ∧ T.label v ≠ V.label v ∧ Reduction V U 0 k ∧
      U.clusters = T.clusters \ incident T v ∧ Mixed U := by
  classical
  have mem := Finset.mem_filter.mp (Finset.mem_filter.mp center).1
  obtain ⟨b, lab⟩ := Option.ne_none_iff_exists'.mp ((T.labeled v).mpr mem)
  let V := relabel T v mem (some (!b)) (by simp)
  have switched : T.label v ≠ some (!b) := by simp [lab]
  have flip : T.Flips V := relabel_flip switched
  have atV : T.label v ≠ V.label v := by simpa [V, relabel] using switched
  have agree : ∀ D ∈ incident T v, D ∈ internalClusters L V.clusters ∧ edgeRel V D Eq := by
    intro D hd
    obtain ⟨hi, touch⟩ := Finset.mem_filter.mp hd
    obtain ⟨P, par⟩ := exists_parent T hi
    have diff := mix D hi P par.1.1 (parent_iff.mpr par)
    obtain ⟨hm, size, _⟩ := Finset.mem_filter.mp hi
    have hasP := (T.labeled P).mpr ⟨par.1.1, size.trans (Finset.card_le_card par.1.2.1)⟩
    have hasD := (T.labeled D).mpr ⟨hm, size⟩
    refine ⟨hi, P, par, ?_⟩
    rcases touch with dv | pv
    · subst v
      obtain ⟨p, pLab⟩ := Option.ne_none_iff_exists'.mp hasP
      simp only [V, relabel, ↓reduceIte, ite_eq_right par.1.2.ne.symm, pLab, Option.some.injEq]
      exact bool_partner (lab ▸ pLab ▸ diff)
    · have eqn := par.unique (parent_iff.mp pv)
      subst P
      obtain ⟨d, dLab⟩ := Option.ne_none_iff_exists'.mp hasD
      simp only [V, relabel, ↓reduceIte, ite_eq_right par.1.2.ne, dLab, Option.some.injEq]
      exact (bool_partner ((lab ▸ dLab ▸ diff).symm)).symm
  obtain ⟨U, k, collapse, erase, carry⟩ := collapse_equal_set (incident T v) V agree
  refine ⟨V, U, k, flip, atV, collapse, erase, ?_⟩
  intro D hd P hp ep
  obtain ⟨hm, rest⟩ := Finset.mem_filter.mp hd
  obtain ⟨hmT, notTouch⟩ := Finset.mem_sdiff.mp (erase ▸ hm)
  have hi : D ∈ internalClusters L T.clusters := Finset.mem_filter.mpr ⟨hmT, rest⟩
  obtain ⟨Q, par⟩ := exists_parent T hi
  have nd : D ≠ v := fun e => notTouch (Finset.mem_filter.mpr ⟨hi, Or.inl e⟩)
  have nq : Q ≠ v := fun e => notTouch
    (Finset.mem_filter.mpr ⟨hi, Or.inr (e ▸ parent_iff.mpr par)⟩)
  have diff := mix D hi Q par.1.1 (parent_iff.mpr par)
  have pair : edgeRel V D Ne := ⟨Q, par, by simpa [V, relabel, nd, nq] using diff⟩
  obtain ⟨R, rp, different⟩ := carry D notTouch Ne pair
  exact rp.unique (parent_iff.mp ep) ▸ different

/-- **Greedy contraction reaches a star.** Every mixed tree with two possible labels admits
a finite sequence that repeatedly flips a center and contracts all its incident internal edges;
the output hierarchy has no proper internal clusters.
In symbols, $\exists\,U,f,c:\;T\xrightarrow[f,c]{\mathrm{greedy}}U \land I(U)=\varnothing$,
where $f,c$ count flips and contractions and $I(U)$ is the set of proper internal clusters.

Source: [S. Briand et al., *A generalized Robinson–Foulds distance for labeled trees*
(Lemmas 6–7) (not read; unverified)][briand2020labeledRF]. -/
theorem exists_greedy_run (T : Tree L Bool) (mix : Mixed T) :
    ∃ U f c, ContractTree T U f c := by
  classical
  by_cases star : internalClusters L T.clusters = ∅
  · exact ⟨T, 0, 0, .star star⟩
  obtain ⟨v, center, neighbors⟩ := center_with_incident T (Finset.nonempty_iff_ne_empty.mpr star)
  obtain ⟨V, U, k, flip, atV, collapse, erase, mixU⟩ := one_round mix v center
  have smaller : U.clusters.card < T.clusters.card := by
    rw [erase]
    apply Finset.card_lt_card
    refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.sdiff_subset, ?_⟩
    obtain ⟨D, hd⟩ := neighbors
    intro eqn
    have hm := (Finset.mem_filter.mp (Finset.mem_filter.mp hd).1).1
    exact (Finset.mem_sdiff.mp (eqn ▸ hm)).2 hd
  obtain ⟨W, f, c, tail⟩ := exists_greedy_run U mixU
  exact ⟨W, f + 1, k + c, .round center neighbors flip atV collapse erase tail⟩
termination_by T.clusters.card

private abbrev cuts (T : Tree L Λ) (v : Finset X) (a : Option X) :=
  (internalClusters L T.clusters).filter fun D => leafSide a D != decide (v ⊆ D)

omit [DecidableEq X] in
private theorem up_bits {T : Tree L Λ} {C P D : Finset X} (p : Parent T C P)
    (mem : D ∈ T.clusters) (ne : D ≠ C) : C ⊆ D ↔ P ⊆ D :=
  ⟨fun c => p.2 ⟨mem, Finset.ssubset_iff_subset_ne.mpr ⟨c, ne.symm⟩⟩, p.1.2.1.trans⟩

private theorem leaf_mono {C D : Finset X} (sub : C ⊆ D) (a : Option X) :
    leafSide a C → leafSide a D := by
  cases a with
  | none => exact id
  | some x => exact fun h => decide_eq_true (sub (of_decide_eq_true h))

private theorem leaf_not_disjoint {C D : Finset X} {a : Option X}
    (hc : leafSide a C) (hd : leafSide a D) : ¬ Disjoint C D := by
  cases a with
  | none => exact Bool.noConfusion hc
  | some x =>
    exact fun dis => Finset.disjoint_left.mp dis
      (of_decide_eq_true hc) (of_decide_eq_true hd)

private theorem cut_mem {T : Tree L Λ} {v D : Finset X} {a : Option X} :
    D ∈ cuts T v a ↔ D ∈ internalClusters L T.clusters ∧ leafSide a D ≠ decide (v ⊆ D) := by
  simp only [Finset.mem_filter, bne_iff_ne]

private theorem near_edge {T : Tree L Λ} {v : Finset X}
    (hv : v ∈ T.clusters ∧ 2 ≤ v.card) {a : Option X} (nz : (cuts T v a).Nonempty) :
    ∃ C P, C ∈ internalClusters L T.clusters ∧ Parent T C P ∧
      ((v = C ∧ leafSide a C = false) ∨ (v = P ∧ leafSide a C = true)) := by
  classical
  obtain ⟨D, hd⟩ := nz
  obtain ⟨hi, sep⟩ := cut_mem.mp hd
  obtain ⟨hdT, _, notRoot⟩ := Finset.mem_filter.mp hi
  by_cases up : leafSide a v = false ∧ v ≠ L
  · have vi : v ∈ internalClusters L T.clusters := Finset.mem_filter.mpr ⟨hv.1, hv.2, up.2⟩
    obtain ⟨P, p⟩ := exists_parent T vi
    exact ⟨v, P, vi, p, Or.inl ⟨rfl, up.1⟩⟩
  have inside : leafSide a D := by
    by_contra! no
    have sub : v ⊆ D := by simpa [no] using sep
    have noV : leafSide a v = false := Bool.eq_false_iff.mpr fun h => by
      have yes := leaf_mono sub a h
      simp_all
    have root : v = L := by_contra fun e => up ⟨noV, e⟩
    exact notRoot (Finset.Subset.antisymm (T.hierarchy.2.1 _ hdT).2 (root ▸ sub))
  have insideV : leafSide a v := by
    by_contra! no
    have root : v = L := by_contra fun e => up ⟨Bool.eq_false_iff.mpr no, e⟩
    exact no (root ▸ leaf_mono (T.hierarchy.2.1 _ hdT).2 a inside)
  have strict : D ⊂ v := by
    have nvd : ¬v ⊆ D := by simpa [inside] using sep
    rcases T.hierarchy.2.2.2 D hdT v hv.1 with dv | vd | dis
    · exact ⟨dv, nvd⟩
    · exact (nvd vd).elim
    · exact (leaf_not_disjoint inside insideV dis).elim
  let H := (internalClusters L T.clusters).filter fun C => C ⊂ v ∧ leafSide a C
  obtain ⟨C, hc, maxC⟩ := H.exists_max_image Finset.card
    ⟨D, Finset.mem_filter.mpr ⟨hi, strict, inside⟩⟩
  obtain ⟨hC, cv, inC⟩ := Finset.mem_filter.mp hc
  obtain ⟨P, par⟩ := exists_parent T hC
  have pv := par.2 (show v ∈ T.clusters ∧ C ⊂ v from ⟨hv.1, cv⟩)
  have eqn : P = v := by
    by_contra neq
    have pl : P ≠ L := fun e => neq (Finset.Subset.antisymm pv (e ▸ (T.hierarchy.2.1 _ hv.1).2))
    have hp : P ∈ internalClusters L T.clusters := Finset.mem_filter.mpr
      ⟨par.1.1, (Finset.mem_filter.mp hC).2.1.trans (Finset.card_le_card par.1.2.1), pl⟩
    have bound := maxC P (Finset.mem_filter.mpr ⟨hp, Finset.ssubset_iff_subset_ne.mpr ⟨pv, neq⟩,
      leaf_mono par.1.2.1 a inC⟩)
    exact (Nat.not_le_of_lt (Finset.card_lt_card par.1.2)) bound
  exact ⟨C, P, hC, par, Or.inr ⟨eqn.symm, inC⟩⟩

private theorem edge_distance {T : Tree L Λ} {C P : Finset X}
    (hi : C ∈ internalClusters L T.clusters)
    (p : Parent T C P) (a : Option X) :
    if leafSide a C then (cuts T P a).card = (cuts T C a).card + 1
    else (cuts T C a).card = (cuts T P a).card + 1 := by
  classical
  have equiv : ∀ D ≠ C, D ∈ cuts T P a ↔ D ∈ cuts T C a := by
    intro D ne
    rw [cut_mem, cut_mem, and_congr_right_iff]
    intro hd
    simp only [up_bits p (Finset.mem_filter.mp hd).1 ne]
  cases side : leafSide a C with
  | true =>
    have cp : C ∉ cuts T C a := by simp [side]
    have pp : C ∈ cuts T P a := by simp [hi, side, p.1.2.2]
    have eqn : cuts T P a = insert C (cuts T C a) := by
      ext D
      by_cases eq : D = C
      · simp [eq, pp]
      · simp [eq, equiv D eq]
    simp [eqn, cp]
  | false =>
    have pp : C ∉ cuts T P a := by simp [side, p.1.2.2]
    have cp : C ∈ cuts T C a := by simp [hi, side]
    have eqn : cuts T C a = insert C (cuts T P a) := by
      ext D
      by_cases eq : D = C
      · simp [eq, cp]
      · simp [eq, equiv D eq]
    simp [eqn, pp]

private theorem cross_distance {T : Tree L Λ} {C P : Finset X}
    (hi : C ∈ internalClusters L T.clusters)
    (p : Parent T C P) {a b : Option X} (inside : leafSide a C) (outside : leafSide b C = false)
    {v : Finset X} (endpt : v = C ∨ v = P) :
    differentSides (internalClusters L T.clusters) (leafSide a) (leafSide b) =
      (cuts T v a).card + (cuts T v b).card := by
  classical
  have dis : Disjoint (cuts T v a) (cuts T v b) := by
    apply Finset.disjoint_left.mpr
    intro D ha hb
    obtain ⟨hm, ad⟩ := cut_mem.mp ha
    have bd := (cut_mem.mp hb).2
    by_cases eqn : D = C
    · subst D
      rcases endpt with rfl | rfl <;> simp_all [p.1.2.2]
    have same : v ⊆ D ↔ C ⊆ D := by
      rcases endpt with rfl | rfl
      · rfl
      · exact (up_bits p (Finset.mem_filter.mp hm).1 eqn).symm
    simp only [same] at ad bd
    rcases T.hierarchy.2.2.2 C (Finset.mem_filter.mp hi).1 D (Finset.mem_filter.mp hm).1
        with cd | dc | sep
    · exact ad (by simp [cd, leaf_mono cd a inside])
    · have ncd : ¬ C ⊆ D := fun h => eqn (Finset.Subset.antisymm dc h)
      have outD : leafSide b D = false := Bool.eq_false_iff.mpr fun h => by
        have inC := leaf_mono dc b h
        simp_all
      exact bd (by simp [ncd, outD])
    · have ncd : ¬ C ⊆ D := fun h =>
        leaf_not_disjoint inside (leaf_mono h a inside) sep
      have outD : leafSide a D = false := Bool.eq_false_iff.mpr fun h =>
        leaf_not_disjoint inside h sep
      exact ad (by simp [ncd, outD])
  rw [← Finset.card_union_of_disjoint dis]
  unfold differentSides
  congr 1
  ext D
  by_cases h : D ∈ internalClusters L T.clusters
  · have notBoth : D ∈ cuts T v a → D ∉ cuts T v b := fun hd => Finset.disjoint_left.mp dis hd
    simp only [Finset.mem_union, Finset.mem_filter, h, true_and, bne_iff_ne] at notBoth ⊢
    cases ha : leafSide a D <;> cases hb : leafSide b D <;> cases e : decide (v ⊆ D) <;> simp_all
  · simp [h]

private abbrev height (T : Tree L Λ) (v : Finset X) :=
  (terminals L).sup fun a => (cuts T v a).card

private theorem farthest (T : Tree L Λ) (v : Finset X) :
    ∃ a ∈ terminals L, (cuts T v a).card = height T v := by
  obtain ⟨a, ha, best⟩ := (terminals L).exists_mem_eq_sup (Finset.insert_nonempty ..)
    (fun a => (cuts T v a).card)
  exact ⟨a, ha, best.symm⟩

private theorem dist_pair_le {T : Tree L Λ} (two : 2 ≤ L.card) {a b : Option X}
    (ha : a ∈ terminals L) (hb : b ∈ terminals L) (ne : a ≠ b) :
    2 + differentSides (internalClusters L T.clusters) (leafSide a) (leafSide b) ≤ diameter T := by
  unfold diameter
  rw [ite_eq_right (Nat.not_lt.mpr two)]
  apply le_trans _ (Finset.le_sup (f := fun a => (terminals L).sup fun b => if a = b then 0 else
    2 + differentSides (internalClusters L T.clusters) (leafSide a) (leafSide b)) ha)
  simpa [ne] using (Finset.le_sup (f := fun b => if a = b then 0 else
    2 + differentSides (internalClusters L T.clusters) (leafSide a) (leafSide b)) hb)

private theorem center_radius {T : Tree L Λ} {v : Finset X} (center : v ∈ centers T) :
    height T v ≤ (diameter T + 1) / 2 - 1 := by
  classical
  obtain ⟨mem, best⟩ := Finset.mem_filter.mp center
  have hv := Finset.mem_filter.mp mem
  obtain ⟨a, ha, far⟩ := farthest T v
  by_cases zero : (cuts T v a).card = 0
  · omega
  obtain ⟨C, P, hi, par, endpt⟩ := near_edge hv (Finset.card_pos.mp (Nat.pos_of_ne_zero zero))
  have hc := Finset.mem_filter.mp hi
  have hL : ¬L.card < 2 :=
    Nat.not_lt.mpr (hc.2.1.trans (Finset.card_le_card (T.hierarchy.2.1 _ hc.1).2))
  have hp : P ∈ T.clusters ∧ 2 ≤ P.card := ⟨par.1.1, hc.2.1.trans (Finset.card_le_card par.1.2.1)⟩
  rcases endpt with ⟨eqC, outA⟩ | ⟨eqP, inA⟩ <;> subst v
  · obtain ⟨b, hb, farB⟩ := farthest T P
    have leP : height T C ≤ height T P := by
      exact Nat.le_of_add_le_add_left (a := 1) (best P (Finset.mem_filter.mpr hp))
    have leC : (cuts T C b).card ≤ height T C := Finset.le_sup (f := fun t => (cuts T C t).card) hb
    have cross := edge_distance hi par b
    cases inB : leafSide b C with
    | false => simp only [inB, Bool.false_eq_true, ↓reduceIte] at cross; omega
    | true =>
      have ne : b ≠ a := fun e => Bool.noConfusion (outA.symm.trans (e ▸ inB))
      have diam := dist_pair_le (T := T) (Nat.le_of_not_lt hL) hb ha ne
      rw [cross_distance hi par inB outA (Or.inl rfl)] at diam
      simp only [inB, ↓reduceIte] at cross
      omega
  · obtain ⟨b, hb, farB⟩ := farthest T C
    have leC : height T P ≤ height T C := by
      exact Nat.le_of_add_le_add_left (a := 1) (best C (Finset.mem_filter.mpr ⟨hc.1, hc.2.1⟩))
    have leP : (cuts T P b).card ≤ height T P := Finset.le_sup (f := fun t => (cuts T P t).card) hb
    have cross := edge_distance hi par b
    cases inB : leafSide b C with
    | true => simp only [inB, ↓reduceIte] at cross; omega
    | false =>
      have ne : a ≠ b := fun e => Bool.noConfusion (inB.symm.trans (e ▸ inA))
      have diam := dist_pair_le (T := T) (Nat.le_of_not_lt hL) ha hb ne
      rw [cross_distance hi par inA inB (Or.inr rfl)] at diam
      simp only [inB, Bool.false_eq_true, ↓reduceIte] at cross
      omega

private theorem after_center {T U : Tree L Λ} {v : Finset X} (mem : v ∈ T.clusters ∧ 2 ≤ v.card)
    (erase : U.clusters = T.clusters \ incident T v) :
    ∃ y, (y ∈ U.clusters ∧ 2 ≤ y.card) ∧ (y = v ∨ Parent T v y) ∧
      ∀ a : Option X, cuts U y a = cuts T v a \ incident T v := by
  classical
  obtain ⟨y, yT, ySize, yn, pos⟩ : ∃ y, y ∈ T.clusters ∧ 2 ≤ y.card ∧ y ∉ incident T v ∧
      (y = v ∨ Parent T v y) := by
    by_cases root : v = L
    · refine ⟨v, mem.1, mem.2, ?_, Or.inl rfl⟩
      intro h
      exact (Finset.mem_filter.mp (Finset.mem_filter.mp h).1).2.2 root
    · obtain ⟨P, par⟩ := exists_parent T (Finset.mem_filter.mpr ⟨mem.1, mem.2, root⟩ :
        v ∈ internalClusters L T.clusters)
      refine ⟨P, par.1.1, mem.2.trans (Finset.card_le_card par.1.2.1), ?_, Or.inr par⟩
      intro h
      rcases (Finset.mem_filter.mp h).2 with eqn | child
      · exact par.1.2.ne eqn.symm
      · exact par.1.2.2 (parent_iff.mp child).1.2.1
  refine ⟨y, ⟨erase ▸ Finset.mem_sdiff.mpr ⟨yT, yn⟩, ySize⟩, pos, ?_⟩
  intro a
  ext D
  rw [Finset.mem_sdiff, cut_mem, cut_mem]
  by_cases h : D ∈ T.clusters ∧ D ∉ incident T v
  · have same : y ⊆ D ↔ v ⊆ D := by
      rcases pos with eqn | par
      · rw [eqn]
      · by_cases dv : D = v
        · have vi : v ∈ internalClusters L T.clusters := Finset.mem_filter.mpr
            ⟨mem.1, mem.2, fun e => par.1.2.2 (e ▸ (T.hierarchy.2.1 _ par.1.1).2)⟩
          exact (h.2 (dv.symm ▸ (Finset.mem_filter.mpr ⟨vi, Or.inl rfl⟩ : v ∈ incident T v))).elim
        · exact (up_bits par h.1 dv).symm
    unfold internalClusters
    simp [erase, same, h.1, h.2]
  · unfold internalClusters
    simp only [erase, Finset.mem_filter, Finset.mem_sdiff, and_assoc]
    tauto

private theorem hit {T : Tree L Λ} {v : Finset X} (mem : v ∈ T.clusters ∧ 2 ≤ v.card)
    {a : Option X} (nz : (cuts T v a).Nonempty) :
    ∃ C ∈ cuts T v a, C ∈ incident T v := by
  obtain ⟨C, P, hi, par, ends⟩ := near_edge mem nz
  rcases ends with ⟨eqn, outA⟩ | ⟨eqn, inA⟩ <;> subst v
  · exact ⟨C, by simp [hi, outA], Finset.mem_filter.mpr ⟨hi, Or.inl rfl⟩⟩
  · exact ⟨C, by simp [hi, inA, par.1.2.2],
      Finset.mem_filter.mpr ⟨hi, Or.inr (parent_iff.mpr par)⟩⟩

private theorem positive_height {T : Tree L Λ} {v : Finset X} (edges : (incident T v).Nonempty) :
    0 < height T v := by
  obtain ⟨C, hc⟩ := edges
  obtain ⟨hi, ends⟩ := Finset.mem_filter.mp hc
  suffices witness : ∃ a ∈ terminals L, C ∈ cuts T v a by
    obtain ⟨a, ha, h⟩ := witness
    exact (Finset.card_pos.mpr ⟨C, h⟩).trans_le (Finset.le_sup (f := fun a => (cuts T v a).card) ha)
  rcases ends with rfl | parent
  · exact ⟨none, Finset.mem_insert_self .., cut_mem.mpr ⟨hi, by
      change false ≠ decide (C ⊆ C)
      simp⟩⟩
  · have par := parent_iff.mp parent
    have prop := T.hierarchy.2.1 _ (Finset.mem_filter.mp hi).1
    obtain ⟨x, hx⟩ := prop.1
    exact ⟨some x, terminal_some.mpr (prop.2 hx), cut_mem.mpr ⟨hi, by
      change decide (x ∈ C) ≠ decide (v ⊆ C)
      simp [hx, par.1.2.2]⟩⟩

private theorem height_decreases {T U : Tree L Λ} {v y : Finset X}
    (mem : v ∈ T.clusters ∧ 2 ≤ v.card) (edges : (incident T v).Nonempty)
    (cutsAfter : ∀ a : Option X, cuts U y a = cuts T v a \ incident T v) :
    height U y < height T v := by
  obtain ⟨a, ha, far⟩ := farthest U y
  rw [← far, cutsAfter]
  by_cases nz : (cuts T v a).Nonempty
  · obtain ⟨C, hc, del⟩ := hit mem nz
    have lt : cuts T v a \ incident T v ⊂ cuts T v a := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.sdiff_subset, ?_⟩
      exact fun eqn => (Finset.mem_sdiff.mp (eqn ▸ hc)).2 del
    exact (Finset.card_lt_card lt).trans_le (Finset.le_sup (f := fun a => (cuts T v a).card) ha)
  · simpa [Finset.not_nonempty_iff_eq_empty.mp nz] using positive_height edges

private theorem greedy_upper {T U : Tree L Λ} {f c : ℕ} (run : ContractTree T U f c) :
    ∀ w ∈ T.clusters, 2 ≤ w.card → f ≤ height T w := by
  induction run with
  | star => simp
  | @round T V Y W v f k c center edges flip atCenter collapse erase tail ih =>
    obtain ⟨mem, best⟩ := Finset.mem_filter.mp center
    obtain ⟨y, yU, _, after⟩ := after_center (Finset.mem_filter.mp mem) erase
    have drop := height_decreases (Finset.mem_filter.mp mem) edges after
    have tailBound := ih y yU.1 yU.2
    intro w hw size
    have minH : height T v ≤ height T w := Nat.le_of_add_le_add_left (a := 1)
      (best w (Finset.mem_filter.mpr ⟨hw, size⟩))
    omega

/-- **Optimal greedy contraction.** For a mixed tree every completed greedy trace to a star uses
exactly $\lceil\operatorname{diam}(T)/2\rceil-1$ flips and one contraction per internal edge.

Source: [S. Briand et al., *A generalized Robinson–Foulds distance for labeled trees*
(Lemmas 6–7) (not read; unverified)][briand2020labeledRF]. -/
theorem greedy_exact_counts {T U : Tree L Λ} {f c : ℕ} (mix : Mixed T)
    (run : ContractTree T U f c) :
    f = (diameter T + 1) / 2 - 1 ∧ c = (internalClusters L T.clusters).card := by
  obtain ⟨edits, star, count⟩ := greedy_edits run
  refine ⟨le_antisymm ?_ (diameter_flip_lower_bound mix edits star), count⟩
  cases run with
  | star => exact Nat.zero_le _
  | round center edges flip atV collapse erase tail =>
    have mem := Finset.mem_filter.mp (Finset.mem_filter.mp center).1
    exact (greedy_upper (.round center edges flip atV collapse erase tail) _ mem.1 mem.2).trans
      (center_radius center)

private theorem keep_label {T U : Tree L Λ} {f k : ℕ} (r : Reduction T U f k) (z : f = 0) :
    ∀ D ∈ U.clusters, D ∈ T.clusters ∧ U.label D = T.label D := by
  induction r with
  | nil => exact fun _ hd => ⟨hd, rfl⟩
  | flip => omega
  | contract step _ ih =>
    intro D hd
    obtain ⟨hm, eqn⟩ := ih z D hd
    obtain ⟨ne, before⟩ := Finset.mem_erase.mp (step.2.2.1 ▸ hm)
    exact ⟨before, eqn.trans (step.2.2.2 D ne)⟩

private def toggle (a : Option Bool) := a.map Bool.not

private theorem toggled {a b : Option Bool} (ha : a ≠ none) (hb : b ≠ none) (diff : a ≠ b) :
    b = toggle a := by
  obtain ⟨a, rfl⟩ := Option.ne_none_iff_exists'.mp ha
  obtain ⟨b, rfl⟩ := Option.ne_none_iff_exists'.mp hb
  exact congrArg some (bool_partner diff).symm

private theorem centered_run (T : Tree L Bool) (mix : Mixed T) (v : Finset X)
    (center : v ∈ centers T) :
    ∃ U f c, ContractTree T U f c ∧ U.label L = toggle^[f] (T.label v) := by
  classical
  obtain ⟨inside, best⟩ := Finset.mem_filter.mp center
  have mem := Finset.mem_filter.mp inside
  by_cases star : internalClusters L T.clusters = ∅
  · have root : v = L := by
      by_contra ne
      have bad : v ∈ internalClusters L T.clusters := Finset.mem_filter.mpr ⟨mem.1, mem.2, ne⟩
      simp [star] at bad
    exact ⟨T, 0, 0, .star star, congrArg T.label root.symm⟩
  have edges := any_incident mem (Finset.nonempty_iff_ne_empty.mpr star)
  obtain ⟨V, Y, k, flip, atV, collapse, erase, mixY⟩ := one_round mix v center
  obtain ⟨y, yT, pos, after⟩ := after_center mem erase
  have ycenter : y ∈ centers Y := by
    obtain ⟨W, g, n, tail⟩ := exists_greedy_run Y mixY
    have count := (greedy_exact_counts mix (.round center edges flip atV collapse erase tail)).1
    have drop := height_decreases mem edges after
    have rad := center_radius center
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_filter.mpr yT, ?_⟩
    intro w hw
    have wmem := Finset.mem_filter.mp hw
    have lower := greedy_upper tail _ wmem.1 wmem.2
    change 1 + height Y y ≤ 1 + height Y w
    omega
  have nextLab : Y.label y = toggle (T.label v) := by
    obtain ⟨_, same⟩ := keep_label collapse rfl y yT.1
    rw [same]
    have full := (T.labeled v).mpr mem
    rcases pos with eqn | par
    · subst y
      exact toggled full ((V.labeled v).mpr (flip.1 ▸ mem)) atV
    · have neq : v ≠ L := fun eqn => par.1.2.2 (eqn ▸ (T.hierarchy.2.1 _ par.1.1).2)
      have vi : v ∈ internalClusters L T.clusters := Finset.mem_filter.mpr ⟨mem.1, mem.2, neq⟩
      have old := mix v vi y par.1.1 (parent_iff.mpr par)
      have keep : T.label y = V.label y := not_ne_iff.mp fun diff =>
        par.1.2.ne (flip.2.unique atV diff)
      rw [← keep]
      exact toggled full
        ((T.labeled y).mpr ⟨par.1.1, mem.2.trans (Finset.card_le_card par.1.2.1)⟩) old
  have smaller : Y.clusters.card < T.clusters.card := by
    rw [erase]
    apply Finset.card_lt_card
    refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.sdiff_subset, ?_⟩
    obtain ⟨D, hD⟩ := edges
    have hm := (Finset.mem_filter.mp (Finset.mem_filter.mp hD).1).1
    exact fun eqn => (Finset.mem_sdiff.mp (eqn ▸ hm)).2 hD
  obtain ⟨W, f, c, tail, color⟩ := centered_run Y mixY y ycenter
  exact ⟨W, f+1, k+c, .round center edges flip atV collapse erase tail, by
    simpa [Function.iterate_succ_apply, nextLab] using color⟩
termination_by T.clusters.card

private theorem second_center {T : Tree L Bool} (mix : Mixed T) (two : 2 ≤ L.card)
    (odd : diameter T % 2 = 1) {v : Finset X} (center : v ∈ centers T) :
    ∃ u ∈ centers T, T.label v ≠ T.label u ∧ (Parent T v u ∨ Parent T u v) := by
  classical
  obtain ⟨mem, best⟩ := Finset.mem_filter.mp center
  have inside := Finset.mem_filter.mp mem
  obtain ⟨W, f, k, run⟩ := exists_greedy_run T mix
  have exactF := (greedy_exact_counts mix run).1
  have lower := greedy_upper run v inside.1 inside.2
  have upper := center_radius center
  obtain ⟨a, ha, far⟩ := farthest T v
  have nontriv : 2 ≤ diameter T := by
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (show 0 < L.card by omega)
    have dist := dist_pair_le (T := T) two (a := none) (b := some x)
      (Finset.mem_insert_self ..) (terminal_some.mpr hx) (by simp)
    omega
  have nz : (cuts T v a).Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨C, P, hi, p, ends⟩ := near_edge inside nz
  have diff := mix C hi P p.1.1 (parent_iff.mpr p)
  have hc := Finset.mem_filter.mp hi
  have hp : P ∈ T.clusters ∧ 2 ≤ P.card := ⟨p.1.1, hc.2.1.trans (Finset.card_le_card p.1.2.1)⟩
  suffices other : ∃ u, (u ∈ T.clusters ∧ 2 ≤ u.card) ∧ height T u ≤ height T v ∧
      T.label v ≠ T.label u ∧ (Parent T v u ∨ Parent T u v) by
    obtain ⟨u, hm, le, color⟩ := other
    exact ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr hm,
      fun w hw => (Nat.add_le_add_left le 1).trans (best w hw)⟩, color⟩
  rcases ends with ⟨eqC, outA⟩ | ⟨eqP, inA⟩ <;> subst v
  · refine ⟨P, hp, ?_, diff, Or.inl p⟩
    obtain ⟨b, hb, farB⟩ := farthest T P
    have leC : (cuts T C b).card ≤ height T C := Finset.le_sup (f := fun t => (cuts T C t).card) hb
    have cross := edge_distance hi p b
    cases inB : leafSide b C with
    | false => simp only [inB, Bool.false_eq_true, ↓reduceIte] at cross; omega
    | true =>
      have ne : b ≠ a := fun e => Bool.noConfusion (outA.symm.trans (e ▸ inB))
      have diam := dist_pair_le (T := T) two hb ha ne
      rw [cross_distance hi p inB outA (Or.inl rfl)] at diam
      simp only [inB, ↓reduceIte] at cross
      omega
  · refine ⟨C, ⟨hc.1, hc.2.1⟩, ?_, diff.symm, Or.inr p⟩
    obtain ⟨b, hb, farB⟩ := farthest T C
    have leP : (cuts T P b).card ≤ height T P := Finset.le_sup (f := fun t => (cuts T P t).card) hb
    have cross := edge_distance hi p b
    cases inB : leafSide b C with
    | true => simp only [inB, ↓reduceIte] at cross; omega
    | false =>
      have ne : a ≠ b := fun e => Bool.noConfusion (inB.symm.trans (e ▸ inA))
      have diam := dist_pair_le (T := T) two ha hb ne
      rw [cross_distance hi p inA inB (Or.inr rfl)] at diam
      simp only [inB, Bool.false_eq_true, ↓reduceIte] at cross
      omega

/-- **Choice of final label at odd diameter.** For a mixed two-label tree with odd diameter
and at least two non-reference leaves, either label $b$ can be realized at the star using
exactly $\lceil\operatorname{diam}(T)/2\rceil-1$ flips and one contraction per internal edge.

Source: [S. Briand et al., *A generalized Robinson–Foulds distance for labeled trees*
(Lemmas 6–7) (not read; unverified)][briand2020labeledRF]. -/
theorem odd_star_label {T : Tree L Bool} (mix : Mixed T) (two : 2 ≤ L.card)
    (odd : diameter T % 2 = 1) (b : Bool) : ∃ U,
    ContractTree T U ((diameter T + 1) / 2 - 1) (internalClusters L T.clusters).card ∧
      U.label L = some b := by
  classical
  have root : L ∈ T.clusters.filter (fun C => 2 ≤ C.card) :=
    Finset.mem_filter.mpr ⟨T.hierarchy.1, two⟩
  obtain ⟨v, mem, best⟩ := (T.clusters.filter fun C => 2 ≤ C.card).exists_min_image
    (eccentricity T) ⟨L, root⟩
  have center : v ∈ centers T := Finset.mem_filter.mpr ⟨mem, best⟩
  obtain ⟨u, centerU, diff, _⟩ := second_center mix two odd center
  obtain ⟨V, f, c, rV, labV⟩ := centered_run T mix v center
  obtain ⟨U, g, k, rU, labU⟩ := centered_run T mix u centerU
  obtain ⟨eqF, eqC⟩ := greedy_exact_counts mix rV
  obtain ⟨eqG, eqK⟩ := greedy_exact_counts mix rU
  rw [eqF, eqC] at rV
  rw [eqG, eqK] at rU
  have inj : Function.Injective toggle := by
    intro a b eqn
    cases a <;> cases b <;> simp_all [toggle]
  have different : V.label L ≠ U.label L := by
    rw [labV, labU, eqF, eqG]
    exact fun h => diff (inj.iterate _ h)
  obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.mp ((V.labeled L).mpr ⟨V.hierarchy.1, two⟩)
  obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.mp ((U.labeled L).mpr ⟨U.hierarchy.1, two⟩)
  by_cases e : x = b
  · exact ⟨V, rV, e ▸ hx⟩
  · refine ⟨U, rU, ?_⟩
    cases b <;> cases x <;> cases y <;> simp_all

private theorem cuts_injective {T : Tree L Λ} {v w : Finset X} (a : Option X)
    (hv : v ∈ T.clusters ∧ 2 ≤ v.card) (hw : w ∈ T.clusters ∧ 2 ≤ w.card)
    (eqn : cuts T v a = cuts T w a) : v = w := by
  have bits {D : Finset X} (hi : D ∈ internalClusters L T.clusters) : v ⊆ D ↔ w ⊆ D := by
    have same := Finset.ext_iff.mp eqn D
    rw [cut_mem, cut_mem] at same
    cases e : leafSide a D <;> simp_all
    tauto
  apply Finset.Subset.antisymm
  · by_cases root : w = L
    · simpa [root] using (T.hierarchy.2.1 _ hv.1).2
    · exact (bits (Finset.mem_filter.mpr ⟨hw.1, hw.2, root⟩)).mpr le_rfl
  · by_cases root : v = L
    · simpa [root] using (T.hierarchy.2.1 _ hw.1).2
    · exact (bits (Finset.mem_filter.mpr ⟨hv.1, hv.2, root⟩)).mp le_rfl

private theorem no_other {T : Tree L Bool} {C P : Finset X} (cCenter : C ∈ centers T)
    (pCenter : P ∈ centers T) (par : Parent T C P) : centers T = {C, P} := by
  classical
  obtain ⟨hc, cbest⟩ := Finset.mem_filter.mp cCenter
  obtain ⟨hp, pbest⟩ := Finset.mem_filter.mp pCenter
  have cm := Finset.mem_filter.mp hc
  have pm := Finset.mem_filter.mp hp
  have same : height T C = height T P := Nat.add_left_cancel (n := 1)
    (le_antisymm (cbest P hp) (pbest C hc))
  have hi : C ∈ internalClusters L T.clusters := Finset.mem_filter.mpr
    ⟨cm.1, cm.2, fun root => par.1.2.2 (root ▸ (T.hierarchy.2.1 _ pm.1).2)⟩
  ext w
  simp only [Finset.mem_insert, Finset.mem_singleton]
  refine ⟨fun center => ?_, fun h => h.elim (fun e => e ▸ cCenter) (fun e => e ▸ pCenter)⟩
  obtain ⟨hw, wbest⟩ := Finset.mem_filter.mp center
  have wm := Finset.mem_filter.mp hw
  have common : height T w = height T C := Nat.add_left_cancel (n := 1)
    (le_antisymm (wbest C hc) (cbest w hw))
  by_cases wc : w ⊆ C
  · left
    obtain ⟨a, ha, far⟩ := farthest T C
    have outA : leafSide a C = false := by
      apply Bool.eq_false_iff.mpr
      intro inA
      have cross := edge_distance hi par a
      have lim : (cuts T P a).card ≤ height T P :=
        Finset.le_sup (f := fun a => (cuts T P a).card) ha
      simp only [inA, ↓reduceIte] at cross
      omega
    have incl : cuts T C a ⊆ cuts T w a := by
      intro D h
      obtain ⟨di, ad⟩ := cut_mem.mp h
      apply cut_mem.mpr
      refine ⟨di, ?_⟩
      by_cases cd : C ⊆ D
      · simpa [cd, wc.trans cd] using ad
      by_cases wd : w ⊆ D
      · obtain ⟨x, hx⟩ := (T.hierarchy.2.1 _ wm.1).1
        rcases T.hierarchy.2.2.2 C cm.1 D (Finset.mem_filter.mp di).1 with sub | dc | dis
        · exact (cd sub).elim
        · have inD : leafSide a D := by simpa [cd] using ad
          have impossible := leaf_mono dc a inD
          simp_all
        · exact (Finset.disjoint_left.mp dis (wc hx) (wd hx)).elim
      · simpa [cd, wd] using ad
    apply cuts_injective a wm cm
    apply (Finset.eq_of_subset_of_card_le incl _).symm
    have limit : (cuts T w a).card ≤ height T w :=
      Finset.le_sup (f := fun a => (cuts T w a).card) ha
    omega
  · right
    obtain ⟨b, hb, far⟩ := farthest T P
    have inB : leafSide b C := by
      by_contra ne
      have outside := Bool.eq_false_iff.mpr ne
      have cross := edge_distance hi par b
      have lim : (cuts T C b).card ≤ height T C :=
        Finset.le_sup (f := fun b => (cuts T C b).card) hb
      simp only [outside, Bool.false_eq_true, ↓reduceIte] at cross
      omega
    have incl : cuts T P b ⊆ cuts T w b := by
      intro D h
      obtain ⟨di, bd⟩ := cut_mem.mp h
      refine cut_mem.mpr ⟨di, ?_⟩
      have small : D ⊆ C := by
        rcases T.hierarchy.2.2.2 C cm.1 D (Finset.mem_filter.mp di).1 with cd | dc | dis
        · by_cases e : D = C
          · exact e.le
          have pd := (up_bits par (Finset.mem_filter.mp di).1 e).mp cd
          exact (bd (by simp [pd, leaf_mono cd b inB])).elim
        · exact dc
        · have nb := Bool.eq_false_iff.mpr fun h => leaf_not_disjoint inB h dis
          have np : ¬P ⊆ D :=
            fun pd => leaf_not_disjoint inB (leaf_mono (par.1.2.1.trans pd) b inB) dis
          exact (bd (by simp [nb, np])).elim
      have wd : ¬w ⊆ D := fun wD => wc (wD.trans small)
      have pd : ¬P ⊆ D := fun pD => par.1.2.2 (pD.trans small)
      simpa [wd, pd] using bd
    apply cuts_injective b wm pm
    apply (Finset.eq_of_subset_of_card_le incl _).symm
    have limit : (cuts T w b).card ≤ height T w :=
      Finset.le_sup (f := fun b => (cuts T w b).card) hb
    omega

/-- **Two centers of an odd-diameter mixed tree.** In a mixed tree with odd diameter and
at least two non-reference taxa there are exactly two centers, and their labels are different:
$\exists\,u,v:\;\operatorname{centers}(T)=\{u,v\}\ \land\ \lambda(u)\ne\lambda(v)$.

Source: [S. Briand et al., *A generalized Robinson–Foulds distance for labeled trees*
(Lemmas 6–7) (not read; unverified)][briand2020labeledRF]. -/
theorem odd_centers {T : Tree L Bool} (mix : Mixed T) (two : 2 ≤ L.card)
    (odd : diameter T % 2 = 1) : ∃ u v, centers T = {u, v} ∧ T.label u ≠ T.label v := by
  have root : L ∈ T.clusters.filter (fun C => 2 ≤ C.card) :=
    Finset.mem_filter.mpr ⟨T.hierarchy.1, two⟩
  obtain ⟨v, mem, best⟩ := (T.clusters.filter fun C => 2 ≤ C.card).exists_min_image
    (eccentricity T) ⟨L, root⟩
  have cv : v ∈ centers T := Finset.mem_filter.mpr ⟨mem, best⟩
  obtain ⟨u, cu, diff, adj | adj⟩ := second_center mix two odd cv
  · exact ⟨v, u, no_other cv cu adj, diff⟩
  · exact ⟨u, v, no_other cu cv adj, diff.symm⟩

/-- **Minimum flip count for contraction to a star.** For a mixed tree with two available labels,
the minimum over flip-and-contraction sequences ending at a star is
$\lceil\operatorname{diam}(T)/2\rceil-1$. A greedy sequence attains it and uses one contraction
for each internal edge of the original tree.

Source: [S. Briand et al., *A generalized Robinson–Foulds distance for labeled trees*
(Lemmas 6–7, Theorem 1) (not read; unverified)][briand2020labeledRF]. -/
theorem optimal_contraction (T : Tree L Bool) (mix : Mixed T) :
    IsLeast {f | ∃ U c, Reduction T U f c ∧ internalClusters L U.clusters = ∅}
      ((diameter T + 1) / 2 - 1) ∧ ∃ U, ContractTree T U ((diameter T + 1) / 2 - 1)
        (internalClusters L T.clusters).card := by
  obtain ⟨U, f, c, run⟩ := exists_greedy_run T mix
  obtain ⟨flips, cons⟩ := greedy_exact_counts mix run
  obtain ⟨edits, star, _⟩ := greedy_edits run
  refine ⟨⟨⟨U, c, flips ▸ edits, star⟩, ?_⟩, U, flips ▸ cons ▸ run⟩
  rintro g ⟨V, k, r, hv⟩
  exact diameter_flip_lower_bound mix r hv

open WantedExt.Biology.Phylogenetics.LabeledRobinsonFoulds.Tree (δ editGraph)

/-- **Disagreements of labeled clusters.** $D(T,U)=\{C\in H_T\cup
H_U:\lambda_T(C)\ne\lambda_U(C)\}$, treating an absent internal label as an additional symbol.

Source: [S. Briand et al., *A generalized Robinson–Foulds distance for labeled trees*
(Definition 1) (not read; unverified)][briand2020labeledRF]; derived here. -/
noncomputable def disagreements (T U : Tree L Λ) : Finset (Finset X) := by
  classical
  exact (T.clusters ∪ U.clusters).filter fun C => T.label C ≠ U.label C

private theorem mem_iff {T U : Tree L Λ} {C : Finset X} :
    C ∈ disagreements T U ↔ T.label C ≠ U.label C := by
  classical
  unfold disagreements
  simp only [Finset.mem_filter, Finset.mem_union, and_iff_right_iff_imp]
  intro h
  by_cases ht : T.label C = none
  · exact Or.inr (((U.labeled C).mp (fun hu => h (ht.trans hu.symm))).1)
  · exact Or.inl (((T.labeled C).mp ht).1)

private theorem triangle (T U V : Tree L Λ) :
    (disagreements T V).card ≤ (disagreements T U).card + (disagreements U V).card := by
  apply le_trans (Finset.card_le_card (t := disagreements T U ∪ disagreements U V) ?_)
    (Finset.card_union_le _ _)
  intro C hc
  simp only [Finset.mem_union, mem_iff]
  by_contra! eqs
  exact (mem_iff.mp hc) (eqs.1.trans eqs.2)

private theorem step_coord {T U : Tree L Λ}
    (h : (∃ C, T.Contracts C U) ∨ T.Flips U) :
    ∃ C, ∀ B ≠ C, T.label B = U.label B := by
  rcases h with ⟨C, con⟩ | ⟨_, C, _, onlyC⟩
  · exact ⟨C, fun B hb => (con.2.2.2 B hb).symm⟩
  · exact ⟨C, fun B hb => not_ne_iff.mp fun e => hb (onlyC B e)⟩

private theorem step_card {T U : Tree L Λ} (h : (editGraph L Λ).Adj T U) :
    (disagreements T U).card ≤ 1 := by
  obtain ⟨C, hC⟩ : ∃ C, ∀ B ≠ C, T.label B = U.label B := by
    rcases h.2 with fwd | bwd
    · exact step_coord fwd
    · obtain ⟨C, hc⟩ := step_coord bwd
      exact ⟨C, fun B hb => (hc B hb).symm⟩
  apply Finset.card_le_one.mpr
  intro A ha B hb
  have ea : A = C := by_contra fun hne => mem_iff.mp ha (hC A hne)
  have eb : B = C := by_contra fun hne => mem_iff.mp hb (hC B hne)
  exact ea.trans eb.symm

/-- **Cluster disagreements lower-bound edit distance.** For labeled trees on the same
leaf set, $|D(T,U)|\leq\delta(T,U)$, even if the edit path deletes shared clusters
and later recreates them.

Source: [S. Briand et al., *A generalized Robinson–Foulds distance for labeled trees*
(Definition 1) (not read; unverified)][briand2020labeledRF]; derived here. -/
theorem disagreement_bound (T U : Tree L Λ) : (disagreements T U).card ≤ δ T U := by
  apply le_iInf
  intro w
  apply Nat.cast_le.mpr
  induction w with
  | nil =>
    unfold disagreements
    simp
  | @cons A B V e _ ih =>
    have tri := triangle A B V
    have single := step_card e
    simp only [SimpleGraph.Walk.length_cons]
    omega


/-- **Contractible bad edges.** $H(T,U)=\{C\in B(T,U):\lambda_T(C)=\lambda_T(p(C))\}$. Each of
these bad edges is immediately contractible.

Source: [S. Briand et al., *A generalized Robinson–Foulds distance for labeled trees*
(Lemma 4) (not read; unverified)][briand2020labeledRF]. -/
noncomputable def monochromeBad (T U : Tree L Λ) : Finset (Finset X) := by
  classical
  exact (T.badEdges U).filter fun C => ∃ P ∈ T.clusters, parentOf T C P ∧ T.label C = T.label P

/-- **Mixed bad edges.** Each internal edge present only in $T$ has endpoints of distinct
labels: $\lambda_T(C)\ne\lambda_T(P)$ for every bad cluster $C$ and its parent $P$.

Source: [S. Briand et al., *A generalized Robinson–Foulds distance for labeled trees*
(Lemmas 4, 6–7) (not read; unverified)][briand2020labeledRF]. -/
def BadMixed (T U : Tree L Λ) : Prop :=
  ∀ C ∈ T.badEdges U, ∀ P, parentOf T C P → T.label C ≠ T.label P

private theorem precontract (T U : Tree L Λ) : ∃ V, Reduction T V 0 (monochromeBad T U).card ∧
    V.clusters = T.clusters \ monochromeBad T U ∧ BadMixed V U := by
  classical
  let H := monochromeBad T U
  have good : ∀ C ∈ H, C ∈ internalClusters L T.clusters ∧ edgeRel T C Eq := by
    intro C hc
    obtain ⟨bad, P, _, ep, equal⟩ := Finset.mem_filter.mp hc
    exact ⟨(Finset.mem_sdiff.mp bad).1, P, parent_iff.mp ep, equal⟩
  obtain ⟨V, k, r, erase, carry⟩ := collapse_equal_set H T good
  have sub : H ⊆ internalClusters L T.clusters := fun C h => (good C h).1
  have rem : internalClusters L V.clusters = internalClusters L T.clusters \ H := by
    ext C
    unfold internalClusters
    simp only [erase, Finset.mem_sdiff, Finset.mem_filter]
    tauto
  have correct := internal_balance r
  rw [rem, Finset.card_sdiff_of_subset sub] at correct
  have size := Finset.card_le_card sub
  have eqn : k = H.card := by omega
  refine ⟨V, eqn ▸ r, erase, ?_⟩
  intro C bad P ep
  obtain ⟨hm, absent⟩ := Finset.mem_sdiff.mp bad
  obtain ⟨hi, notDeleted⟩ := Finset.mem_sdiff.mp (rem ▸ hm)
  obtain ⟨Q, par⟩ := exists_parent T hi
  have ne : T.label C ≠ T.label Q := fun same => notDeleted (Finset.mem_filter.mpr
    ⟨Finset.mem_sdiff.mpr ⟨hi, absent⟩, Q, par.1.1, parent_iff.mpr par, same⟩)
  obtain ⟨R, rp, diff⟩ := carry C notDeleted Ne ⟨Q, par, ne⟩
  exact rp.unique (parent_iff.mp ep) ▸ diff

private theorem pre_good {T U V : Tree L Λ} (erase : V.clusters = T.clusters \ monochromeBad T U) :
    ∀ {C}, C ∈ U.clusters → (C ∈ V.clusters ↔ C ∈ T.clusters) := by
  classical
  intro C hc
  have ne : C ∉ monochromeBad T U := fun h =>
    (Finset.mem_sdiff.mp (Finset.mem_filter.mp h).1).2 hc
  simp [erase, ne]

private theorem same_bad {T U V W : Tree L Λ} (sub : V.clusters ⊆ T.clusters)
    (erase : W.clusters = U.clusters \ monochromeBad U T) : V.badEdges W = V.badEdges U := by
  ext C
  change C ∈ internalClusters L V.clusters \ W.clusters ↔
    C ∈ internalClusters L V.clusters \ U.clusters
  rw [Finset.mem_sdiff, Finset.mem_sdiff, and_congr_right_iff]
  intro hc
  exact not_congr (pre_good erase (sub (Finset.mem_filter.mp hc).1))

/-- **First contraction phase on both inputs.** Each tree admits a contraction-only trace deleting
exactly its initially bad equal-label edges, in $|H|$ contractions for the corresponding edge set
$H$. The two reduced trees have only mixed bad edges. Their shared splits are unchanged.

Source: [S. Briand et al., *A generalized Robinson–Foulds distance for labeled trees*
(Lemma 4 and Theorem 2) (not read; unverified)][briand2020labeledRF]. -/
theorem reduce_monochrome_bad (T U : Tree L Λ) : ∃ V W,
    Reduction T V 0 (monochromeBad T U).card ∧ Reduction U W 0 (monochromeBad U T).card ∧
    V.clusters = T.clusters \ monochromeBad T U ∧ W.clusters = U.clusters \ monochromeBad U T ∧
    V.clusters ∩ W.clusters = T.clusters ∩ U.clusters ∧ BadMixed V W ∧ BadMixed W V := by
  obtain ⟨V, left, lv, mxL⟩ := precontract T U
  obtain ⟨W, right, rwc, mxR⟩ := precontract U T
  have subL : V.clusters ⊆ T.clusters := lv ▸ Finset.sdiff_subset
  have subR : W.clusters ⊆ U.clusters := rwc ▸ Finset.sdiff_subset
  refine ⟨V, W, left, right, lv, rwc, ?_, ?_, ?_⟩
  · ext C
    simp only [Finset.mem_inter]
    exact ⟨fun h => ⟨subL h.1, subR h.2⟩, fun h =>
      ⟨(pre_good lv h.2).mpr h.1, (pre_good rwc h.1).mpr h.2⟩⟩
  · intro C h
    exact mxL C ((same_bad subL rwc) ▸ h)
  · intro C h
    exact mxR C ((same_bad subR lv) ▸ h)

/-- **Internal edges of bad subtrees after precontraction.** Within any bad subtree of a reduced
tree, each internal edge $C$ has a different label from its parent $P$. This needs no maximality
assumption on the subtree.

Source: [S. Briand et al., *A generalized Robinson–Foulds distance for labeled trees*
(Theorem 2) (not read; unverified)][briand2020labeledRF]. -/
theorem mixed_inside_bad_subtree {T U : Tree L Λ} (mixed : BadMixed T U) {S : Finset (Finset X)}
    (sub : T.BadSubtree U S) {C P : Finset X} (hc : C ∈ S) (mid : Tree.Straddles S C)
    (ep : parentOf T C P) : T.label C ≠ T.label P := by
  have contained := sub.1.2.1
  have bad := (sub.2 C hc).mp mid
  obtain ⟨⟨A, ha, small⟩, B, hb, outside⟩ := mid
  have plus := Finset.card_lt_card small
  have positive := Finset.card_pos.mpr (T.hierarchy.2.1 A (contained ha)).1
  have ne : C ≠ L := fun e => outside (e ▸ (T.hierarchy.2.1 B (contained hb)).2)
  apply mixed C (Finset.mem_sdiff.mpr ⟨?_, bad⟩) P ep
  exact Finset.mem_filter.mpr ⟨contained hc, by omega, ne⟩

omit [DecidableEq X] in
private theorem tree_ext {T U : Tree L Λ} (cl : T.clusters = U.clusters)
    (lab : ∀ C, T.label C = U.label C) : T = U := by
  cases T
  cases U
  simp_all only [Tree.mk.injEq]
  exact ⟨trivial, funext lab⟩

private theorem star_shape {T : Tree L Λ} (star : internalClusters L T.clusters = ∅) :
    T.clusters = insert L (L.image ({·})) := by
  ext C
  rw [Finset.mem_insert, Finset.mem_image]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · by_cases root : C = L
    · exact Or.inl root
    right
    have small : C.card < 2 := by
      by_contra! large
      have hd : C ∈ internalClusters L T.clusters := Finset.mem_filter.mpr ⟨h, large, root⟩
      simp [star] at hd
    obtain ⟨ne, sub⟩ := T.hierarchy.2.1 C h
    have pos := Finset.card_pos.mpr ne
    obtain ⟨x, eqn⟩ := Finset.card_eq_one.mp (show C.card = 1 by omega)
    exact ⟨x, sub (eqn ▸ Finset.mem_singleton_self x), eqn.symm⟩
  · rcases h with rfl | ⟨x, hx, rfl⟩
    · exact T.hierarchy.1
    · exact T.hierarchy.2.2.1 x hx

private theorem star_agree {T U : Tree L Λ} (sT : internalClusters L T.clusters = ∅)
    (sU : internalClusters L U.clusters = ∅) :
    (T.label L = U.label L → T = U) ∧ (T.label L ≠ U.label L → T.Flips U) := by
  have absent {W : Tree L Λ} (s : internalClusters L W.clusters = ∅) (C : Finset X) (hn : C ≠ L) :
      W.label C = none := by
    by_contra ne
    obtain ⟨mem, size⟩ := (W.labeled C).mp ne
    have hc : C ∈ internalClusters L W.clusters := Finset.mem_filter.mpr ⟨mem, size, hn⟩
    simp [s] at hc
  have topo := (star_shape sT).trans (star_shape sU).symm
  have fixed (C : Finset X) (ne : C ≠ L) := (absent sT C ne).trans (absent sU C ne).symm
  constructor
  · intro root
    apply tree_ext topo
    intro C
    by_cases e : C = L
    · simpa [e] using root
    · exact fixed C e
  · exact fun root => ⟨topo, L, root, fun C diff => by_contra fun ne => diff (fixed C ne)⟩

private theorem diam_cap (T : Tree L Λ) :
    diameter T ≤ (internalClusters L T.clusters).card + 2 := by
  unfold diameter
  split
  · omega
  apply Finset.sup_le
  intro a ha
  apply Finset.sup_le
  intro b hb
  split
  · omega
  have cap := Finset.card_filter_le (s := internalClusters L T.clusters)
    (p := fun C => leafSide a C != leafSide b C)
  unfold differentSides
  omega

private theorem flip_adj {T U : Tree L Λ} (flip : T.Flips U) : (editGraph L Λ).Adj T U :=
  ⟨fun eqn => flip.2.exists.elim fun _C ne => ne (eqn ▸ rfl), Or.inl (Or.inr flip)⟩

private theorem joined_walk {T U A B : Tree L Λ} {f g k m s : ℕ}
    (left : ContractTree T A f k) (right : ContractTree U B g m)
    (join : (A = B ∧ s = 0) ∨ (A.Flips B ∧ s = 1)) :
    ∃ w : (editGraph L Λ).Walk T U, w.length = k + m + f + g + s := by
  obtain ⟨wl, hl⟩ := reduction_walk (greedy_edits left).1
  obtain ⟨wr, hr⟩ := reduction_walk (greedy_edits right).1
  rcases join with ⟨rfl, rfl⟩ | ⟨flip, rfl⟩
  · exact ⟨wl.append wr.reverse, by simp [hl, hr]; omega⟩
  · exact ⟨wl.append (.cons (flip_adj flip) wr.reverse), by simp [hl, hr]; omega⟩

private abbrev E (T : Tree L Λ) := (internalClusters L T.clusters).card
private abbrev phi (T : Tree L Λ) := (diameter T + 1) / 2 - 1

private theorem stitch {T U : Tree L Bool} (mT : Mixed T) (mU : Mixed U) (two : 2 ≤ L.card)
    (edges : 0 < E T + E U) : ∃ A B s,
    ContractTree T A (phi T) (E T) ∧ ContractTree U B (phi U) (E U) ∧
    ((A = B ∧ s = 0) ∨ (A.Flips B ∧ s = 1)) ∧ phi T + phi U + s ≤ E T + E U := by
  classical
  obtain ⟨A, left⟩ := (optimal_contraction T mT).2
  obtain ⟨B, right⟩ := (optimal_contraction U mU).2
  have stA := (greedy_edits left).2.1
  have stB := (greedy_edits right).2.1
  have ct : diameter T ≤ E T + 2 := diam_cap T
  have cu : diameter U ≤ E U + 2 := diam_cap U
  have pt : phi T ≤ E T := by unfold phi; omega
  have pu : phi U ≤ E U := by unfold phi; omega
  by_cases same : A.label L = B.label L
  · exact ⟨A, B, 0, left, right, Or.inl ⟨(star_agree stA stB).1 same, rfl⟩, by omega⟩
  by_cases slack : phi T + phi U < E T + E U
  · exact ⟨A, B, 1, left, right, Or.inr ⟨(star_agree stA stB).2 same, rfl⟩, by omega⟩
  by_cases et : 0 < E T
  · obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.mp ((B.labeled L).mpr ⟨B.hierarchy.1, two⟩)
    have odd : diameter T % 2 = 1 := by unfold phi at slack pu; omega
    obtain ⟨A', left', agree⟩ := odd_star_label mT two odd b
    have eqn := (star_agree (greedy_edits left').2.1 stB).1 (agree.trans hb.symm)
    exact ⟨A', B, 0, left', right, Or.inl ⟨eqn, rfl⟩, by omega⟩
  · obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.mp ((A.labeled L).mpr ⟨A.hierarchy.1, two⟩)
    have odd : diameter U % 2 = 1 := by unfold phi at slack pt; omega
    obtain ⟨B', right', agree⟩ := odd_star_label mU two odd a
    have eqn := (star_agree stA (greedy_edits right').2.1).1 (ha.trans agree.symm)
    exact ⟨A, B', 0, left, right', Or.inl ⟨eqn, rfl⟩, by omega⟩

private theorem bad_le_disagreement (T U : Tree L Λ) :
    ((T.badEdges U).card + (U.badEdges T).card : ℕ) ≤ (disagreements T U).card := by
  classical
  have inclusion (A B : Tree L Λ) {D : Finset X} (hd : D ∈ A.badEdges B) :
      A.label D ≠ B.label D := by
    obtain ⟨hi, absent⟩ := Finset.mem_sdiff.mp hd
    obtain ⟨hm, size, _⟩ := Finset.mem_filter.mp hi
    have ha := (A.labeled D).mpr ⟨hm, size⟩
    have hb : B.label D = none := by_contra fun ne => absent (((B.labeled D).mp ne).1)
    exact hb ▸ ha
  have inc : T.badEdges U ∪ U.badEdges T ⊆ disagreements T U := by
    intro D hd
    apply mem_iff.mpr
    rcases Finset.mem_union.mp hd with direct | rev
    · exact inclusion T U direct
    · exact (inclusion U T rev).symm
  have dis : Disjoint (T.badEdges U) (U.badEdges T) := by
    apply Finset.disjoint_left.mpr
    intro D hd hu
    exact (Finset.mem_sdiff.mp hd).2 (Finset.mem_filter.mp (Finset.mem_sdiff.mp hu).1).1
  rw [← Finset.card_union_of_disjoint dis]
  exact Finset.card_le_card inc

private theorem bad_count_lower (T U : Tree L Λ) :
    ((T.badEdges U).card + (U.badEdges T).card : ℕ) ≤ δ T U :=
  (Nat.cast_le.mpr (bad_le_disagreement T U)).trans (disagreement_bound T U)

private theorem post_card {T V : Tree L Λ} {k : ℕ} (r : Reduction T V 0 k) : E T = E V + k :=
  internal_balance r

/-- **Approximation with all internal splits bad.** Suppose $T,U$ share no internal split and at
least one has an internal edge. Delete every contractible bad edge on both sides. The resulting
mixed trees reduce greedily to stars; match their labels with at most one flip and reverse the
second side. The entire edit walk has length at most $2\delta(T,U)$, including both initial
contraction phases. The reference taxon is in addition to at least two other leaves.

Source: [S. Briand et al., *A generalized Robinson–Foulds distance for labeled trees*
(Lemma 4 and Theorem 2) (not read; unverified)][briand2020labeledRF]; single-component case. -/
theorem all_bad_approx (T U : Tree L Bool) (two : 2 ≤ L.card)
    (leftBad : T.badEdges U = internalClusters L T.clusters)
    (rightBad : U.badEdges T = internalClusters L U.clusters)
    (positive : 0 < (internalClusters L T.clusters).card + (internalClusters L U.clusters).card) :
    ∃ V W A B f g k m s, Reduction T V 0 (monochromeBad T U).card ∧
      Reduction U W 0 (monochromeBad U T).card ∧ V.clusters = T.clusters \ monochromeBad T U ∧
      W.clusters = U.clusters \ monochromeBad U T ∧ ContractTree V A f k ∧ ContractTree W B g m ∧
      ((A = B ∧ s = 0) ∨ (A.Flips B ∧ s = 1)) ∧ ∃ w : (editGraph L Bool).Walk T U,
        w.length = (monochromeBad T U).card + (monochromeBad U T).card + k + m + f + g + s ∧
        (w.length : ℕ∞) ≤ 2 * δ T U := by
  classical
  obtain ⟨V, W, lv, rwc, eraseL, eraseR, _, mixV, mixW⟩ := reduce_monochrome_bad T U
  have tomix {S Z S₀ Z₀ : Tree L Bool} (subS : S.clusters ⊆ S₀.clusters)
      (subZ : Z.clusters ⊆ Z₀.clusters) (allB : S₀.badEdges Z₀ = internalClusters L S₀.clusters)
      (badM : BadMixed S Z) : Mixed S := by
    intro D hi P hp par
    obtain ⟨hd, prop⟩ := Finset.mem_filter.mp hi
    have hb : D ∈ S₀.badEdges Z₀ := allB ▸ Finset.mem_filter.mpr ⟨subS hd, prop⟩
    exact badM D (Finset.mem_sdiff.mpr ⟨hi, fun h => (Finset.mem_sdiff.mp hb).2 (subZ h)⟩) P par
  have subL : V.clusters ⊆ T.clusters := eraseL ▸ Finset.sdiff_subset
  have subR : W.clusters ⊆ U.clusters := eraseR ▸ Finset.sdiff_subset
  have mv := tomix subL subR leftBad mixV
  have mw := tomix subR subL rightBad mixW
  have balanceL := post_card lv
  have balanceR := post_card rwc
  have data : ∃ A B f g k m s, ContractTree V A f k ∧ ContractTree W B g m ∧
      ((A = B ∧ s = 0) ∨ (A.Flips B ∧ s = 1)) ∧
      (monochromeBad T U).card + (monochromeBad U T).card + k + m + f + g + s ≤
        2 * (E T + E U) := by
    by_cases remains : 0 < E V + E W
    · obtain ⟨A, B, s, rV, rW, join, cost⟩ := stitch mv mw two remains
      exact ⟨A, B, _, _, _, _, s, rV, rW, join, by omega⟩
    · have sv := Finset.card_eq_zero.mp (show E V = 0 by omega)
      have sw := Finset.card_eq_zero.mp (show E W = 0 by omega)
      change 0 < E T + E U at positive
      by_cases agree : V.label L = W.label L
      · exact ⟨V, W, 0, 0, 0, 0, 0, .star sv, .star sw, Or.inl ⟨(star_agree sv sw).1 agree, rfl⟩,
          by omega⟩
      · exact ⟨V, W, 0, 0, 0, 0, 1, .star sv, .star sw, Or.inr ⟨(star_agree sv sw).2 agree, rfl⟩,
          by omega⟩
  obtain ⟨A, B, f, g, k, m, s, rV, rW, join, bound⟩ := data
  obtain ⟨preL, hl⟩ := reduction_walk lv
  obtain ⟨preR, hr⟩ := reduction_walk rwc
  obtain ⟨middle, hm⟩ := joined_walk rV rW join
  let w := preL.append (middle.append preR.reverse)
  have len : w.length =
      (monochromeBad T U).card + (monochromeBad U T).card + k + m + f + g + s := by
    simp only [w, SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_reverse, hm, hl, hr]
    omega
  have low := bad_count_lower T U
  rw [leftBad, rightBad] at low
  refine ⟨V, W, A, B, f, g, k, m, s, lv, rwc, eraseL, eraseR, rV, rW, join, w, len, ?_⟩
  rw [len]
  exact (Nat.cast_le.mpr bound).trans (by simpa using mul_le_mul_right low (2 : ℕ∞))

/-! ### Splicing edits on the two sides of a fixed internal split -/

private abbrev Slice (L C : Finset X) := {T : Tree L Bool // C ∈ internalClusters L T.clusters}

private noncomputable def boundary {C : Finset X} (A : Slice L C) : Finset X :=
  Classical.choose (exists_parent A.1 A.2)

private theorem boundary_parent {C : Finset X} (A : Slice L C) : Parent A.1 C (boundary A) :=
  Classical.choose_spec (exists_parent A.1 A.2)

omit [DecidableEq X] in
private theorem inner_or_outer {C D : Finset X} (different : D ≠ C) : D ⊂ C ∨ ¬D ⊆ C := by
  classical
  by_cases sub : D ⊆ C
  · exact Or.inl (Finset.ssubset_iff_subset_ne.mpr ⟨sub, different⟩)
  · exact Or.inr sub

private def seamClusters {C : Finset X} (A B : Slice L C) : Finset (Finset X) :=
  A.1.clusters.filter (· ⊂ C) ∪ B.1.clusters.filter (fun D => ¬D ⊆ C)

private theorem seam_mem {C D : Finset X} {A B : Slice L C} : D ∈ seamClusters A B ↔
    (D ∈ A.1.clusters ∧ D ⊂ C) ∨ (D ∈ B.1.clusters ∧ ¬D ⊆ C) := by
  simp only [seamClusters, Finset.mem_union, Finset.mem_filter]

private theorem cross_laminar {C D E : Finset X} (B : Slice L C) (dc : D ⊂ C)
    (he : E ∈ B.1.clusters) (outside : ¬ E ⊆ C) : D ⊆ E ∨ Disjoint D E := by
  rcases B.1.hierarchy.2.2.2 C (Finset.mem_filter.mp B.2).1 E he with ce | ec | dis
  · exact Or.inl (dc.1.trans ce)
  · exact (outside ec).elim
  · exact Or.inr (dis.mono_left dc.1)

private def seam {C : Finset X} (A B : Slice L C) : Tree L Bool where
  clusters := seamClusters A B
  hierarchy := by
    have cut := Finset.mem_filter.mp A.2
    have proper : C ⊂ L := Finset.ssubset_iff_subset_ne.mpr ⟨(A.1.hierarchy.2.1 C cut.1).2, cut.2.2⟩
    refine ⟨seam_mem.mpr (Or.inr ⟨B.1.hierarchy.1, proper.2⟩), ?_, ?_, ?_⟩
    · intro D hd
      rcases seam_mem.mp hd with ⟨hm, _⟩ | ⟨hm, _⟩
      · exact A.1.hierarchy.2.1 D hm
      · exact B.1.hierarchy.2.1 D hm
    · intro x hx
      have ne : {x} ≠ C := fun eqn => by simpa [← eqn] using cut.2.1
      rcases inner_or_outer ne with sub | out
      · exact seam_mem.mpr (Or.inl ⟨A.1.hierarchy.2.2.1 x hx, sub⟩)
      · exact seam_mem.mpr (Or.inr ⟨B.1.hierarchy.2.2.1 x hx, out⟩)
    · intro D hd E he
      rcases seam_mem.mp hd with ⟨dm, di⟩ | ⟨dm, do'⟩ <;>
        rcases seam_mem.mp he with ⟨em, ei⟩ | ⟨em, eo⟩
      · exact A.1.hierarchy.2.2.2 D dm E em
      · exact (cross_laminar B di em eo).elim Or.inl (fun h => Or.inr (Or.inr h))
      · exact (cross_laminar B ei dm do').elim (fun h => Or.inr (Or.inl h))
          (fun h => Or.inr (Or.inr h.symm))
      · exact B.1.hierarchy.2.2.2 D dm E em
  label D := if D ⊂ C then A.1.label D else if D = C then none else B.1.label D
  labeled D := by
    rw [seam_mem]
    by_cases di : D ⊂ C
    · simp [di, di.1, A.1.labeled]
    by_cases eqn : D = C
    · simp [eqn]
    have out : ¬D ⊆ C := fun sub => di (Finset.ssubset_iff_subset_ne.mpr ⟨sub, eqn⟩)
    simp [di, eqn, out, B.1.labeled]

private theorem seam_in {C D : Finset X} (A B : Slice L C) (di : D ⊂ C) :
    (seam A B).label D = A.1.label D := by simp [seam, di]

private theorem seam_out {C D : Finset X} (A B : Slice L C) (out : ¬D ⊆ C) :
    (seam A B).label D = B.1.label D := by
  have ne : D ≠ C := fun eqn => out eqn.le
  have ns : ¬D ⊂ C := fun h => out h.1
  simp [seam, ne, ns]

private theorem boundary_mem {C : Finset X} (A B : Slice L C) :
    boundary B ∈ (seam A B).clusters ∧ 2 ≤ (boundary B).card :=
  ⟨seam_mem.mpr (Or.inr ⟨(boundary_parent B).1.1, (boundary_parent B).1.2.2⟩),
    (Finset.mem_filter.mp B.2).2.1.trans (Finset.card_le_card (boundary_parent B).1.2.1)⟩

private theorem has_cut_color {C : Finset X} (A : Slice L C) : A.1.label C ≠ none :=
  (A.1.labeled C).mpr ⟨(Finset.mem_filter.mp A.2).1, (Finset.mem_filter.mp A.2).2.1⟩

private noncomputable def follow {C : Finset X} (A B : Slice L C) : Tree L Bool :=
  relabel (seam A B) (boundary B) (boundary_mem A B) (A.1.label C) (has_cut_color A)

private theorem follow_at {C : Finset X} (A B : Slice L C) :
    (follow A B).label (boundary B) = A.1.label C := by simp [follow, relabel]

private theorem follow_else {C D : Finset X} (A B : Slice L C) (ne : D ≠ boundary B) :
    (follow A B).label D = (seam A B).label D := by simp [follow, relabel, ne]

private theorem follow_eq {C : Finset X} (A B : Slice L C)
    (eqn : A.1.label C = B.1.label (boundary B)) :
    follow A B = seam A B := by
  apply tree_ext (T := follow A B) (U := seam A B) rfl
  intro D
  by_cases ne : D = boundary B
  · subst D
    rw [follow_at, seam_out A B (boundary_parent B).1.2.2, eqn]
  · exact follow_else A B ne

private theorem seam_deletion {C : Finset X} (A : Slice L C) {V : Tree L Bool}
    (drop : A.1.Contracts C V) : seam A A = V := by
  apply tree_ext
  · ext D
    change D ∈ seamClusters A A ↔ D ∈ V.clusters
    rw [seam_mem, drop.2.2.1, Finset.mem_erase]
    by_cases eqn : D = C
    · simp [eqn]
    rcases inner_or_outer eqn with sub | out
    · simp [sub, sub.1, eqn]
    · have ns : ¬D ⊂ C := fun h => out h.1
      simp [out, eqn, ns]
  · intro D
    by_cases eqn : D = C
    · subst D
      have gone : V.label C = none := by_contra fun h =>
        Finset.notMem_erase C A.1.clusters (drop.2.2.1 ▸ ((V.labeled C).mp h).1)
      simp [seam, gone]
    rw [drop.2.2.2 _ eqn]
    rcases inner_or_outer eqn with sub | out
    · exact seam_in _ _ sub
    · exact seam_out _ _ out

private theorem follow_in {C D : Finset X} (A B : Slice L C) (sub : D ⊂ C) :
    (follow A B).label D = A.1.label D := by
  have ne : D ≠ boundary B := fun e => (boundary_parent B).1.2.2 (e ▸ sub.1)
  rw [follow_else A B ne, seam_in _ _ sub]

private theorem touch_in {C D P : Finset X} (A B : Slice L C) (dm : D ∈ A.1.clusters)
    (sub : D ⊂ C) (par : Parent A.1 D P) :
    P ⊆ C ∧ Parent (seam A B) D (if P = C then boundary B else P) := by
  have pc := par.2 (show C ∈ A.1.clusters ∧ D ⊂ C from ⟨(Finset.mem_filter.mp A.2).1, sub⟩)
  have covers {R : Finset X} (hr : R ∈ B.1.clusters) (out : ¬R ⊆ C) (dr : D ⊂ R) : C ⊂ R := by
    rcases B.1.hierarchy.2.2.2 C (Finset.mem_filter.mp B.2).1 R hr with cr | rc | dis
    · exact ⟨cr, out⟩
    · exact (out rc).elim
    · obtain ⟨x, hx⟩ := (A.1.hierarchy.2.1 D dm).1
      exact (Finset.disjoint_left.mp dis (sub.1 hx) (dr.1 hx)).elim
  refine ⟨pc, ?_⟩
  by_cases eqn : P = C
  · subst P
    simp only
    refine ⟨⟨(boundary_mem A B).1, sub.trans (boundary_parent B).1.2⟩, ?_⟩
    intro R hr
    rcases seam_mem.mp hr.1 with ⟨hm, smaller⟩ | ⟨hm, out⟩
    · exact (smaller.2 (par.2 ⟨hm, hr.2⟩)).elim
    · exact (boundary_parent B).2 ⟨hm, covers hm out hr.2⟩
  · simp only [ite_eq_right eqn]
    refine ⟨⟨seam_mem.mpr (Or.inl ⟨par.1.1, Finset.ssubset_iff_subset_ne.mpr ⟨pc, eqn⟩⟩),
      par.1.2⟩, ?_⟩
    intro R hr
    rcases seam_mem.mp hr.1 with ⟨hm, _⟩ | ⟨hm, out⟩
    · exact par.2 ⟨hm, hr.2⟩
    · exact pc.trans (covers hm out hr.2).1

private theorem touch_out {C D P : Finset X} (A B : Slice L C) (out : ¬D ⊆ C)
    (par : Parent B.1 D P) : Parent (seam A B) D P := by
  refine ⟨⟨seam_mem.mpr (Or.inr ⟨par.1.1, fun pc => out (par.1.2.1.trans pc)⟩), par.1.2⟩, ?_⟩
  intro R hr
  rcases seam_mem.mp hr.1 with ⟨_, rc⟩ | ⟨hm, _⟩
  · exact (out (hr.2.1.trans rc.1)).elim
  · exact par.2 ⟨hm, hr.2⟩

private theorem same_inner_base {C : Finset X} {A A' : Slice L C} (B : Slice L C)
    (agree : ∀ D, D ⊂ C → (D ∈ A.1.clusters ↔ D ∈ A'.1.clusters) ∧ A.1.label D = A'.1.label D) :
    seam A B = seam A' B := by
  apply tree_ext
  · ext D
    change D ∈ seamClusters A B ↔ D ∈ seamClusters A' B
    rw [seam_mem, seam_mem]
    by_cases sub : D ⊂ C
    · simp [sub, (agree D sub).1]
    · simp [sub]
  · intro D
    by_cases sub : D ⊂ C
    · exact (seam_in _ _ sub).trans ((agree D sub).2.trans (seam_in _ _ sub).symm)
    · simp [seam, sub]

private theorem same_outer {C : Finset X} (A : Slice L C) {B B' : Slice L C}
    (agree : ∀ D, ¬D ⊆ C → (D ∈ B.1.clusters ↔ D ∈ B'.1.clusters) ∧ B.1.label D = B'.1.label D) :
    seam A B = seam A B' := by
  apply tree_ext
  · ext D
    change D ∈ seamClusters A B ↔ D ∈ seamClusters A B'
    rw [seam_mem, seam_mem]
    by_cases sub : D ⊆ C
    · simp [sub]
    · simp [sub, (agree D sub).1]
  · intro D
    by_cases sub : D ⊂ C
    · rw [seam_in _ _ sub, seam_in _ _ sub]
    by_cases eqn : D = C
    · simp [seam, eqn]
    have out : ¬D ⊆ C := fun h => sub (Finset.ssubset_iff_subset_ne.mpr ⟨h, eqn⟩)
    rw [seam_out _ _ out, seam_out _ _ out, (agree D out).2]

private theorem same_inner {C : Finset X} {A A' : Slice L C} (B : Slice L C)
    (agree : ∀ D, D ⊂ C → (D ∈ A.1.clusters ↔ D ∈ A'.1.clusters) ∧ A.1.label D = A'.1.label D)
    (color : A.1.label C = A'.1.label C) : follow A B = follow A' B := by
  have eqn := same_inner_base B agree
  apply tree_ext (T := follow A B) (U := follow A' B)
    (show (seam A B).clusters = (seam A' B).clusters from congrArg Tree.clusters eqn)
  intro D
  by_cases e : D = boundary B
  · subst D
    rw [follow_at, follow_at, color]
  · rw [follow_else _ _ e, follow_else _ _ e, eqn]

omit [DecidableEq X] in
private theorem specify_flip {A B : Tree L Bool} {D : Finset X} (topo : A.clusters = B.clusters)
    (changed : A.label D ≠ B.label D) (rest : ∀ E ≠ D, A.label E = B.label E) : A.Flips B :=
  ⟨topo, D, changed, fun E diff => by_contra fun ne => diff (rest E ne)⟩

private theorem left_topology {C : Finset X} {A A' : Slice L C} (B : Slice L C)
    (eqn : A.1.clusters = A'.1.clusters) : (seam A B).clusters = (seam A' B).clusters := by
  change seamClusters A B = seamClusters A' B
  simp [seamClusters, eqn]

private theorem right_topology {C : Finset X} (A : Slice L C) {B B' : Slice L C}
    (eqn : B.1.clusters = B'.1.clusters) : (seam A B).clusters = (seam A B').clusters := by
  change seamClusters A B = seamClusters A B'
  simp [seamClusters, eqn]

private theorem contract_adj {A B : Tree L Bool} {D : Finset X} (step : A.Contracts D B) :
    (editGraph L Bool).Adj A B := by
  have ne : A ≠ B := by
    rintro rfl
    have mem := (Finset.mem_filter.mp step.1).1
    exact Finset.notMem_erase D A.clusters (step.2.2.1 ▸ mem)
  exact ⟨ne, Or.inl (Or.inl ⟨D, step⟩)⟩

private theorem contract_inner {C D : Finset X} {A A' : Slice L C} (B : Slice L C)
    (step : A.1.Contracts D A'.1) (sub : D ⊂ C) :
    (follow A B).Contracts D (follow A' B) := by
  obtain ⟨dm, size, root⟩ := Finset.mem_filter.mp step.1
  obtain ⟨P, par, eqn⟩ := step.2.1
  obtain ⟨pc, after⟩ := touch_in A B dm sub par
  refine ⟨Finset.mem_filter.mpr ⟨seam_mem.mpr (Or.inl ⟨dm, sub⟩), size, root⟩,
    ⟨_, after, ?_⟩, ?_, ?_⟩
  · rw [follow_in _ _ sub]
    split
    · rename_i ep
      rw [follow_at]
      exact eqn.trans (congrArg A.1.label ep)
    · rename_i ep
      rw [follow_in _ _ (Finset.ssubset_iff_subset_ne.mpr ⟨pc, ep⟩), eqn]
  · ext E
    change E ∈ seamClusters A' B ↔ E ∈ (seamClusters A B).erase D
    rw [Finset.mem_erase, seam_mem, seam_mem, step.2.2.1, Finset.mem_erase]
    by_cases same : E = D
    · simp [same, sub.1]
    · simp [same]
  · intro E ne
    by_cases bp : E = boundary B
    · subst E
      rw [follow_at, follow_at, step.2.2.2 _ sub.ne.symm]
    rw [follow_else _ _ bp, follow_else _ _ bp]
    by_cases small : E ⊂ C
    · rw [seam_in _ _ small, seam_in _ _ small, step.2.2.2 _ ne]
    · simp [seam, small]

private theorem contract_outer {C D : Finset X} (A : Slice L C) {B B' : Slice L C}
    (step : B.1.Contracts D B'.1) (out : ¬D ⊆ C) : (seam A B).Contracts D (seam A B') := by
  obtain ⟨dm, size, root⟩ := Finset.mem_filter.mp step.1
  obtain ⟨P, par, eqn⟩ := step.2.1
  refine ⟨Finset.mem_filter.mpr ⟨seam_mem.mpr (Or.inr ⟨dm, out⟩), size, root⟩,
    ⟨P, touch_out _ _ out par, ?_⟩, ?_, ?_⟩
  · rw [seam_out _ _ out, seam_out _ _ (fun h => out (par.1.2.1.trans h)), eqn]
  · ext E
    change E ∈ seamClusters A B' ↔ E ∈ (seamClusters A B).erase D
    rw [Finset.mem_erase, seam_mem, seam_mem, step.2.2.1, Finset.mem_erase]
    by_cases same : E = D
    · have ns : ¬D ⊂ C := fun h => out h.1
      simp [same, ns]
    · simp [same]
  · intro E ne
    by_cases sub : E ⊂ C
    · rw [seam_in _ _ sub, seam_in _ _ sub]
    · simp [seam, sub, step.2.2.2 E ne]

private theorem left_flip {C D : Finset X} {A A' : Slice L C} (B : Slice L C)
    (top : A.1.clusters = A'.1.clusters) (diff : A.1.label D ≠ A'.1.label D)
    (rest : ∀ E ≠ D, A.1.label E = A'.1.label E) (inside : D ⊆ C) :
    (follow A B).Flips (follow A' B) := by
  have topo : (follow A B).clusters = (follow A' B).clusters := left_topology B top
  by_cases eqn : D = C
  · subst D
    apply specify_flip (D := boundary B) topo
    · simpa only [follow_at] using diff
    · have full : seam A B = seam A' B := same_inner_base B fun E small =>
        ⟨top ▸ Iff.rfl, rest E small.ne⟩
      intro E ne
      rw [follow_else _ _ ne, follow_else _ _ ne, full]
  · have dc := Finset.ssubset_iff_subset_ne.mpr ⟨inside, eqn⟩
    apply specify_flip (D := D) topo
    · rwa [follow_in _ _ dc, follow_in _ _ dc]
    · intro E ne
      by_cases bd : E = boundary B
      · subst E
        rw [follow_at, follow_at, rest C (Ne.symm eqn)]
      rw [follow_else _ _ bd, follow_else _ _ bd]
      by_cases small : E ⊂ C
      · rw [seam_in _ _ small, seam_in _ _ small, rest E ne]
      · simp [seam, small]

private theorem right_flip {C D : Finset X} (A : Slice L C) {B B' : Slice L C}
    (top : B.1.clusters = B'.1.clusters) (diff : B.1.label D ≠ B'.1.label D)
    (rest : ∀ E ≠ D, B.1.label E = B'.1.label E) (outside : ¬ D ⊆ C) :
    (seam A B).Flips (seam A B') := by
  apply specify_flip (D := D) (right_topology A top)
  · rwa [seam_out _ _ outside, seam_out _ _ outside]
  · intro E ne
    by_cases small : E ⊂ C
    · rw [seam_in _ _ small, seam_in _ _ small]
    · simp [seam, small, rest E ne]

private abbrev Within (A B : Tree L Bool) (n : ℕ) :=
  ∃ w : (editGraph L Bool).Walk A B, w.length ≤ n

private theorem within_same {A B : Tree L Bool} (eqn : A = B) : Within A B 0 := by
  subst B
  exact ⟨.nil, le_rfl⟩

private theorem within_adj {A B : Tree L Bool} (h : (editGraph L Bool).Adj A B) : Within A B 1 :=
  ⟨h.toWalk, le_rfl⟩

private theorem within_reverse {A B : Tree L Bool} {k : ℕ} (h : Within A B k) : Within B A k := by
  obtain ⟨w, cost⟩ := h
  exact ⟨w.reverse, by rwa [SimpleGraph.Walk.length_reverse]⟩

private theorem within_add {A B D : Tree L Bool} {n m : ℕ} (a : Within A B n) (b : Within B D m) :
    Within A D (n + m) := by
  obtain ⟨p, hp⟩ := a
  obtain ⟨q, hq⟩ := b
  exact ⟨p.append q, by rw [SimpleGraph.Walk.length_append]; omega⟩

private structure SplitStep {C : Finset X} (A B : Slice L C) (n m : ℕ) : Prop where
  inside : ∀ R, Within (follow A R) (follow B R) n
  outside : ∀ Q, Within (seam Q A) (seam Q B) m
  pivot : A.1.label C ≠ B.1.label C → ∀ R, seam A R = seam B R

private theorem split_back {C : Finset X} {A B : Slice L C} {n m : ℕ} (s : SplitStep A B n m) :
    SplitStep B A n m := ⟨fun R => within_reverse (s.inside R),
      fun Q => within_reverse (s.outside Q),
      fun ne R => (s.pivot ne.symm R).symm⟩

private theorem split_drop {C D : Finset X} {A B : Slice L C} (s : A.1.Contracts D B.1) :
    ∃ n m, n + m = 1 ∧ SplitStep A B n m := by
  have cd : C ≠ D := by
    intro eqn
    have present := (Finset.mem_filter.mp B.2).1
    have impossible : D ∈ A.1.clusters.erase D := by rwa [← s.2.2.1, ← eqn]
    exact Finset.notMem_erase D A.1.clusters impossible
  have color := (s.2.2.2 C cd).symm
  have fixed (E : Finset X) (ne : E ≠ D) :
      (E ∈ A.1.clusters ↔ E ∈ B.1.clusters) ∧ A.1.label E = B.1.label E :=
    ⟨by simp [s.2.2.1, ne], (s.2.2.2 E ne).symm⟩
  rcases inner_or_outer cd.symm with small | out
  · refine ⟨1, 0, rfl, ⟨fun R => within_adj (contract_adj (contract_inner R s small)), ?_, ?_⟩⟩
    · intro Q
      exact within_same (same_outer Q (fun E ext => fixed E (fun e => ext (e ▸ small.1))))
    · exact fun ne => (ne color).elim
  · refine ⟨0, 1, rfl, ⟨?_, fun Q => within_adj (contract_adj (contract_outer Q s out)), ?_⟩⟩
    · intro R
      exact within_same (same_inner R (fun E sub => fixed E (fun e => out (e ▸ sub.1))) color)
    · exact fun ne => (ne color).elim

private theorem split_flip {C : Finset X} {A B : Slice L C} (s : A.1.Flips B.1) :
    ∃ n m, n + m = 1 ∧ SplitStep A B n m := by
  obtain ⟨top, D, diff, onlyD⟩ := s
  have rest (E : Finset X) (ne : E ≠ D) : A.1.label E = B.1.label E :=
    not_ne_iff.mp fun f => ne (onlyD E f)
  by_cases dc : D ⊆ C
  · refine ⟨1, 0, rfl, ⟨fun R => within_adj (flip_adj (left_flip R top diff rest dc)), ?_, ?_⟩⟩
    · intro Q
      exact within_same (same_outer Q
        (fun E out => ⟨top ▸ Iff.rfl, rest E (fun e => out (e ▸ dc))⟩))
    · intro ne R
      have eqn := onlyD C ne
      exact same_inner_base R fun E small =>
        ⟨top ▸ Iff.rfl, rest E (fun e => small.ne (e.trans eqn.symm))⟩
  · have cd : C ≠ D := fun e => dc e.ge
    refine ⟨0, 1, rfl, ⟨?_, fun Q => within_adj (flip_adj (right_flip Q top diff rest dc)), ?_⟩⟩
    · intro R
      exact within_same (same_inner R (fun E small =>
        ⟨top ▸ Iff.rfl, rest E (fun e => dc (e ▸ small.1))⟩) (rest C cd))
    · exact fun ne => (ne (rest C cd)).elim

private theorem split_adj {C : Finset X} {A B : Slice L C} (adj : (editGraph L Bool).Adj A.1 B.1) :
    ∃ n m, n + m = 1 ∧ SplitStep A B n m := by
  rcases adj.2 with (⟨D, drop⟩ | flip) | (⟨D, add⟩ | flip)
  · exact split_drop drop
  · exact split_flip flip
  · obtain ⟨n, m, cost, back⟩ := split_drop (A := B) (B := A) add
    exact ⟨n, m, cost, split_back back⟩
  · obtain ⟨n, m, cost, back⟩ := split_flip (A := B) (B := A) flip
    exact ⟨n, m, cost, split_back back⟩

private inductive SplitTrace {C : Finset X} : Slice L C → Slice L C → ℕ → ℕ → Prop
  | nil (A : Slice L C) : SplitTrace A A 0 0
  | cons {A B D : Slice L C} {i j k l : ℕ} (step : SplitStep A B i j)
      (tail : SplitTrace B D k l) : SplitTrace A D (i+k) (j+l)

private theorem projection_bounds {C : Finset X} {A D : Slice L C} {i o : ℕ}
    (tr : SplitTrace A D i o) :
    (∀ R, Within (follow A R) (follow D R) i) ∧ (∀ Q, Within (seam Q A) (seam Q D) o) := by
  induction tr with
  | nil => exact ⟨fun _ => within_same rfl, fun _ => within_same rfl⟩
  | cons step _ ih => exact ⟨fun R => within_add (step.inside R) (ih.1 R),
      fun Q => within_add (step.outside Q) (ih.2 Q)⟩

private theorem outer_color {C : Finset X} (A : Slice L C) : A.1.label (boundary A) ≠ none :=
  (A.1.labeled _).mpr ⟨(boundary_parent A).1.1, (boundary_mem A A).2⟩

private theorem two_colors {a b c : Option Bool} (ha : a ≠ none) (hb : b ≠ none) (hc : c ≠ none)
    (ab : a ≠ b) (cb : c ≠ b) : a = c := by
  rw [toggled hb ha ab.symm, toggled hb hc cb.symm]

private theorem splice_traces {C : Finset X} {A D : Slice L C} {i o : ℕ}
    (tr : SplitTrace A D i o) (R S : Slice L C) {m : ℕ}
    (outer : ∀ Q, Within (seam Q R) (seam Q S) m)
    (start : A.1.label C = R.1.label (boundary R)) (finish : D.1.label C = S.1.label (boundary S)) :
    Within (seam A R) (seam D S) (i + m) := by
  by_cases same : R.1.label (boundary R) = S.1.label (boundary S)
  · have left := (projection_bounds tr).1 R
    rw [follow_eq A R start, follow_eq D R (finish.trans same.symm)] at left
    exact within_add left (outer D)
  induction tr with
  | nil A => simpa using outer A
  | @cons A B D x y n k step tail ih =>
    by_cases steady : B.1.label C = R.1.label (boundary R)
    · have head := step.inside R
      rw [follow_eq A R start, follow_eq B R steady] at head
      simpa only [Nat.add_assoc] using within_add head (ih steady finish)
    · have switched : B.1.label C = S.1.label (boundary S) := two_colors (has_cut_color B)
        (outer_color R) (outer_color S) steady (Ne.symm same)
      have move := outer A
      have pivot := step.pivot (show A.1.label C ≠ B.1.label C from fun e => steady (e ▸ start)) S
      rw [pivot] at move
      have left := (projection_bounds tail).1 S
      rw [follow_eq B S switched, follow_eq D S finish] at left
      obtain ⟨w, bound⟩ := within_add move left
      exact ⟨w, by omega⟩

private theorem first_deletion {C : Finset X} {T U : Tree L Bool}
    (walk : (editGraph L Bool).Walk T U)
    (inside : C ∈ internalClusters L T.clusters) (gone : C ∉ U.clusters) :
    ∃ (Z : Slice L C) (Y : Tree L Bool) (i o : ℕ),
      SplitTrace ⟨T, inside⟩ Z i o ∧ Z.1.Contracts C Y ∧
      ∃ tail : (editGraph L Bool).Walk Y U, walk.length = i + o + 1 + tail.length := by
  induction walk with
  | nil => exact (gone (Finset.mem_filter.mp inside).1).elim
  | @cons A B D adj tail ih =>
    by_cases kept : C ∈ B.clusters
    · have hi : C ∈ internalClusters L B.clusters :=
        Finset.mem_filter.mpr ⟨kept, (Finset.mem_filter.mp inside).2⟩
      obtain ⟨n, m, one, step⟩ := split_adj (A := ⟨A, inside⟩) (B := ⟨B, hi⟩) adj
      obtain ⟨Z, Y, i, o, pre, con, suffix, cost⟩ := ih hi gone
      exact ⟨Z, Y, _, _, .cons step pre, con, suffix,
        by simp only [SimpleGraph.Walk.length_cons]; omega⟩
    · have mem := (Finset.mem_filter.mp inside).1
      have con : A.Contracts C B := by
        rcases adj.2 with (⟨E, drop⟩ | flip) | (⟨E, add⟩ | flip)
        · have eqn : E = C :=
            by_contra fun ne => kept (drop.2.2.1 ▸ Finset.mem_erase.mpr ⟨Ne.symm ne, mem⟩)
          exact eqn ▸ drop
        · exact (kept (flip.1 ▸ mem)).elim
        · exact (kept (Finset.mem_of_mem_erase (add.2.2.1 ▸ mem))).elim
        · exact (kept (flip.1.symm ▸ mem)).elim
      exact ⟨⟨A, inside⟩, B, 0, 0, .nil _, con, tail, by simp [Nat.add_comm]⟩

private theorem boundary_equal {C : Finset X} (A : Slice L C) {B : Tree L Bool}
    (con : A.1.Contracts C B) :
    A.1.label C = A.1.label (boundary A) := by
  obtain ⟨P, p, eqn⟩ := con.2.1
  exact eqn.trans (congrArg A.1.label (p.unique (boundary_parent A)))

/-- **Distance change at a monochromatic bad edge.** If a bad internal edge $C$ of a two-label
phylogenetic tree $T$ can be contracted to form $V$, then $\delta(T,U)=\delta(V,U)+1$.
A path retaining $C$ until its first deletion can replay edits inside and outside the cut on
the fused tree. When the merged color changes, the two-color assumption allows the outer edits
to be inserted at the first switch of the inner boundary label.

Source: [S. Briand et al., *A generalized Robinson–Foulds distance for labeled trees*
(Lemma 4) (not read; unverified)][briand2020labeledRF]. -/
theorem monochrome_bad_distance {T U V : Tree L Bool} {C : Finset X} (bad : C ∈ T.badEdges U)
    (con : T.Contracts C V) : δ T U = δ V U + 1 := by
  have hin := con.1
  let A : Slice L C := ⟨T, hin⟩
  apply le_antisymm
  · have distOne := SimpleGraph.edist_eq_one_iff_adj.mpr (contract_adj con)
    have tri := (editGraph L Bool).edist_triangle (u := T) (v := V) (w := U)
    unfold δ
    rw [distOne, add_comm (1 : ℕ∞)] at tri
    exact tri
  · apply le_iInf
    intro walk
    obtain ⟨Z, Y, i, o, trace, drop, tail, sum⟩ :=
      first_deletion walk hin (Finset.mem_sdiff.mp bad).2
    have pre := splice_traces trace A Z ((projection_bounds trace).2)
      (boundary_equal A con) (boundary_equal Z drop)
    change Within (seam A A) (seam Z Z) (i + o) at pre
    rw [seam_deletion A con, seam_deletion Z drop] at pre
    obtain ⟨w, len⟩ := pre
    have bound := (w.append tail).edist_le
    rw [SimpleGraph.Walk.length_append] at bound
    have count : w.length + tail.length + 1 ≤ walk.length := by omega
    calc
      δ V U + 1 ≤ (↑(w.length + tail.length) : ℕ∞) + 1 := add_le_add_left bound 1
      _ ≤ (walk.length : ℕ∞) := by exact_mod_cast count

/-- **Marked internal split.** A proper clade $C\subsetneq L$ with $|C|\ge2$ and a designated
leaf $a\in C$ representing this side of the cut in the outer tree.

Source: [S. Briand et al., *A generalized Robinson–Foulds distance for labeled trees*
(Lemmas 2–3 and Theorem 2) (not read; unverified)][briand2020labeledRF]; derived here. -/
structure TreeCut (L : Finset X) where
  /-- **Clade at the cut.** The distinguished subset $C$ of taxa.

Source: [S. Briand et al., *A generalized Robinson–Foulds distance for labeled trees*
(Lemmas 2–3) (not read; unverified)][briand2020labeledRF]. -/
  branch : Finset X
  /-- **Representative leaf.** The marker $a$ for the clade in the outer component.

Source: [S. Briand et al., *A generalized Robinson–Foulds distance for labeled trees*
(Lemmas 2–3) (not read; unverified)][briand2020labeledRF]. -/
  anchor : X
  /-- **Membership.** The representative satisfies $a\in C$.

Source: [S. Briand et al., *A generalized Robinson–Foulds distance for labeled trees*
(Lemmas 2–3) (not read; unverified)][briand2020labeledRF]. -/
  marked : anchor ∈ branch
  /-- **Proper split.** The outer side of $C\subsetneq L$ has another leaf besides the reference.

Source: [S. Briand et al., *A generalized Robinson–Foulds distance for labeled trees*
(Lemmas 2–3) (not read; unverified)][briand2020labeledRF]. -/
  proper : branch ⊂ L
  /-- **Internal split.** At least two leaves lie below the cut: $2\le|C|$.

Source: [S. Briand et al., *A generalized Robinson–Foulds distance for labeled trees*
(Lemmas 2–3) (not read; unverified)][briand2020labeledRF]. -/
  size : 2 ≤ branch.card

namespace TreeCut

/-- **Quotient of the leaf set.** The projection satisfies $q(x)=a$ for $x\in C$ and $q(x)=x$ for
$x\notin C$.

Source: [S. Briand et al., *A generalized Robinson–Foulds distance for labeled trees*
(Lemmas 2–3) (not read; unverified)][briand2020labeledRF]; derived here. -/
def point (K : TreeCut L) (x : X) : X := if x ∈ K.branch then K.anchor else x

/-- **Outer leaf set.** The ordinary leaves of the outer tree are $q(L)=(L\setminus C)\cup\{a\}$;
its reference leaf stays separate.

Source: [S. Briand et al., *A generalized Robinson–Foulds distance for labeled trees*
(Lemmas 2–3) (not read; unverified)][briand2020labeledRF]; derived here. -/
def leaves (K : TreeCut L) := L.image K.point

private def pack (K : TreeCut L) (D : Finset X) := D.image K.point
/-- **Preimage of an outer cluster.** The expansion of $D$ is $L\cap q^{-1}(D)$.

Source: [S. Briand et al., *A generalized Robinson–Foulds distance for labeled trees*
(Lemmas 2–3) (not read; unverified)][briand2020labeledRF]; derived here. -/
def expand (K : TreeCut L) (D : Finset X) := L.filter fun x => K.point x ∈ D

private theorem point_cases (K : TreeCut L) {y : X} (h : y ∈ K.leaves) :
    y = K.anchor ∨ y ∉ K.branch := by
  obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp h
  unfold point
  by_cases hx : x ∈ K.branch <;> simp [hx]

private theorem leaves_sub (K : TreeCut L) : K.leaves ⊆ L := by
  intro y hy
  obtain ⟨x, hm, rfl⟩ := Finset.mem_image.mp hy
  unfold point
  by_cases h : x ∈ K.branch <;> simp [h, K.proper.1 K.marked, hm]

private theorem fix_point (K : TreeCut L) {y : X} (h : y ∈ K.leaves) : K.point y = y := by
  rcases point_cases K h with rfl | out <;> unfold point <;> simp [K.marked, *]

private theorem anchor_leaf (K : TreeCut L) : K.anchor ∈ K.leaves :=
  Finset.mem_image.mpr ⟨K.anchor, K.proper.1 K.marked, ite_eq_left K.marked⟩

private theorem proper_leaves (K : TreeCut L) : K.leaves ⊂ L := by
  refine ⟨leaves_sub K, ?_⟩
  intro all
  have single : K.branch ⊆ {K.anchor} := by
    intro x hx
    exact Finset.mem_singleton.mpr
      ((point_cases K (all (K.proper.1 hx))).resolve_right fun no => no hx)
  have bound := Finset.card_le_card single
  have size := K.size
  simp at bound
  omega

private theorem leaves_two (K : TreeCut L) : 2 ≤ K.leaves.card := by
  obtain ⟨x, hx, out⟩ := Finset.ssubset_iff_of_subset K.proper.1 |>.mp K.proper
  have other : x ∈ K.leaves := Finset.mem_image.mpr ⟨x, hx, ite_eq_right out⟩
  have ne : K.anchor ≠ x := fun eqn => out (eqn ▸ K.marked)
  have incl : {K.anchor, x} ⊆ K.leaves :=
    Finset.insert_subset (anchor_leaf K) (Finset.singleton_subset_iff.mpr other)
  simpa [ne] using Finset.card_le_card incl

private theorem expand_root (K : TreeCut L) : expand K K.leaves = L := by
  ext x
  exact ⟨fun h => (Finset.mem_filter.mp h).1, fun hx =>
    Finset.mem_filter.mpr ⟨hx, Finset.mem_image_of_mem _ hx⟩⟩

private theorem pack_expand (K : TreeCut L) {D : Finset X} (sub : D ⊆ K.leaves) :
    pack K (expand K D) = D := by
  ext x
  rw [pack, Finset.mem_image]
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact (Finset.mem_filter.mp hy).2
  · intro hx
    have fixed := fix_point K (sub hx)
    exact ⟨x, Finset.mem_filter.mpr ⟨leaves_sub K (sub hx), by rwa [fixed]⟩, fixed⟩

private theorem expand_mono (K : TreeCut L) {A B : Finset X} (ab : A ⊆ B) :
    expand K A ⊆ expand K B :=
  fun _ hx => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx).1, ab (Finset.mem_filter.mp hx).2⟩

private theorem reflect_sub (K : TreeCut L) {A B : Finset X} (a : A ⊆ K.leaves) (b : B ⊆ K.leaves)
    (h : expand K A ⊆ expand K B) : A ⊆ B := by
  rw [← pack_expand K a, ← pack_expand K b]
  exact Finset.image_subset_image h

private theorem reflect_eq (K : TreeCut L) {A B : Finset X} (a : A ⊆ K.leaves) (b : B ⊆ K.leaves)
    (h : expand K A = expand K B) : A = B := by rw [← pack_expand K a, ← pack_expand K b, h]

private theorem expand_strict (K : TreeCut L) {A B : Finset X} (b : B ⊆ K.leaves) (ab : A ⊂ B) :
    expand K A ⊂ expand K B :=
      ⟨expand_mono K ab.1, fun h => ab.2 (reflect_sub K b (ab.1.trans b) h)⟩

private theorem expand_singleton (K : TreeCut L) {x : X} (hx : x ∈ K.leaves) :
    expand K {x} = if x = K.anchor then K.branch else {x} := by
  ext y
  by_cases eqn : x = K.anchor
  · subst x
    unfold expand point
    simp only [Finset.mem_filter, Finset.mem_singleton, ↓reduceIte]
    by_cases inside : y ∈ K.branch
    · simp [inside, K.proper.1 inside]
    · have ne : y ≠ K.anchor := fun e => inside (e ▸ K.marked)
      simp [inside, ne]
  · have out := (point_cases K hx).resolve_left eqn
    unfold expand point
    simp only [Finset.mem_filter, Finset.mem_singleton, ite_eq_right eqn]
    by_cases inside : y ∈ K.branch
    · have ne : y ≠ x := fun e => out (e ▸ inside)
      simp [inside, Ne.symm eqn, ne]
    · exact ⟨fun p => by simpa [inside] using p.2, fun e => ⟨e ▸ leaves_sub K hx, by simp [e, out]⟩⟩

private theorem expand_two (K : TreeCut L) {D : Finset X} (hl : D ⊆ K.leaves) (two : 2 ≤ D.card) :
    2 ≤ (expand K D).card := by
  have inc : D ⊆ expand K D := fun x hx => Finset.mem_filter.mpr
    ⟨leaves_sub K (hl hx), by rwa [fix_point K (hl hx)]⟩
  exact two.trans (Finset.card_le_card inc)

private theorem two_of_expand (K : TreeCut L) {D : Finset X} (hl : D ⊆ K.leaves)
    (ne : D ≠ {K.anchor})
    (two : 2 ≤ (expand K D).card) : 2 ≤ D.card := by
  by_contra! small
  have nz : D.Nonempty := by
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (show 0 < (expand K D).card by omega)
    exact ⟨_, (Finset.mem_filter.mp hx).2⟩
  have pos := Finset.card_pos.mpr nz
  obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp (show D.card = 1 by omega)
  have nx : x ≠ K.anchor := fun e => ne (congrArg singleton e)
  rw [expand_singleton K (Finset.singleton_subset_iff.mp hl), ite_eq_right nx] at two
  simp at two

private theorem expand_out (K : TreeCut L) {D : Finset X} (sub : D ⊆ K.leaves) (two : 2 ≤ D.card) :
    ¬expand K D ⊆ K.branch := by
  intro h
  have inc : D ⊆ {K.anchor} := by
    intro x hx
    have held := sub hx
    have orig : x ∈ expand K D :=
      Finset.mem_filter.mpr ⟨leaves_sub K held, by rwa [fix_point K held]⟩
    exact Finset.mem_singleton.mpr ((point_cases K held).resolve_right fun no => no (h orig))
  have b := Finset.card_le_card inc
  simp at b
  omega

private theorem expand_cover (K : TreeCut L) (D : Finset X) :
    K.branch ⊆ expand K D ∨ Disjoint K.branch (expand K D) := by
  by_cases ha : K.anchor ∈ D
  · exact Or.inl fun y hy => Finset.mem_filter.mpr
      ⟨K.proper.1 hy, by change (if y ∈ K.branch then K.anchor else y) ∈ D; rwa [ite_eq_left hy]⟩
  · exact Or.inr (Finset.disjoint_left.mpr fun y hy hd =>
      ha (by
        have mem := (Finset.mem_filter.mp hd).2
        change (if y ∈ K.branch then K.anchor else y) ∈ D at mem
        rwa [ite_eq_left hy] at mem))

private theorem expand_pack_sat (K : TreeCut L) {D : Finset X} (sub : D ⊆ L)
    (sat : K.branch ⊆ D ∨ Disjoint K.branch D) : expand K (pack K D) = D := by
  ext x
  change (x ∈ L.filter fun z => K.point z ∈ D.image K.point) ↔ x ∈ D
  rw [Finset.mem_filter]
  refine ⟨?_, fun hx => ⟨sub hx, Finset.mem_image_of_mem _ hx⟩⟩
  rintro ⟨_, rep⟩
  obtain ⟨y, hy, eqn⟩ := Finset.mem_image.mp rep
  unfold point at eqn
  by_cases ix : x ∈ K.branch <;> by_cases iy : y ∈ K.branch
  · exact sat.elim (fun cd => cd ix) (fun dis => (Finset.disjoint_left.mp dis iy hy).elim)
  · have ya : y = K.anchor := by simpa [ix, iy] using eqn
    exact (iy (ya ▸ K.marked)).elim
  · have xa : K.anchor = x := by simpa [ix, iy] using eqn
    exact (ix (xa ▸ K.marked)).elim
  · have xy : y = x := by simpa [ix, iy] using eqn
    exact xy ▸ hy

private theorem expand_pack_outer (K : TreeCut L) {T : Tree L Λ} (hc : K.branch ∈ T.clusters)
    {D : Finset X} (hd : D ∈ T.clusters) (out : ¬D ⊆ K.branch) : expand K (pack K D) = D := by
  apply expand_pack_sat K (T.hierarchy.2.1 _ hd).2
  rcases T.hierarchy.2.2.2 _ hc _ hd with sub | small | dis
  · exact Or.inl sub
  · exact (out small).elim
  · exact Or.inr dis

end TreeCut

namespace TreeCut

private def outerFamily (K : TreeCut L) (T : Tree L Λ) :=
  K.leaves.powerset.filter fun D => expand K D ∈ T.clusters

private theorem outer_mem {K : TreeCut L} {T : Tree L Λ} {D : Finset X} :
    D ∈ outerFamily K T ↔ D ⊆ K.leaves ∧ expand K D ∈ T.clusters := by
  simp only [outerFamily, Finset.mem_filter, Finset.mem_powerset]

private theorem anchor_exp (K : TreeCut L) : expand K {K.anchor} = K.branch := by
  simpa only [↓reduceIte] using expand_singleton K (anchor_leaf K)

private theorem incl_exp (K : TreeCut L) {D : Finset X} (sub : D ⊆ K.leaves) : D ⊆ expand K D :=
  fun x hx => Finset.mem_filter.mpr ⟨leaves_sub K (sub hx), by rwa [fix_point K (sub hx)]⟩

private theorem reflected_disjoint (K : TreeCut L) {D F : Finset X} (d : D ⊆ K.leaves)
    (f : F ⊆ K.leaves) (h : Disjoint (expand K D) (expand K F)) : Disjoint D F :=
  h.mono (incl_exp K d) (incl_exp K f)

/-- **Tree below a retained split.** The hierarchy on $C$ is $\{D\in H:D\subseteq C\}$,
with unchanged labels on its internal clusters and the reference leaf at the boundary.

Source: [S. Briand et al., *A generalized Robinson–Foulds distance for labeled trees*
(Lemmas 2–3 and Theorem 2) (not read; unverified)][briand2020labeledRF]; derived here. -/
def inside (K : TreeCut L) (T : Tree L Λ) (held : K.branch ∈ T.clusters) : Tree K.branch Λ where
  clusters := T.clusters.filter (· ⊆ K.branch)
  hierarchy := by
    refine ⟨Finset.mem_filter.mpr ⟨held, le_rfl⟩, ?_, ?_, ?_⟩
    · intro D hd
      obtain ⟨hm, hs⟩ := Finset.mem_filter.mp hd
      exact ⟨(T.hierarchy.2.1 D hm).1, hs⟩
    · intro x hx
      exact Finset.mem_filter.mpr ⟨T.hierarchy.2.2.1 x (K.proper.1 hx),
        Finset.singleton_subset_iff.mpr hx⟩
    · intro D hd E he
      exact T.hierarchy.2.2.2 D (Finset.mem_filter.mp hd).1 E (Finset.mem_filter.mp he).1
  label D := if D ⊆ K.branch then T.label D else none
  labeled D := by by_cases h : D ⊆ K.branch <;> simp [h, T.labeled]

/-- **Tree outside a retained split.** The outer hierarchy is $\{D\subseteq q(L):L\cap
q^{-1}(D)\in H_T\}$. An internal label is $\lambda_T(L\cap q^{-1}(D))$; the singleton marker is a
leaf, not a labeled vertex.

Source: [S. Briand et al., *A generalized Robinson–Foulds distance for labeled trees*
(Lemmas 2–3 and Theorem 2) (not read; unverified)][briand2020labeledRF]; derived here. -/
def outside (K : TreeCut L) (T : Tree L Λ) (held : K.branch ∈ T.clusters) : Tree K.leaves Λ where
  clusters := K.leaves.powerset.filter fun D => expand K D ∈ T.clusters
  hierarchy := by
    refine ⟨outer_mem.mpr ⟨le_rfl, by rw [expand_root]; exact T.hierarchy.1⟩, ?_, ?_, ?_⟩
    · intro D hd
      obtain ⟨hl, hm⟩ := outer_mem.mp hd
      obtain ⟨y, hy⟩ := (T.hierarchy.2.1 _ hm).1
      exact ⟨⟨_, (Finset.mem_filter.mp hy).2⟩, hl⟩
    · intro x hx
      refine outer_mem.mpr ⟨Finset.singleton_subset_iff.mpr hx, ?_⟩
      rw [expand_singleton K hx]
      split
      · exact held
      · exact T.hierarchy.2.2.1 x (leaves_sub K hx)
    · intro D hd E he
      obtain ⟨ds, dm⟩ := outer_mem.mp hd
      obtain ⟨es, em⟩ := outer_mem.mp he
      rcases T.hierarchy.2.2.2 _ dm _ em with de | ed | dis
      · exact Or.inl (reflect_sub K ds es de)
      · exact Or.inr (Or.inl (reflect_sub K es ds ed))
      · exact Or.inr (Or.inr (reflected_disjoint K ds es dis))
  label D := if D ⊆ K.leaves ∧ D ≠ {K.anchor} then T.label (expand K D) else none
  labeled D := by
    rw [Finset.mem_filter, Finset.mem_powerset]
    split
    · rename_i ok
      rw [T.labeled]
      exact ⟨fun h => ⟨⟨ok.1, h.1⟩, two_of_expand K ok.1 ok.2 h.2⟩,
        fun h => ⟨h.1.2, expand_two K ok.1 h.2⟩⟩
    · rename_i no
      simp only [ne_eq, not_true_eq_false, false_iff]
      rintro ⟨⟨hl, _⟩, two⟩
      exact no ⟨hl, fun e => by simp [e] at two⟩

private def combinedFamily (K : TreeCut L) (I : Tree K.branch Λ) (O : Tree K.leaves Λ) :=
  I.clusters ∪ O.clusters.image (expand K)

private theorem combined_in {K : TreeCut L} {D : Finset X} {I : Tree K.branch Λ}
    {O : Tree K.leaves Λ}
    (sub : D ⊆ K.branch) : D ∈ combinedFamily K I O ↔ D ∈ I.clusters := by
  refine ⟨?_, Finset.mem_union_left _⟩
  intro hd
  rcases Finset.mem_union.mp hd with h | h
  · exact h
  obtain ⟨E, he, rfl⟩ := Finset.mem_image.mp h
  obtain ⟨nz, hl⟩ := O.hierarchy.2.1 _ he
  have small : E ⊆ {K.anchor} := reflect_sub K hl (Finset.singleton_subset_iff.mpr (anchor_leaf K))
    (by rwa [anchor_exp])
  obtain ⟨x, hx⟩ := nz
  have eqn : E = {K.anchor} := Finset.Subset.antisymm small
    (Finset.singleton_subset_iff.mpr ((Finset.mem_singleton.mp (small hx)) ▸ hx))
  rw [eqn, anchor_exp]
  exact I.hierarchy.1

private theorem combined_out {K : TreeCut L} {D : Finset X} {I : Tree K.branch Λ}
    {O : Tree K.leaves Λ}
    (out : ¬D ⊆ K.branch) : D ∈ combinedFamily K I O ↔
      expand K (pack K D) = D ∧ pack K D ∈ O.clusters := by
  constructor
  · intro hd
    rcases Finset.mem_union.mp hd with h | h
    · exact (out (I.hierarchy.2.1 _ h).2).elim
    obtain ⟨E, he, rfl⟩ := Finset.mem_image.mp h
    rw [pack_expand K (O.hierarchy.2.1 _ he).2]
    exact ⟨rfl, he⟩
  · rintro ⟨sat, hm⟩
    exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨_, hm, sat⟩)

private theorem footprint {K : TreeCut L} {D F : Finset X} (sub : D ⊆ K.branch) :
    D ⊆ expand K F ∨ Disjoint D (expand K F) :=
  (expand_cover K F).elim (fun h => Or.inl (sub.trans h)) (fun h => Or.inr (h.mono_left sub))

private def combined (K : TreeCut L) (I : Tree K.branch Λ) (O : Tree K.leaves Λ) : Tree L Λ where
  clusters := combinedFamily K I O
  hierarchy := by
    refine ⟨Finset.mem_union_right _ (Finset.mem_image.mpr ⟨_, O.hierarchy.1, expand_root K⟩),
      ?_, ?_, ?_⟩
    · intro D hd
      rcases Finset.mem_union.mp hd with h | h
      · obtain ⟨ne, sub⟩ := I.hierarchy.2.1 _ h
        exact ⟨ne, sub.trans K.proper.1⟩
      · obtain ⟨E, he, rfl⟩ := Finset.mem_image.mp h
        obtain ⟨ne, sub⟩ := O.hierarchy.2.1 _ he
        exact ⟨ne.mono (incl_exp K sub), Finset.filter_subset ..⟩
    · intro x hx
      by_cases here : x ∈ K.branch
      · exact Finset.mem_union_left _ (I.hierarchy.2.2.1 _ here)
      · have xl : x ∈ K.leaves := Finset.mem_image.mpr ⟨x, hx, ite_eq_right here⟩
        have ne : x ≠ K.anchor := fun e => here (e ▸ K.marked)
        exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨_, O.hierarchy.2.2.1 _ xl,
          by simpa only [ite_eq_right ne] using expand_singleton K xl⟩)
    · intro D hd E he
      rcases Finset.mem_union.mp hd with di | de <;> rcases Finset.mem_union.mp he with ei | ee
      · exact I.hierarchy.2.2.2 _ di _ ei
      · obtain ⟨F, _, rfl⟩ := Finset.mem_image.mp ee
        exact (footprint (F := F) (I.hierarchy.2.1 _ di).2).imp_right Or.inr
      · obtain ⟨F, _, rfl⟩ := Finset.mem_image.mp de
        exact (footprint (F := F) (I.hierarchy.2.1 _ ei).2).elim (fun h => Or.inr (Or.inl h))
          (fun h => Or.inr (Or.inr h.symm))
      · obtain ⟨F, hf, rfl⟩ := Finset.mem_image.mp de
        obtain ⟨G, hg, rfl⟩ := Finset.mem_image.mp ee
        rcases O.hierarchy.2.2.2 _ hf _ hg with fg | gf | dis
        · exact Or.inl (expand_mono K fg)
        · exact Or.inr (Or.inl (expand_mono K gf))
        · exact Or.inr (Or.inr (Finset.disjoint_left.mpr fun x hx hy =>
            Finset.disjoint_left.mp dis (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2))
  label D := if D ⊆ K.branch then I.label D
    else if expand K (pack K D) = D then O.label (pack K D) else none
  labeled D := by
    split
    · rename_i sub
      rw [combined_in sub, I.labeled]
    · rename_i out
      rw [combined_out out]
      split
      · rename_i sat
        have ds : D ⊆ L := sat ▸ Finset.filter_subset ..
        have hl : pack K D ⊆ K.leaves := Finset.image_subset_image ds
        have ne : pack K D ≠ {K.anchor} := fun e => out (by rw [← sat, e, anchor_exp])
        rw [O.labeled, and_iff_right sat, and_congr_right_iff]
        intro hm
        exact ⟨fun two => sat ▸ expand_two K hl two,
          fun two => two_of_expand K hl ne (by rwa [sat])⟩
      · rename_i no
        simp [no]

private theorem combined_label_in {K : TreeCut L} (I : Tree K.branch Λ) (O : Tree K.leaves Λ)
    {D : Finset X} (sub : D ⊆ K.branch) : (combined K I O).label D = I.label D := by
  simp [combined, sub]

private theorem combined_label_out {K : TreeCut L} (I : Tree K.branch Λ) (O : Tree K.leaves Λ)
    {D : Finset X} (hl : D ⊆ K.leaves) (two : 2 ≤ D.card) :
      (combined K I O).label (expand K D) = O.label D := by
  simp [combined, expand_out K hl two, pack_expand K hl]

private theorem assemble_cut (K : TreeCut L) (T : Tree L Λ) (held : K.branch ∈ T.clusters) :
    combined K (inside K T held) (outside K T held) = T := by
  apply tree_ext
  · ext D
    change D ∈ combinedFamily K _ _ ↔ D ∈ T.clusters
    by_cases sub : D ⊆ K.branch
    · rw [combined_in sub]
      unfold inside
      simp [sub]
    rw [combined_out sub]
    change _ ∧ pack K D ∈ outerFamily K T ↔ _
    rw [outer_mem]
    exact ⟨fun h => h.1 ▸ h.2.2, fun hm =>
      ⟨expand_pack_outer K held hm sub, Finset.image_subset_image (T.hierarchy.2.1 _ hm).2,
        by rwa [expand_pack_outer K held hm sub]⟩⟩
  · intro D
    by_cases sub : D ⊆ K.branch
    · rw [combined_label_in _ _ sub]
      unfold inside
      simp [sub]
    by_cases sat : expand K (pack K D) = D
    · have ds : D ⊆ L := sat ▸ Finset.filter_subset ..
      have hl : pack K D ⊆ K.leaves := Finset.image_subset_image ds
      have ne : pack K D ≠ {K.anchor} := fun e => sub (by rw [← sat, e, anchor_exp])
      unfold combined outside
      simp [sub, sat, ne, hl]
    · have no : T.label D = none := by_contra fun ne =>
        sat (expand_pack_outer K held ((T.labeled D).mp ne).1 sub)
      simp [combined, sub, sat, no]

end TreeCut

namespace TreeCut

private theorem parent_inside {K : TreeCut L} (I : Tree K.branch Bool) (O : Tree K.leaves Bool)
    {D P : Finset X} (d : D ∈ I.clusters) (p : Parent I D P) : Parent (combined K I O) D P := by
  refine ⟨⟨Finset.mem_union_left _ p.1.1, p.1.2⟩, ?_⟩
  intro R hr
  rcases Finset.mem_union.mp hr.1 with hi | ho
  · exact p.2 ⟨hi, hr.2⟩
  · obtain ⟨F, _, ef⟩ := Finset.mem_image.mp ho
    rcases expand_cover K F with cover | dis
    · exact (I.hierarchy.2.1 _ p.1.1).2.trans (ef ▸ cover)
    · obtain ⟨x, hx⟩ := (I.hierarchy.2.1 _ d).1
      exact (Finset.disjoint_left.mp dis ((I.hierarchy.2.1 _ d).2 hx) (ef ▸ hr.2.1 hx)).elim

private theorem parent_outside {K : TreeCut L} (I : Tree K.branch Bool) (O : Tree K.leaves Bool)
    {D P : Finset X} (dm : D ∈ O.clusters) (two : 2 ≤ D.card) (p : Parent O D P) :
    Parent (combined K I O) (expand K D) (expand K P) := by
  have ds := (O.hierarchy.2.1 _ dm).2
  have ps := (O.hierarchy.2.1 _ p.1.1).2
  refine ⟨⟨Finset.mem_union_right _ (Finset.mem_image_of_mem _ p.1.1),
    expand_strict K ps p.1.2⟩, ?_⟩
  intro R hr
  rcases Finset.mem_union.mp hr.1 with hi | ho
  · exact (expand_out K ds two (hr.2.1.trans (I.hierarchy.2.1 _ hi).2)).elim
  · obtain ⟨F, hf, eqn⟩ := Finset.mem_image.mp ho
    subst R
    have fs := (O.hierarchy.2.1 _ hf).2
    exact expand_mono K (p.2 ⟨hf, ⟨reflect_sub K ds fs hr.2.1,
      fun fd => hr.2.2 (expand_mono K fd)⟩⟩)

private theorem inner_bad {K : TreeCut L} {I J : Tree K.branch Bool} (O P : Tree K.leaves Bool)
    {D : Finset X} (bad : D ∈ I.badEdges J) : D ∈ (combined K I O).badEdges (combined K J P) := by
  obtain ⟨hi, absent⟩ := Finset.mem_sdiff.mp bad
  obtain ⟨dm, size, _⟩ := Finset.mem_filter.mp hi
  have sub := (I.hierarchy.2.1 _ dm).2
  have ne : D ≠ L := fun eqn => K.proper.2 (eqn ▸ sub)
  exact Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨combined_in sub |>.mpr dm, size, ne⟩,
    fun h => absent ((combined_in sub).mp h)⟩

private theorem outer_internal {K : TreeCut L} (I : Tree K.branch Bool) (O : Tree K.leaves Bool)
    {D : Finset X} (hi : D ∈ internalClusters K.leaves O.clusters) :
    expand K D ∈ internalClusters L (combined K I O).clusters := by
  obtain ⟨dm, size, ne⟩ := Finset.mem_filter.mp hi
  have ds := (O.hierarchy.2.1 _ dm).2
  have root : expand K D ≠ L := fun h => ne (reflect_eq K ds le_rfl (h.trans (expand_root K).symm))
  exact Finset.mem_filter.mpr ⟨Finset.mem_union_right _ (Finset.mem_image_of_mem _ dm),
    expand_two K ds size, root⟩

private theorem outer_bad {K : TreeCut L} (I J : Tree K.branch Bool) {O P : Tree K.leaves Bool}
    {D : Finset X} (bad : D ∈ O.badEdges P) :
      expand K D ∈ (combined K I O).badEdges (combined K J P) := by
  obtain ⟨hi, absent⟩ := Finset.mem_sdiff.mp bad
  obtain ⟨dm, size, _⟩ := Finset.mem_filter.mp hi
  have ds := (O.hierarchy.2.1 _ dm).2
  refine Finset.mem_sdiff.mpr ⟨outer_internal I O hi, ?_⟩
  intro hg
  have inc := ((combined_out (expand_out K ds size)).mp hg).2
  exact absent (pack_expand K ds ▸ inc)

private theorem mixed_parts {K : TreeCut L} {I J : Tree K.branch Bool} {O P : Tree K.leaves Bool}
    (mixed : BadMixed (combined K I O) (combined K J P)) : BadMixed I J ∧ BadMixed O P := by
  constructor
  · intro D bad Q pq
    have par := parent_iff.mp pq
    have dm := (Finset.mem_filter.mp (Finset.mem_sdiff.mp bad).1).1
    have diff := mixed D (inner_bad O P bad) Q (parent_iff.mpr (parent_inside I O dm par))
    rwa [combined_label_in _ _ (I.hierarchy.2.1 _ dm).2,
      combined_label_in _ _ (I.hierarchy.2.1 _ par.1.1).2] at diff
  · intro D bad Q pq
    have par := parent_iff.mp pq
    obtain ⟨dm, size, _⟩ := Finset.mem_filter.mp (Finset.mem_sdiff.mp bad).1
    have diff := mixed (expand K D) (outer_bad I J bad) (expand K Q)
      (parent_iff.mpr (parent_outside I O dm size par))
    rwa [combined_label_out _ _ (O.hierarchy.2.1 _ dm).2 size,
      combined_label_out _ _ (O.hierarchy.2.1 _ par.1.1).2
        (size.trans (Finset.card_le_card par.1.2.1))] at diff

private theorem drop_inside {K : TreeCut L} {I J : Tree K.branch Bool} (O : Tree K.leaves Bool)
    {D : Finset X} (drop : I.Contracts D J) : (combined K I O).Contracts D (combined K J O) := by
  obtain ⟨dm, size, proper⟩ := Finset.mem_filter.mp drop.1
  have sub := (I.hierarchy.2.1 _ dm).2
  have root : D ≠ L := fun e => K.proper.2 (e ▸ sub)
  obtain ⟨Q, par, same⟩ := drop.2.1
  refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_union_left _ dm, size, root⟩,
    ⟨Q, parent_inside I O dm par, ?_⟩, ?_, ?_⟩
  · rw [combined_label_in _ _ sub, combined_label_in _ _ (I.hierarchy.2.1 _ par.1.1).2, same]
  · ext F
    change F ∈ combinedFamily K J O ↔ F ∈ (combinedFamily K I O).erase D
    rw [Finset.mem_erase]
    by_cases here : F ⊆ K.branch
    · rw [combined_in here, combined_in here, drop.2.2.1, Finset.mem_erase]
    · rw [combined_out here, combined_out here]
      exact (and_iff_right (show F ≠ D from fun eqn => here (eqn ▸ sub))).symm
  · intro F ne
    by_cases here : F ⊆ K.branch
    · rw [combined_label_in _ _ here, combined_label_in _ _ here, drop.2.2.2 _ ne]
    · simp [combined, here]

private theorem drop_outside {K : TreeCut L} (I : Tree K.branch Bool) {O P : Tree K.leaves Bool}
    {D : Finset X} (drop : O.Contracts D P) :
      (combined K I O).Contracts (expand K D) (combined K I P) := by
  obtain ⟨dm, size, _⟩ := Finset.mem_filter.mp drop.1
  have ds := (O.hierarchy.2.1 _ dm).2
  obtain ⟨Q, par, same⟩ := drop.2.1
  refine ⟨outer_internal I O drop.1, ⟨_, parent_outside I O dm size par, ?_⟩, ?_, ?_⟩
  · rw [combined_label_out _ _ ds size, combined_label_out _ _ (O.hierarchy.2.1 _ par.1.1).2
      (size.trans (Finset.card_le_card par.1.2.1)), same]
  · ext F
    change F ∈ combinedFamily K I P ↔ F ∈ (combinedFamily K I O).erase (expand K D)
    rw [Finset.mem_erase]
    by_cases here : F ⊆ K.branch
    · rw [combined_in here, combined_in here]
      exact (and_iff_right (show F ≠ expand K D from fun e => expand_out K ds size (e ▸ here))).symm
    · rw [combined_out here, combined_out here, drop.2.2.1, Finset.mem_erase]
      by_cases sat : expand K (pack K F) = F
      · have eqn : pack K F = D ↔ F = expand K D :=
          ⟨fun h => sat.symm.trans (congrArg (expand K) h), fun h => h ▸ pack_expand K ds⟩
        simp [sat, eqn]
      · simp [sat]
  · intro F ne
    by_cases here : F ⊆ K.branch
    · rw [combined_label_in _ _ here, combined_label_in _ _ here]
    by_cases sat : expand K (pack K F) = F
    · have nd : pack K F ≠ D := fun h => ne (sat.symm.trans (congrArg (expand K) h))
      simp [combined, here, sat, drop.2.2.2 _ nd]
    · simp [combined, here, sat]

omit [DecidableEq X] in
private theorem diff_site {R : Finset X} {T U : Tree R Bool} {D : Finset X}
    (diff : T.label D ≠ U.label D) : D ⊆ R ∧ 2 ≤ D.card := by
  by_cases present : T.label D = none
  · obtain ⟨hm, size⟩ := (U.labeled D).mp (fun h => diff (present.trans h.symm))
    exact ⟨(U.hierarchy.2.1 _ hm).2, size⟩
  · obtain ⟨hm, size⟩ := (T.labeled D).mp present
    exact ⟨(T.hierarchy.2.1 _ hm).2, size⟩

private theorem flip_inside {K : TreeCut L} {I J : Tree K.branch Bool} (O : Tree K.leaves Bool)
    (flip : I.Flips J) : (combined K I O).Flips (combined K J O) := by
  obtain ⟨top, D, diff, uniq⟩ := flip
  have sub := (diff_site diff).1
  apply specify_flip (D := D)
  · change combinedFamily K I O = combinedFamily K J O
    simp [combinedFamily, top]
  · rwa [combined_label_in _ _ sub, combined_label_in _ _ sub]
  · intro F ne
    by_cases here : F ⊆ K.branch
    · rw [combined_label_in _ _ here, combined_label_in _ _ here]
      exact not_ne_iff.mp fun h => ne (uniq F h)
    · simp [combined, here]

private theorem flip_outside {K : TreeCut L} (I : Tree K.branch Bool) {O P : Tree K.leaves Bool}
    (flip : O.Flips P) : (combined K I O).Flips (combined K I P) := by
  obtain ⟨top, D, diff, uniq⟩ := flip
  obtain ⟨sub, size⟩ := diff_site diff
  apply specify_flip (D := expand K D)
  · change combinedFamily K I O = combinedFamily K I P
    simp [combinedFamily, top]
  · rwa [combined_label_out _ _ sub size, combined_label_out _ _ sub size]
  · intro F ne
    by_cases here : F ⊆ K.branch
    · rw [combined_label_in _ _ here, combined_label_in _ _ here]
    by_cases sat : expand K (pack K F) = F
    · have same : O.label (pack K F) = P.label (pack K F) := not_ne_iff.mp fun h =>
        ne (sat.symm.trans (congrArg (expand K) (uniq _ h)))
      simp [combined, here, sat, same]
    · simp [combined, here, sat]

private def innerHom (K : TreeCut L) (O : Tree K.leaves Bool) :
    editGraph K.branch Bool →g editGraph L Bool where
  toFun I := combined K I O
  map_rel' {I J} adj := by
    rcases adj.2 with (⟨D, drop⟩ | flip) | (⟨D, add⟩ | flip)
    · exact contract_adj (drop_inside O drop)
    · exact flip_adj (flip_inside O flip)
    · exact (contract_adj (drop_inside O add)).symm
    · exact (flip_adj (flip_inside O flip)).symm

private def outerHom (K : TreeCut L) (I : Tree K.branch Bool) :
    editGraph K.leaves Bool →g editGraph L Bool where
  toFun O := combined K I O
  map_rel' {O P} adj := by
    rcases adj.2 with (⟨D, drop⟩ | flip) | (⟨D, add⟩ | flip)
    · exact contract_adj (drop_outside I drop)
    · exact flip_adj (flip_outside I flip)
    · exact (contract_adj (drop_outside I add)).symm
    · exact (flip_adj (flip_outside I flip)).symm

private theorem combine_walk {K : TreeCut L} {I J : Tree K.branch Bool} {O P : Tree K.leaves Bool}
    (a : (editGraph K.branch Bool).Walk I J) (b : (editGraph K.leaves Bool).Walk O P) :
    ∃ w : (editGraph L Bool).Walk (combined K I O) (combined K J P),
      w.length = a.length + b.length := by
  let first := a.map (innerHom K O)
  let second := b.map (outerHom K J)
  refine ⟨first.append second, (SimpleGraph.Walk.length_append first second).trans ?_⟩
  exact congrArg₂ Nat.add (SimpleGraph.Walk.length_map (innerHom K O) a)
    (SimpleGraph.Walk.length_map (outerHom K J) b)

private theorem combined_disagreements {K : TreeCut L} (I J : Tree K.branch Bool)
    (O P : Tree K.leaves Bool) :
    (disagreements I J).card + (disagreements O P).card ≤
      (disagreements (combined K I O) (combined K J P)).card := by
  classical
  let A := disagreements I J
  let B := disagreements O P
  let U := disagreements (combined K I O) (combined K J P)
  have aInto : A ⊆ U := by
    intro D hd
    have diff := mem_iff.mp hd
    have sub := (diff_site diff).1
    apply mem_iff.mpr
    rwa [combined_label_in _ _ sub, combined_label_in _ _ sub]
  have bInto : B.image (expand K) ⊆ U := by
    intro E he
    obtain ⟨D, hd, rfl⟩ := Finset.mem_image.mp he
    have diff := mem_iff.mp hd
    obtain ⟨sub, size⟩ := diff_site diff
    apply mem_iff.mpr
    rwa [combined_label_out _ _ sub size, combined_label_out _ _ sub size]
  have separate : Disjoint A (B.image (expand K)) := by
    apply Finset.disjoint_left.mpr
    intro F hf inside
    obtain ⟨D, hd, rfl⟩ := Finset.mem_image.mp inside
    obtain ⟨sub, size⟩ := diff_site (mem_iff.mp hd)
    exact expand_out K sub size (diff_site (mem_iff.mp hf)).1
  have inject : (B.image (expand K)).card = B.card := Finset.card_image_of_injOn fun D hd F hf =>
    reflect_eq K (diff_site (mem_iff.mp hd)).1 (diff_site (mem_iff.mp hf)).1
  have sum := Finset.card_le_card (Finset.union_subset aInto bInto)
  rwa [Finset.card_union_of_disjoint separate, inject] at sum

end TreeCut

/-! ### Maximal subtrees and the common clusters indexing them -/

/-- **Roots of the shared-split pieces.** The indices are $\{R\in H_T\cap H_U:R=L\text{ or
}|R|\ge2\}$. Including $L$ also covers the degenerate hierarchy with one non-reference taxon.

Source: [S. Briand et al., *A generalized Robinson–Foulds distance for labeled trees*
(Lemmas 2–3) (not read; unverified)][briand2020labeledRF]; hierarchy formulation derived here. -/
def sharedRoots (T U : Tree L Λ) : Finset (Finset X) :=
  (T.clusters ∩ U.clusters).filter fun R => R = L ∨ 2 ≤ R.card

/-- **Edges of a piece at a common root.** The piece below $R$ contains exactly the edges $D$ of
$T$ with $D\subseteq R$ for which no shared cluster $G$ lies strictly between $D$ and $R$.
The boundary edge at $R$ itself is included. In symbols,
$S_R(T,U)=\{D\in H_T:D\subseteq R,\;\nexists G\in H_T\cap H_U,\;D\subsetneq G\subsetneq R\}$.

Source: [S. Briand et al., *A generalized Robinson–Foulds distance for labeled trees*
(Lemmas 2–3) (not read; unverified)][briand2020labeledRF]; hierarchy formulation derived here. -/
def pieceEdges (T U : Tree L Λ) (R : Finset X) : Finset (Finset X) :=
  T.clusters.filter fun D => D ⊆ R ∧ ∀ G ∈ T.clusters ∩ U.clusters, D ⊂ G → ¬G ⊂ R

/-- **Paired maximal subtrees.** For the common root set $G$, the pairs are
$\{(S_R(T,U),S_R(U,T)):R\in G\}$, where $S_R$ is the edge family below $R$ with no intervening
common cluster.

Source: [S. Briand et al., *A generalized Robinson–Foulds distance for labeled trees*
(Lemmas 2–3) (not read; unverified)][briand2020labeledRF]; hierarchy formulation derived here. -/
def componentPairs (T U : Tree L Λ) :=
  (sharedRoots T U).image fun R => (pieceEdges T U R, pieceEdges U T R)

private theorem roots_mem {T U : Tree L Λ} {R : Finset X} : R ∈ sharedRoots T U ↔
    R ∈ T.clusters ∧ R ∈ U.clusters ∧ (R = L ∨ 2 ≤ R.card) := by
  unfold sharedRoots
  simp only [Finset.mem_filter, Finset.mem_inter, and_assoc]

private theorem piece_mem {T U : Tree L Λ} {R D : Finset X} : D ∈ pieceEdges T U R ↔
    D ∈ T.clusters ∧ D ⊆ R ∧ ∀ G ∈ T.clusters ∩ U.clusters, D ⊂ G → ¬G ⊂ R := Finset.mem_filter

private theorem root_in_piece {T U : Tree L Λ} {R : Finset X} (hr : R ∈ T.clusters) :
    R ∈ pieceEdges T U R := piece_mem.mpr ⟨hr, le_rfl, fun _ _ rg gr => rg.2 gr.1⟩

private theorem shared_child {T U : Tree L Λ} {R : Finset X} (r : R ∈ T.clusters)
    (two : 2 ≤ R.card)
    {x : X} (hx : x ∈ R) : ∃ F ∈ pieceEdges T U R, F ∈ U.clusters ∧ x ∈ F ∧ F ⊂ R := by
  classical
  let H := (T.clusters ∩ U.clusters).filter fun F => x ∈ F ∧ F ⊂ R
  have hl := (T.hierarchy.2.1 _ r).2 hx
  have small : {x} ⊂ R := Finset.ssubset_iff_subset_ne.mpr
    ⟨Finset.singleton_subset_iff.mpr hx, fun e => by simp [← e] at two⟩
  have single : {x} ∈ H := Finset.mem_filter.mpr ⟨Finset.mem_inter.mpr ⟨T.hierarchy.2.2.1 _ hl,
    U.hierarchy.2.2.1 _ hl⟩, Finset.mem_singleton_self _, small⟩
  obtain ⟨F, hf, best⟩ := H.exists_max_image Finset.card ⟨_, single⟩
  obtain ⟨both, xf, fr⟩ := Finset.mem_filter.mp hf
  refine ⟨F, piece_mem.mpr ⟨(Finset.mem_inter.mp both).1, fr.1, ?_⟩,
    (Finset.mem_inter.mp both).2, xf, fr⟩
  intro G hg fg gr
  exact (Nat.not_le_of_lt (Finset.card_lt_card fg))
    (best G (Finset.mem_filter.mpr ⟨hg, fg.1 xf, gr⟩))

private theorem piece_bad {T U : Tree L Λ} {R : Finset X} (root : R ∈ sharedRoots T U) :
    T.BadSubtree U (pieceEdges T U R) := by
  obtain ⟨rt, ru, _⟩ := roots_mem.mp root
  have rIn : R ∈ pieceEdges T U R := root_in_piece rt
  refine ⟨⟨⟨R, rIn⟩, fun _ hd => (piece_mem.mp hd).1, ?_⟩, ?_⟩
  · intro D dt straddled
    obtain ⟨⟨A, ha, ad⟩, B, hb, out⟩ := straddled
    obtain ⟨at', ar, wall⟩ := piece_mem.mp ha
    obtain ⟨x, hx⟩ := (T.hierarchy.2.1 _ at').1
    have dr : D ⊆ R := by
      rcases T.hierarchy.2.2.2 _ dt _ rt with dr | rd | dis
      · exact dr
      · exact (out ((piece_mem.mp hb).2.1.trans rd)).elim
      · exact (Finset.disjoint_left.mp dis (ad.1 hx) (ar hx)).elim
    exact piece_mem.mpr ⟨dt, dr, fun G hg dg gr => wall G hg (ad.trans dg) gr⟩
  · intro D hd
    obtain ⟨dt, dr, wall⟩ := piece_mem.mp hd
    constructor
    · rintro ⟨⟨A, ha, ad⟩, B, hb, out⟩ du
      have strict : D ⊂ R := ⟨dr, fun rd => out ((piece_mem.mp hb).2.1.trans rd)⟩
      exact (piece_mem.mp ha).2.2 D (Finset.mem_inter.mpr ⟨dt, du⟩) ad strict
    · intro absent
      have strict : D ⊂ R := Finset.ssubset_iff_subset_ne.mpr ⟨dr, fun e => absent (e ▸ ru)⟩
      obtain ⟨x, hx⟩ := (T.hierarchy.2.1 _ dt).1
      have pos := Finset.card_pos.mpr (show D.Nonempty from ⟨x, hx⟩)
      have lt := Finset.card_lt_card strict
      obtain ⟨F, hf, fu, xf, fr⟩ := shared_child (T := T) (U := U) rt (by omega) (dr hx)
      have ft := (piece_mem.mp hf).1
      have no : ¬D ⊆ F := fun df => wall F (Finset.mem_inter.mpr ⟨ft, fu⟩)
        (Finset.ssubset_iff_subset_ne.mpr ⟨df, fun e => absent (e ▸ fu)⟩) fr
      rcases T.hierarchy.2.2.2 _ ft _ dt with fd | df | dis
      · exact ⟨⟨F, hf, fd, no⟩, R, rIn, strict.2⟩
      · exact (no df).elim
      · exact (Finset.disjoint_left.mp dis xf hx).elim

omit [DecidableEq X] in
private theorem unstraddled_good {T U : Tree L Λ} {S : Finset (Finset X)}
    (bad : T.BadSubtree U S)
    {D : Finset X} (dt : D ∈ T.clusters) (du : D ∈ U.clusters) : ¬ Tree.Straddles S D :=
      fun cross =>
  (bad.2 D (bad.1.2.2 D dt cross)).mp cross du

private theorem piece_maximal {T U : Tree L Λ} {R : Finset X} (root : R ∈ sharedRoots T U) :
    Maximal (T.BadSubtree U) (pieceEdges T U R) := by
  obtain ⟨rt, ru, sized⟩ := roots_mem.mp root
  refine ⟨piece_bad root, ?_⟩
  intro S bad subset D hd
  have rIn : R ∈ S := subset (root_in_piece rt)
  have dt := bad.1.2.1 hd
  have dr : D ⊆ R := by
    by_contra out
    rcases sized with eqn | two
    · exact out (eqn ▸ (T.hierarchy.2.1 _ dt).2)
    · obtain ⟨x, hx⟩ := (T.hierarchy.2.1 _ rt).1
      obtain ⟨F, hf, _, _, strict⟩ := shared_child (T := T) (U := U) rt two hx
      exact unstraddled_good bad rt ru ⟨⟨F, subset hf, strict⟩, D, hd, out⟩
  refine piece_mem.mpr ⟨dt, dr, ?_⟩
  intro G hg dg gr
  exact unstraddled_good bad (Finset.mem_inter.mp hg).1 (Finset.mem_inter.mp hg).2
    ⟨⟨D, hd, dg⟩, R, rIn, gr.2⟩

private theorem contained_in_piece {T U : Tree L Λ} {S : Finset (Finset X)}
    (bad : T.BadSubtree U S) :
    ∃ R ∈ sharedRoots T U, S ⊆ pieceEdges T U R := by
  classical
  let H := (sharedRoots T U).filter fun R => ∀ D ∈ S, D ⊆ R
  have root : L ∈ H := Finset.mem_filter.mpr
    ⟨roots_mem.mpr ⟨T.hierarchy.1, U.hierarchy.1, Or.inl rfl⟩,
    fun D h => (T.hierarchy.2.1 D (bad.1.2.1 h)).2⟩
  obtain ⟨R, hr, best⟩ := H.exists_min_image Finset.card ⟨_, root⟩
  obtain ⟨index, bounds⟩ := Finset.mem_filter.mp hr
  refine ⟨R, index, ?_⟩
  intro D hd
  have dt := bad.1.2.1 hd
  refine piece_mem.mpr ⟨dt, bounds D hd, ?_⟩
  intro G hg dg gr
  have pos := Finset.card_pos.mpr (T.hierarchy.2.1 _ dt).1
  have lt := Finset.card_lt_card dg
  have gi : G ∈ sharedRoots T U := roots_mem.mpr ⟨(Finset.mem_inter.mp hg).1,
    (Finset.mem_inter.mp hg).2, Or.inr (by omega)⟩
  have crosses : ∃ B ∈ S, ¬B ⊆ G := by
    by_contra! avoids
    exact (Nat.not_le_of_lt (Finset.card_lt_card gr)) (best G (Finset.mem_filter.mpr ⟨gi, avoids⟩))
  exact unstraddled_good bad (Finset.mem_inter.mp hg).1 (Finset.mem_inter.mp hg).2
    ⟨⟨D, hd, dg⟩, crosses⟩

private theorem piece_terminals {T U : Tree L Λ} {R : Finset X} :
    pieceEdges T U R ∩ U.clusters = pieceEdges U T R ∩ T.clusters := by
  ext D
  simp only [Finset.mem_inter, piece_mem, Finset.inter_comm U.clusters T.clusters]
  tauto

/-- **Matched maximal bad subtrees.** A maximal bad subtree has the form of the piece at a
common root $R$, and conversely. Its shared boundary edges determine $R$ as their greatest
cluster, so there is a unique maximal piece in the other tree with precisely those boundary
edges.

Source: [S. Briand et al., *A generalized Robinson–Foulds distance for labeled trees*
(Lemmas 2–3) (not read; unverified)][briand2020labeledRF]. -/
theorem maximal_bad_pairing {T U : Tree L Λ} {S : Finset (Finset X)} :
    (Maximal (T.BadSubtree U) S ↔ ∃ R ∈ sharedRoots T U, S = pieceEdges T U R) ∧
    (Maximal (T.BadSubtree U) S → ∃! S',
      Maximal (U.BadSubtree T) S' ∧ S ∩ U.clusters = S' ∩ T.clusters) := by
  classical
  have forward {A B : Tree L Λ} {P : Finset (Finset X)} (hm : Maximal (A.BadSubtree B) P) :
      ∃ R ∈ sharedRoots A B, P = pieceEdges A B R := by
    obtain ⟨R, root, incl⟩ := contained_in_piece hm.1
    exact ⟨R, root, le_antisymm incl (hm.2 (piece_bad root) incl)⟩
  refine ⟨⟨forward, ?_⟩, ?_⟩
  · rintro ⟨R, hr, rfl⟩
    exact piece_maximal hr
  · intro hm
    obtain ⟨R, hr, rfl⟩ := forward hm
    obtain ⟨rt, ru, shape⟩ := roots_mem.mp hr
    refine ⟨pieceEdges U T R, ⟨piece_maximal (roots_mem.mpr ⟨ru, rt, shape⟩), piece_terminals⟩, ?_⟩
    intro Q cert
    obtain ⟨F, hf, eqQ⟩ := forward cert.1
    obtain ⟨fu, ft, _⟩ := roots_mem.mp hf
    have terms := cert.2
    rw [eqQ] at terms
    have rLeft : R ∈ pieceEdges T U R ∩ U.clusters := Finset.mem_inter.mpr ⟨root_in_piece rt, ru⟩
    have fRight : F ∈ pieceEdges U T F ∩ T.clusters := Finset.mem_inter.mpr ⟨root_in_piece fu, ft⟩
    have rf := (piece_mem.mp (Finset.mem_inter.mp (terms ▸ rLeft)).1).2.1
    have fr := (piece_mem.mp (Finset.mem_inter.mp (terms.symm ▸ fRight)).1).2.1
    exact eqQ.trans (congrArg (pieceEdges U T) (Finset.Subset.antisymm fr rf))

/-- **Characterization of paired pieces.** A pair $(S,S')$ is indexed by a common root exactly
when both are maximal bad subtrees with the same terminal splits. Thus recording all the
common-root pairs records exactly the paired maximal bad subtrees rather than an arbitrary
partition into smaller pieces.

Source: [S. Briand et al., *A generalized Robinson–Foulds distance for labeled trees*
(Lemmas 2–3) (not read; unverified)][briand2020labeledRF]. -/
theorem mem_componentPairs_iff {T U : Tree L Λ} {S Q : Finset (Finset X)} :
    (S, Q) ∈ componentPairs T U ↔ Maximal (T.BadSubtree U) S ∧ Maximal (U.BadSubtree T) Q ∧
      S ∩ U.clusters = Q ∩ T.clusters := by
  constructor
  · intro indexed
    obtain ⟨R, root, both⟩ := Finset.mem_image.mp indexed
    have l := congrArg Prod.fst both
    have r := congrArg Prod.snd both
    change pieceEdges T U R = S at l
    change pieceEdges U T R = Q at r
    obtain ⟨rt, ru, size⟩ := roots_mem.mp root
    rw [← l, ← r]
    exact ⟨piece_maximal root, piece_maximal (roots_mem.mpr ⟨ru, rt, size⟩), piece_terminals⟩
  · rintro ⟨left, right, terminalsEq⟩
    obtain ⟨R, root, eqS⟩ := maximal_bad_pairing.1.mp left
    obtain ⟨rt, ru, size⟩ := roots_mem.mp root
    have alt : Maximal (U.BadSubtree T) (pieceEdges U T R) ∧
      S ∩ U.clusters = pieceEdges U T R ∩ T.clusters :=
      ⟨piece_maximal (roots_mem.mpr ⟨ru, rt, size⟩), eqS ▸ piece_terminals⟩
    obtain ⟨witness, _, unique⟩ := maximal_bad_pairing.2 left
    have eqQ : pieceEdges U T R = Q := (unique _ alt).trans (unique Q ⟨right, terminalsEq⟩).symm
    exact Finset.mem_image.mpr ⟨R, root, Prod.ext eqS.symm eqQ⟩

private theorem zero_cut_family {T U : Tree L Bool}
    (bad : T.badEdges U = internalClusters L T.clusters) :
      componentPairs T U = {(T.clusters, U.clusters)} := by
  classical
  have forbid {G : Finset X} (t : G ∈ T.clusters) (u : G ∈ U.clusters)
    (two : 2 ≤ G.card) (ne : G ≠ L) : False := by
    have h : G ∈ T.badEdges U := bad ▸ Finset.mem_filter.mpr ⟨t, two, ne⟩
    exact (Finset.mem_sdiff.mp h).2 u
  have roots : sharedRoots T U = {L} := by
    ext R
    rw [roots_mem, Finset.mem_singleton]
    refine ⟨fun h => ?_, fun e => by subst R; exact ⟨T.hierarchy.1, U.hierarchy.1, Or.inl rfl⟩⟩
    by_contra ne
    exact forbid h.1 h.2.1 (h.2.2.resolve_left ne) ne
  have edges {A B : Tree L Bool}
    (h : ∀ G ∈ A.clusters, G ∈ B.clusters → 2 ≤ G.card → G ≠ L → False) :
      pieceEdges A B L = A.clusters := by
    ext D
    refine ⟨fun hd => (piece_mem.mp hd).1,
      fun dm => piece_mem.mpr ⟨dm, (A.hierarchy.2.1 _ dm).2, ?_⟩⟩
    intro G hg dg gl
    have pos := Finset.card_pos.mpr (A.hierarchy.2.1 _ dm).1
    have lt := Finset.card_lt_card dg
    exact h _ (Finset.mem_inter.mp hg).1 (Finset.mem_inter.mp hg).2 (by omega) gl.ne
  have left := edges (A := T) (B := U) (fun _ ht hu => forbid ht hu)
  have right := edges (A := U) (B := T) (fun _ hu ht => forbid ht hu)
  unfold componentPairs
  simp only [roots, Finset.image_singleton, left, right]

namespace TreeCut

private theorem expand_in_branch (K : TreeCut L) {F : Finset X} (ne : F.Nonempty)
    (sub : F ⊆ K.leaves)
    (h : expand K F ⊆ K.branch) : F = {K.anchor} := by
  have small : F ⊆ {K.anchor} := reflect_sub K sub (Finset.singleton_subset_iff.mpr (anchor_leaf K))
    (by rwa [anchor_exp])
  obtain ⟨x, hx⟩ := ne
  exact Finset.Subset.antisymm small
    (Finset.singleton_subset_iff.mpr ((Finset.mem_singleton.mp (small hx)) ▸ hx))

private theorem reflect_strict (K : TreeCut L) {D F : Finset X} (ds : D ⊆ K.leaves)
    (fs : F ⊆ K.leaves)
    (lt : expand K D ⊂ expand K F) : D ⊂ F :=
      ⟨reflect_sub K ds fs lt.1, fun fd => lt.2 (expand_mono K fd)⟩

private theorem inner_region (K : TreeCut L) (I J : Tree K.branch Bool) (O P : Tree K.leaves Bool)
    {R : Finset X} (rs : R ⊆ K.branch) :
    pieceEdges (combined K I O) (combined K J P) R = pieceEdges I J R := by
  ext D
  rw [piece_mem, piece_mem]
  constructor
  · rintro ⟨mem, dr, wall⟩
    refine ⟨(combined_in (dr.trans rs)).mp mem, dr, ?_⟩
    intro G hg dg gr
    exact wall G (Finset.mem_inter.mpr ⟨Finset.mem_union_left _ (Finset.mem_inter.mp hg).1,
      Finset.mem_union_left _ (Finset.mem_inter.mp hg).2⟩) dg gr
  · rintro ⟨mem, dr, wall⟩
    refine ⟨Finset.mem_union_left _ mem, dr, ?_⟩
    intro G hg dg gr
    have gs := gr.1.trans rs
    exact wall G (Finset.mem_inter.mpr ⟨(combined_in gs).mp (Finset.mem_inter.mp hg).1,
      (combined_in gs).mp (Finset.mem_inter.mp hg).2⟩) dg gr

private theorem outer_region (K : TreeCut L) (I J : Tree K.branch Bool) (O P : Tree K.leaves Bool)
    {R : Finset X} (rs : R ⊆ K.leaves) (size : 2 ≤ R.card) :
    pieceEdges (combined K I O) (combined K J P) (expand K R) =
      (pieceEdges O P R).image (expand K) := by
  ext D
  rw [Finset.mem_image]
  constructor
  · intro hd
    obtain ⟨dm, dr, wall⟩ := piece_mem.mp hd
    obtain ⟨F, fm, rfl⟩ : ∃ F ∈ O.clusters, expand K F = D := by
      by_cases sub : D ⊆ K.branch
      · have inside := (combined_in sub).mp dm
        obtain ⟨x, hx⟩ := (I.hierarchy.2.1 _ inside).1
        have cover := (expand_cover K R).resolve_right
          (fun dis => Finset.disjoint_left.mp dis (sub hx) (dr hx))
        have eqn : D = K.branch := by_contra fun ne => wall K.branch
          (Finset.mem_inter.mpr ⟨Finset.mem_union_left _ I.hierarchy.1,
            Finset.mem_union_left _ J.hierarchy.1⟩)
          (Finset.ssubset_iff_subset_ne.mpr ⟨sub, ne⟩) ⟨cover, expand_out K rs size⟩
        exact ⟨{K.anchor}, O.hierarchy.2.2.1 _ (anchor_leaf K), (anchor_exp K).trans eqn.symm⟩
      · have mem := (combined_out sub).mp dm
        exact ⟨_, mem.2, mem.1⟩
    have fs := (O.hierarchy.2.1 _ fm).2
    refine ⟨F, piece_mem.mpr ⟨fm, reflect_sub K fs rs dr, ?_⟩, rfl⟩
    intro G hg fg gr
    have go := (Finset.mem_inter.mp hg).1
    exact wall (expand K G) (Finset.mem_inter.mpr
      ⟨Finset.mem_union_right _ (Finset.mem_image_of_mem _ go),
        Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_inter.mp hg).2)⟩)
      (expand_strict K (O.hierarchy.2.1 _ go).2 fg) (expand_strict K rs gr)
  · rintro ⟨F, hF, rfl⟩
    obtain ⟨fm, fr, wall⟩ := piece_mem.mp hF
    obtain ⟨fnz, fs⟩ := O.hierarchy.2.1 _ fm
    refine piece_mem.mpr ⟨Finset.mem_union_right _ (Finset.mem_image_of_mem _ fm),
      expand_mono K fr, ?_⟩
    intro G hg fg gr
    have out : ¬G ⊆ K.branch := by
      intro gc
      have eqn := expand_in_branch K fnz fs (fg.1.trans gc)
      exact fg.2 ((eqn ▸ anchor_exp K) ▸ gc)
    obtain ⟨sat, go⟩ := (combined_out out).mp (Finset.mem_inter.mp hg).1
    have gp := ((combined_out out).mp (Finset.mem_inter.mp hg).2).2
    have gs := (O.hierarchy.2.1 _ go).2
    exact wall (pack K G) (Finset.mem_inter.mpr ⟨go, gp⟩)
      (reflect_strict K fs gs (by rwa [sat])) (reflect_strict K gs rs (by rwa [sat]))

private theorem component_cut (K : TreeCut L) (T U : Tree L Bool) (ht : K.branch ∈ T.clusters)
    (hu : K.branch ∈ U.clusters) : componentPairs T U =
    componentPairs (inside K T ht) (inside K U hu) ∪
      (componentPairs (outside K T ht) (outside K U hu)).image
        (fun pair => (pair.1.image K.expand, pair.2.image K.expand)) := by
  classical
  let I := inside K T ht
  let J := inside K U hu
  let O := outside K T ht
  let P := outside K U hu
  let A := combined K I O
  let B := combined K J P
  have liftR {R : Finset X} (r : R ∈ sharedRoots O P) :
      expand K R ∈ sharedRoots A B ∧ 2 ≤ R.card := by
    obtain ⟨ro, rp, size⟩ := roots_mem.mp r
    have two := size.elim (fun eqn => eqn ▸ leaves_two K) id
    exact ⟨roots_mem.mpr ⟨Finset.mem_union_right _ (Finset.mem_image_of_mem _ ro),
      Finset.mem_union_right _ (Finset.mem_image_of_mem _ rp),
        Or.inr (expand_two K (O.hierarchy.2.1 _ ro).2 two)⟩, two⟩
  suffices joined : componentPairs A B = componentPairs I J ∪ (componentPairs O P).image
      (fun pair => (pair.1.image K.expand, pair.2.image K.expand)) by
    simpa only [A, B, I, J, O, P, assemble_cut] using joined
  ext pair
  simp only [Finset.mem_union]
  constructor
  · intro hp
    obtain ⟨R, hr, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨ra, rb, shape⟩ := roots_mem.mp hr
    have two : 2 ≤ R.card :=
      shape.elim (fun e => e ▸ K.size.trans (Finset.card_le_card K.proper.1)) id
    by_cases rs : R ⊆ K.branch
    · left
      exact Finset.mem_image.mpr
        ⟨R, roots_mem.mpr ⟨(combined_in rs).mp ra, (combined_in rs).mp rb, Or.inr two⟩,
        by rw [← inner_region K I J O P rs, ← inner_region K J I P O rs]⟩
    · right
      obtain ⟨sat, ro⟩ := (combined_out rs).mp ra
      have rp := ((combined_out rs).mp rb).2
      have leaf := (O.hierarchy.2.1 _ ro).2
      have ne : pack K R ≠ {K.anchor} := fun e => rs (by rw [← sat, e, anchor_exp])
      have sz := two_of_expand K leaf ne (by rwa [sat])
      have root : pack K R ∈ sharedRoots O P := roots_mem.mpr ⟨ro, rp, Or.inr sz⟩
      refine Finset.mem_image.mpr ⟨_, Finset.mem_image.mpr ⟨pack K R, root, rfl⟩, ?_⟩
      change ((pieceEdges O P (pack K R)).image K.expand,
        (pieceEdges P O (pack K R)).image K.expand) = _
      rw [← outer_region K I J O P leaf sz, ← outer_region K J I P O leaf sz, sat]
  · rintro (inner | outer)
    · obtain ⟨R, hr, rfl⟩ := Finset.mem_image.mp inner
      obtain ⟨ri, rj, shape⟩ := roots_mem.mp hr
      have sub := (I.hierarchy.2.1 _ ri).2
      have root : R ∈ sharedRoots A B := roots_mem.mpr
        ⟨Finset.mem_union_left _ ri, Finset.mem_union_left _ rj,
        Or.inr (shape.elim (fun e => e ▸ K.size) id)⟩
      refine Finset.mem_image.mpr ⟨R, root, ?_⟩
      exact Prod.ext (inner_region K I J O P sub) (inner_region K J I P O sub)
    · obtain ⟨_, hp, rfl⟩ := Finset.mem_image.mp outer
      obtain ⟨R, hr, rfl⟩ := Finset.mem_image.mp hp
      obtain ⟨root, two⟩ := liftR hr
      have rs := (O.hierarchy.2.1 _ (roots_mem.mp hr).1).2
      exact Finset.mem_image.mpr ⟨expand K R, root,
        Prod.ext (outer_region K I J O P rs two) (outer_region K J I P O rs two)⟩

end TreeCut

/-- **Paired contractions along shared splits.** Cutting a shared internal edge gives an inner
and an outer pair. Their edit counts add. In a pair with no shared internal split, contract both
trees by center flips, compare the two star labels, and reverse the edits on the second tree. The
cost in that piece is $k+m+f+g+s$ for $k,m$ contractions, $f,g$ center flips and $s\in\{0,1\}$
label-matching flips. The recursion cuts only shared internal edges and leaves none inside a piece.

Source: [S. Briand et al., *A generalized Robinson–Foulds distance for labeled trees*
(Lemmas 2–3, 6–7 and Theorem 2) (not read; unverified)][briand2020labeledRF]. -/
inductive PairedSchedule {X Λ : Type} [DecidableEq X] : {R : Finset X} → Tree R Λ → Tree R Λ →
    Finset (Finset (Finset X) × Finset (Finset X)) → ℕ → Prop
  /-- **An undivided pair.** When neither tree has a shared internal edge, the two greedy
  reductions and a possible extra flip use $k+m+f+g+s$ edits.

Source: [S. Briand et al., *A generalized Robinson–Foulds distance for labeled trees*
  (Theorem 2) (not read; unverified)][briand2020labeledRF]. -/
  | piece {R : Finset X} {T U A B : Tree R Λ} {k m f g s : ℕ}
      (allLeft : T.badEdges U = internalClusters R T.clusters)
      (allRight : U.badEdges T = internalClusters R U.clusters)
      (left : ContractTree T A f k) (right : ContractTree U B g m)
      (join : (A = B ∧ s = 0) ∨ (A.Flips B ∧ s = 1)) :
        PairedSchedule T U {(T.clusters, U.clusters)} (k+m+f+g+s)
  /-- **Cutting at a shared split.** The cost is $i+o$ for the schedules on the two sides.

Source: [S. Briand et al., *A generalized Robinson–Foulds distance for labeled trees*
  (Lemmas 2–3 and Theorem 2) (not read; unverified)][briand2020labeledRF]. -/
  | separate {R : Finset X} {T U : Tree R Λ} {i o : ℕ}
      {inPairs outPairs : Finset (Finset (Finset X) × Finset (Finset X))} (K : TreeCut R)
      (ht : K.branch ∈ T.clusters) (hu : K.branch ∈ U.clusters)
      (inner : PairedSchedule (K.inside T ht) (K.inside U hu) inPairs i)
      (outer : PairedSchedule (K.outside T ht) (K.outside U hu) outPairs o) :
      PairedSchedule T U
        (inPairs ∪ outPairs.image (fun pair => (pair.1.image K.expand, pair.2.image K.expand)))
        (i + o)

private theorem schedule_walk {T U : Tree L Bool} {d : ℕ}
    {pieces : Finset (Finset (Finset X) × Finset (Finset X))}
    (plan : PairedSchedule T U pieces d) :
    ∃ w : (editGraph L Bool).Walk T U, w.length = d := by
  induction plan with
  | piece _ _ left right join => exact joined_walk left right join
  | @separate R T U i o _ _ K ht hu _ _ inner outer =>
    obtain ⟨a, ac⟩ := inner
    obtain ⟨b, bc⟩ := outer
    obtain ⟨w, cost⟩ := K.combine_walk a b
    exact ⟨w.copy (K.assemble_cut T ht) (K.assemble_cut U hu), by
      rw [SimpleGraph.Walk.length_copy, cost, ac, bc]⟩

private theorem mixed_if_bad {T U : Tree L Bool}
    (allB : T.badEdges U = internalClusters L T.clusters)
    (m : BadMixed T U) : Mixed T := fun D hd P _ par => m D (allB ▸ hd) P par

private theorem core_schedule {L : Finset X} (T U : Tree L Bool)
    (mt : BadMixed T U) (mu : BadMixed U T) :
    ∃ d, PairedSchedule T U (componentPairs T U) d ∧ d ≤ 2 * (disagreements T U).card := by
  classical
  by_cases shared : ∃ C ∈ internalClusters L T.clusters, C ∈ U.clusters
  · obtain ⟨C, hi, hU⟩ := shared
    obtain ⟨ht, size, ne⟩ := Finset.mem_filter.mp hi
    obtain ⟨nonemp, sub⟩ := T.hierarchy.2.1 C ht
    obtain ⟨a, ha⟩ := nonemp
    let K : TreeCut L := ⟨C, a, ha, Finset.ssubset_iff_subset_ne.mpr ⟨sub, ne⟩, size⟩
    have mixed : BadMixed (K.combined (K.inside T ht) (K.outside T ht))
        (K.combined (K.inside U hU) (K.outside U hU)) := by rwa [K.assemble_cut, K.assemble_cut]
    have rev : BadMixed (K.combined (K.inside U hU) (K.outside U hU))
        (K.combined (K.inside T ht) (K.outside T ht)) := by rwa [K.assemble_cut, K.assemble_cut]
    obtain ⟨mi, mo⟩ := TreeCut.mixed_parts mixed
    obtain ⟨ui, uo⟩ := TreeCut.mixed_parts rev
    have smallI : K.branch.card < L.card := Finset.card_lt_card K.proper
    have smallO : K.leaves.card < L.card := Finset.card_lt_card (TreeCut.proper_leaves K)
    obtain ⟨i, inner, ib⟩ := core_schedule (K.inside T ht) (K.inside U hU) mi ui
    obtain ⟨o, outer, ob⟩ := core_schedule (K.outside T ht) (K.outside U hU) mo uo
    have sum := TreeCut.combined_disagreements (K := K) (K.inside T ht) (K.inside U hU)
      (K.outside T ht) (K.outside U hU)
    rw [K.assemble_cut, K.assemble_cut] at sum
    refine ⟨i+o, ?_, by omega⟩
    rw [TreeCut.component_cut K T U ht hU]
    exact .separate K ht hU inner outer
  · have allL : T.badEdges U = internalClusters L T.clusters := by
      ext C
      unfold Tree.badEdges
      rw [Finset.mem_sdiff]
      exact ⟨And.left, fun hi => ⟨hi, fun hu => shared ⟨C, hi, hu⟩⟩⟩
    have allR : U.badEdges T = internalClusters L U.clusters := by
      ext C
      unfold Tree.badEdges
      rw [Finset.mem_sdiff]
      exact ⟨And.left, fun hi => ⟨hi, fun ht => shared
        ⟨C, Finset.mem_filter.mpr ⟨ht, (Finset.mem_filter.mp hi).2⟩,
        (Finset.mem_filter.mp hi).1⟩⟩⟩
    rw [zero_cut_family allL]
    by_cases pos : 0 < E T + E U
    · have two : 2 ≤ L.card := by
        have bound (W : Tree L Bool) (nz : 0 < E W) : 2 ≤ L.card := by
          obtain ⟨C, hc⟩ := Finset.card_pos.mp nz
          obtain ⟨hm, size, _⟩ := Finset.mem_filter.mp hc
          exact size.trans (Finset.card_le_card (W.hierarchy.2.1 _ hm).2)
        by_cases nz : 0 < E T
        · exact bound T nz
        · exact bound U (by omega)
      obtain ⟨A, B, s, left, right, join, price⟩ :=
        stitch (mixed_if_bad allL mt) (mixed_if_bad allR mu) two pos
      have low := bad_le_disagreement T U
      rw [allL, allR] at low
      change E T + E U ≤ _ at low
      exact ⟨_, .piece allL allR left right join, by omega⟩
    · have st := Finset.card_eq_zero.mp (show E T = 0 by omega)
      have su := Finset.card_eq_zero.mp (show E U = 0 by omega)
      by_cases same : T.label L = U.label L
      · exact ⟨0, .piece (s := 0) allL allR (.star st) (.star su)
          (Or.inl ⟨(star_agree st su).1 same, rfl⟩), Nat.zero_le _⟩
      · have diff := Finset.card_pos.mpr
          (show (disagreements T U).Nonempty from ⟨L, mem_iff.mpr same⟩)
        exact ⟨1, .piece (s := 1) allL allR (.star st) (.star su)
          (Or.inr ⟨(star_agree st su).2 same, rfl⟩), by omega⟩
termination_by L.card

private theorem exact_pre_cost {T V : Tree L Bool} {f k : ℕ} (r : Reduction T V f k) (z : f = 0)
    (U : Tree L Bool) (kept : ∀ D ∈ T.clusters, D ∈ U.clusters → D ∈ V.clusters) :
      δ T U = δ V U + k := by
  induction r with
  | nil => simp
  | flip => omega
  | @contract T A V C f c step tail ih =>
    have bad : C ∈ T.badEdges U := by
      apply Finset.mem_sdiff.mpr
      refine ⟨step.1, fun hc => ?_⟩
      have hv := kept C (Finset.mem_filter.mp step.1).1 hc
      have ha := (keep_label tail z C hv).1
      exact Finset.notMem_erase C T.clusters (step.2.2.1 ▸ ha)
    have next := ih z (fun D hd hu => kept D (Finset.mem_of_mem_erase (step.2.2.1 ▸ hd)) hu)
    rw [monochrome_bad_distance bad step, next, Nat.cast_add, Nat.cast_one, add_assoc]

/-- **Two-approximation for labeled tree edit distance.** First contract every nonmixed bad edge
on both sides, decreasing the distance by one per contraction. Cut the resulting trees along
shared internal splits; on each remaining pair run the greedy center contraction, match the
star labels with at most one flip, and reverse the other side's edits. These operations form
an edit walk of total length $d\le2\delta(T,U)$, including all initial contractions. Here
$\delta$ is shortest-path distance in the original unit-edit graph, which also permits deleting
and restoring shared splits.

Source: [S. Briand et al., *A generalized Robinson–Foulds distance for labeled trees*
(Lemmas 4, 6–7 and Theorems 1–2) (not read; unverified)][briand2020labeledRF]. -/
theorem labeled_edit_two_approx (T U : Tree L Bool) : ∃ V W n,
    Reduction T V 0 (monochromeBad T U).card ∧ Reduction U W 0 (monochromeBad U T).card ∧
    V.clusters = T.clusters \ monochromeBad T U ∧ W.clusters = U.clusters \ monochromeBad U T ∧
    V.clusters ∩ W.clusters = T.clusters ∩ U.clusters ∧ BadMixed V W ∧ BadMixed W V ∧
    δ T U = δ V W + (monochromeBad T U).card + (monochromeBad U T).card ∧
      PairedSchedule V W (componentPairs V W) n ∧
    ∃ w : (editGraph L Bool).Walk T U,
      w.length = (monochromeBad T U).card + (monochromeBad U T).card + n ∧
      (w.length : ℕ∞) ≤ 2 * δ T U := by
  obtain ⟨V, W, left, right, lv, rwc, same, mv, mw⟩ := reduce_monochrome_bad T U
  have eqL := exact_pre_cost left rfl U (fun D hd hu => (pre_good lv hu).mpr hd)
  have eqR := exact_pre_cost right rfl V
    (fun D hu hv => (pre_good rwc (Finset.sdiff_subset (lv ▸ hv))).mpr hu)
  have cost : δ T U = δ V W + (monochromeBad T U).card + (monochromeBad U T).card := by
    have comm (A B : Tree L Bool) : δ A B = δ B A := SimpleGraph.edist_comm
    rw [eqL, comm V U, eqR, comm W V, add_right_comm]
  obtain ⟨n, sched, upper⟩ := core_schedule V W mv mw
  obtain ⟨p, hp⟩ := reduction_walk left
  obtain ⟨q, hq⟩ := reduction_walk right
  obtain ⟨r, hr⟩ := schedule_walk sched
  let w := p.append (r.append q.reverse)
  have len : w.length = (monochromeBad T U).card + (monochromeBad U T).card + n := by
    simp only [w, SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_reverse, hp, hq, hr]
    omega
  refine ⟨V, W, n, left, right, lv, rwc, same, mv, mw, cost, sched, w, len, ?_⟩
  have core : (n : ℕ∞) ≤ 2 * δ V W := (Nat.cast_le.mpr upper).trans (by
    simpa using (mul_le_mul_right (disagreement_bound V W) (2 : ℕ∞)))
  rw [len, Nat.cast_add, Nat.cast_add, cost, mul_add, mul_add]
  calc
    _ ≤ ((monochromeBad T U).card : ℕ∞) + (monochromeBad U T).card + 2 * δ V W :=
      add_le_add_right core _
    _ ≤ ((monochromeBad T U).card : ℕ∞) + (monochromeBad U T).card + 2 * δ V W +
          ((monochromeBad T U).card + (monochromeBad U T).card) := le_self_add
    _ = _ := by simp only [two_mul]; ac_rfl
end Domains.Biology.Phylogenetics.MixedTreeContraction
