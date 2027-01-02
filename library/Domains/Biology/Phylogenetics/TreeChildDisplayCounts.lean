/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Phylogenetics.DisplayCountDecomposition
public import Domains.Biology.Phylogenetics.ReticulationDisplayWitness
public import MathlibExt.Combinatorics.SimpleGraph.BlockGraph

/-!
**Initial sharp bounds for triangle-free tree-child networks.** The display counts are exactly
one and two with zero and one reticulations. With two reticulations there are at least two
displays. These statements concern trees up to leaf-labelled isomorphism, not switchings.

Source: [ATLAS, *Sharp lower bound on the number of trees displayed by a tree-child network*
(Theorem, initial cases)][atlasTreeChildDisplayCounts].
-/

public section

open SimpleGraph Domains.Biology.Phylogenetics.TreeOfBlobs

namespace Domains.Biology.Phylogenetics.TreeChildDisplayCounts

variable {X V E : Type*} [Finite V] [Finite E] (N : RootedBinaryNetwork X V E)

private theorem edge_balance : Nat.card E + 1 = Nat.card V + Nat.card N.Reticulation := by
  classical
  have instV : Fintype V := Fintype.ofFinite V
  set d := fun v : V => Nat.card {f // N.tgt f = v}
  have hpoint (v : V) : d v + (if v = N.root then 1 else 0) =
      1 + (if d v = 2 then 1 else 0) := by
    by_cases hv : v = N.root
    · simp [hv, d, N.indeg_root]
    · rcases N.degree_cases v hv with h | h | h <;> simp [hv, d, h.1]
  have hsum := Finset.sum_congr (s₁ := Finset.univ) rfl (fun v _ => hpoint v)
  have hdegree : ∑ v, d v = Nat.card E :=
    Nat.card_sigma.symm.trans (Nat.card_congr (Equiv.sigmaFiberEquiv N.tgt))
  have hret : (∑ v, if d v = 2 then 1 else 0) = Nat.card N.Reticulation := by
    rw [← Finset.card_filter, Nat.card_eq_fintype_card, Fintype.card_subtype]
  simpa only [Finset.sum_add_distrib, hdegree, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true, hret, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one,
    Nat.card_eq_fintype_card] using hsum

private abbrev vtx (v : V) : N.toGraph.vertexSet := ⟨v, trivial⟩

private theorem edge_adj (f : E) : N.toGraph.toSimpleGraph.Adj (vtx N (N.src f))
    (vtx N (N.tgt f)) := by
  have h : N.toDigraph.Adj (N.src f) (N.tgt f) := ⟨f, rfl, rfl⟩
  refine ⟨fun he => ?_, f, Or.inl ⟨rfl, rfl⟩⟩
  have hloop : N.src f = N.tgt f := congrArg Subtype.val he
  exact N.isAcyclic.irrefl _ (hloop ▸ h)

private def edgeOf (f : E) : N.toGraph.toSimpleGraph.edgeSet :=
  ⟨s(vtx N (N.src f), vtx N (N.tgt f)), edge_adj N f⟩

private theorem edge_injective (simple : Function.Injective fun f => (N.src f, N.tgt f)) :
    Function.Injective (edgeOf N) := by
  intro f g he
  rcases Sym2.eq_iff.mp (congrArg Subtype.val he) with h | h
  · exact simple (Prod.ext (congrArg Subtype.val h.1) (congrArg Subtype.val h.2))
  · have ha : N.src f = N.tgt g := congrArg Subtype.val h.1
    have hb : N.tgt f = N.src g := congrArg Subtype.val h.2
    exact (N.acyclic (N.src f) ((Relation.TransGen.single
      (show N.toDigraph.Adj (N.src f) (N.tgt f) from ⟨f, rfl, rfl⟩)).tail
      ⟨g, hb.symm, ha.symm⟩)).elim

private theorem edge_surjective : Function.Surjective (edgeOf N) := by
  rintro ⟨z, hz⟩
  induction z using Sym2.ind with
  | _ a b =>
    rcases hz.2 with ⟨f, ⟨hs, ht⟩ | ⟨hs, ht⟩⟩
    · exact ⟨f, Subtype.ext (Sym2.eq_iff.mpr (.inl ⟨Subtype.ext hs, Subtype.ext ht⟩))⟩
    · exact ⟨f, Subtype.ext (Sym2.eq_iff.mpr (.inr ⟨Subtype.ext hs, Subtype.ext ht⟩))⟩

private theorem level_one (simple : Function.Injective fun f => (N.src f, N.tgt f))
    (hk : Nat.card N.Reticulation = 1) : N.IsLevelOne := by
  have he := Nat.card_congr (Equiv.ofBijective (edgeOf N)
    ⟨edge_injective N simple, edge_surjective N⟩)
  have hv : Nat.card N.toGraph.vertexSet = Nat.card V := Nat.card_congr (Equiv.Set.univ V)
  have hb := edge_balance N
  have heq : N.toGraph.toSimpleGraph.edgeSet.ncard = Nat.card N.toGraph.vertexSet := by
    rw [← Nat.card_coe_set_eq, ← he, hv]
    omega
  have retain {a b} {p : N.toGraph.toSimpleGraph.Walk a a} {q : N.toGraph.toSimpleGraph.Walk b b}
      (hp : p.IsCycle) (hq : q.IsCycle) {f} (hfp : f ∈ p.edges) : f ∈ q.edges := by
    by_contra hmiss
    have mem := p.edges_subset_edgeSet hfp
    have tree : (N.toGraph.toSimpleGraph.deleteEdges {f}).IsTree := by
      apply isTree_iff_connected_and_card.mpr
      refine ⟨N.connected.preconnected.connected_deleteEdges_of_not_isBridge
        (fun bridge => bridge.notMem_edges_of_isCycle hp hfp), ?_⟩
      rw [Nat.card_coe_set_eq, edgeSet_deleteEdges, Set.ncard_sdiff_singleton_add_one mem, heq]
    exact tree.isAcyclic (q.toDeleteEdge f hmiss) (hq.transfer _)
  exact ⟨simple, fun _ _ p q hp hq _ _ => ⟨retain (p := p) hp hq, retain (q := p) hq hp⟩⟩

private theorem missing_nonbridge (simple : Function.Injective fun g => (N.src g, N.tgt g))
    (s : N.Switching) (r : N.Reticulation) (f : {g // N.tgt g = r.val}) (hf : f ≠ s r) :
    ¬ N.toGraph.toSimpleGraph.IsBridge (edgeOf N f.val).val := by
  set H := N.toGraph.toSimpleGraph.deleteEdges {(edgeOf N f.val).val}
  have visit (v : V) : H.Reachable (vtx N N.root) (vtx N v) := by
    induction (N.switchedDigraph_isRootedTree s).2.2.2 v with
    | refl => exact .refl _
    | tail _ hstep ih =>
      obtain ⟨g, hu, hv, on⟩ := hstep
      have hne : g ≠ f.val := by
        intro heq
        subst g
        have ht : Nat.card {j // N.tgt j = N.tgt f.val} = 2 := by
          rw [f.property]
          exact r.property
        have he : (⟨N.tgt f.val, ht⟩ : N.Reticulation) = r := Subtype.ext f.property
        have he' := congrArg (fun z : N.Reticulation => (s z).val) he
        subst_vars
        exact hf (Subtype.ext ((on ht).trans he'))
      apply ih.trans
      apply SimpleGraph.Adj.reachable
      rw [← hu, ← hv]
      exact SimpleGraph.deleteEdges_adj.mpr ⟨edge_adj N g,
        fun h => hne (edge_injective N simple (Subtype.ext h))⟩
  exact fun h => (isBridge_iff.mp h) ((visit (N.src f.val)).symm.trans (visit (N.tgt f.val)))

private theorem long_cycle (simple : Function.Injective fun g => (N.src g, N.tgt g))
    (noTriangle : ∀ a, ∀ p : N.toGraph.toSimpleGraph.Walk a a, p.IsCycle → p.length ≠ 3)
    (r : N.Reticulation) : N.IsNontrivialReticulation r := by
  obtain ⟨s⟩ := (Nat.card_pos_iff.mp (N.card_switching ▸ Nat.two_pow_pos _)).1
  obtain ⟨f, hf, _⟩ := (Nat.card_eq_two_iff' (s r)).mp r.property
  have hnb := missing_nonbridge N simple s r f hf
  obtain ⟨a, p, hp, hm⟩ : ∃ a, ∃ p : N.toGraph.toSimpleGraph.Walk a a,
      p.IsCycle ∧ (edgeOf N f.val).val ∈ p.edges := by
    by_contra! h
    exact hnb ((isBridge_iff_forall_cycle_notMem (edgeOf N f.val).property).mpr
      (fun _ p hp => h _ p hp))
  have hv := p.snd_mem_support_of_mem_edges hm
  change vtx N (N.tgt f.val) ∈ p.support at hv
  rw [f.property] at hv
  have hlo := hp.three_le_length
  have hne := noTriangle a p hp
  exact ⟨a, p, hp, hv, by omega⟩

/-- **No reticulations.** A finite rooted binary network with $k=0$ displays precisely one
leaf-labelled tree: there is only one way to choose the incoming arcs.
In symbols, $k=0\Rightarrow |T|=1$.

Source: [ATLAS, *Sharp lower bound on the number of trees displayed by a tree-child network*
(Theorem, zero reticulations)][atlasTreeChildDisplayCounts]. -/
theorem displayCount_of_zero (hk : Nat.card N.Reticulation = 0) :
    (Set.range N.displayedClusters).ncard = 1 := by
  have emp : IsEmpty N.Reticulation := (Nat.card_eq_zero.mp hk).resolve_right
    fun hi => not_finite_iff_infinite.mpr hi inferInstance
  simpa [hk] using N.maximum_displayedClusters_iff.mpr (fun _ _ _ => Subsingleton.elim _ _)

/-- **One reticulation.** A finite rooted binary network without parallel arcs or undirected
triangles and with $k=1$ displays two distinct leaf-labelled trees. Tree-childness need not be
assumed separately: the underlying graph has only one independent cycle.
In symbols, $k=1\Rightarrow |T|=2$.

Source: [ATLAS, *Sharp lower bound on the number of trees displayed by a tree-child network*
(Theorem, one reticulation)][atlasTreeChildDisplayCounts]. -/
theorem displayCount_of_one (simple : Function.Injective fun f => (N.src f, N.tgt f))
    (noTriangle : ∀ a, ∀ p : N.toGraph.toSimpleGraph.Walk a a, p.IsCycle → p.length ≠ 3)
    (hk : Nat.card N.Reticulation = 1) : (Set.range N.displayedClusters).ncard = 2 := by
  have level := level_one N simple hk
  have inj : Function.Injective N.displayedClusters := by
    intro s t he
    apply funext
    intro r
    exact (level.displayedClusters_eq_iff s t).mp he r (long_cycle N simple noTriangle r)
  simpa [hk] using N.maximum_displayedClusters_iff.mpr inj

/-- **Numerical display bound.** Write $b(0)=1$, $b(1)=2$ and, for $j\ge0$,
$b(2j+2)=2^{j+1}$ and $b(2j+3)=3\cdot2^j$. The expression does not depend on the number
of leaves once the number of reticulations is fixed.

Source: [ATLAS, *Sharp lower bound on the number of trees displayed by a tree-child network*
(Theorem, the bound function)][atlasTreeChildDisplayCounts]. -/
@[expose] def displayBound (k : ℕ) : ℕ :=
  if k < 2 then k + 1 else if k % 2 = 0 then 2 ^ (k / 2) else 3 * 2 ^ ((k - 3) / 2)

/-- **Even values of the bound.** For $j\ge0$, the bound is $b(2j+2)=2^{j+1}$.

Source: [ATLAS, *Sharp lower bound on the number of trees displayed by a tree-child network*
(Theorem, even case)][atlasTreeChildDisplayCounts]. -/
theorem displayBound_even (j : ℕ) : displayBound (2 * j + 2) = 2 ^ (j + 1) := by
  change (if 2 * j + 2 < 2 then 2 * j + 2 + 1 else if (2 * j + 2) % 2 = 0 then
    2 ^ ((2 * j + 2) / 2) else 3 * 2 ^ ((2 * j + 2 - 3) / 2)) = 2 ^ (j + 1)
  simp

/-- **Odd values of the bound.** For $j\ge0$, the bound is $b(2j+3)=3\cdot2^j$.

Source: [ATLAS, *Sharp lower bound on the number of trees displayed by a tree-child network*
(Theorem, odd case)][atlasTreeChildDisplayCounts]. -/
theorem displayBound_odd (j : ℕ) : displayBound (2 * j + 3) = 3 * 2 ^ j := by
  have hs : ¬ 2 * j + 3 < 2 := by omega
  have ho : ¬ (2 * j + 3) % 2 = 0 := by omega
  change (if 2 * j + 3 < 2 then 2 * j + 3 + 1 else if (2 * j + 3) % 2 = 0 then
    2 ^ ((2 * j + 3) / 2) else 3 * 2 ^ ((2 * j + 3 - 3) / 2)) = 3 * 2 ^ j
  rw [ite_eq_right_iff.mpr (fun h => (hs h).elim),
    ite_eq_right_iff.mpr (fun h => (ho h).elim)]
  congr 2
  omega

/-- **Lower bound through two reticulations.** For a finite rooted binary tree-child network
with no parallel arcs or underlying triangles and $k\le 2$, the number of displayed trees is
at least $b(k)$. This does not characterize which two-reticulation networks attain equality.
The conclusion is $b(k)\le |T|$ for $0\le k\le2$.

Source: [ATLAS, *Sharp lower bound on the number of trees displayed by a tree-child network*
(Theorem, initial cases)][atlasTreeChildDisplayCounts]. -/
theorem displayBound_le_of_le_two (simple : Function.Injective fun f => (N.src f, N.tgt f))
    (tc : N.IsTreeChild) (nt : ∀ a, ∀ p : N.toGraph.toSimpleGraph.Walk a a, p.IsCycle →
      p.length ≠ 3) (hk : Nat.card N.Reticulation ≤ 2) :
    displayBound (Nat.card N.Reticulation) ≤ (Set.range N.displayedClusters).ncard := by
  by_cases hz : Nat.card N.Reticulation = 0
  · rw [displayCount_of_zero N hz, hz]
    decide
  have hl := ReticulationDisplayWitness.two_le_displayCount_of_pos N simple tc nt (by omega)
  have cases_k : Nat.card N.Reticulation = 1 ∨ Nat.card N.Reticulation = 2 := by omega
  rcases cases_k with h | h <;> rw [h] <;> exact hl

/-- **Sharp lower inequality through three reticulations.** For a finite simple triangle-free
tree-child network with $k\le3$ reticulations, the number of distinct displays is at least
$b(k)$. For $k=3$, it is the three-element chain of auxiliary choices that forces three displays.
The conclusion is $b(k)\le |T|$ for $0\le k\le3$.

Source: [ATLAS, *Sharp lower bound on the number of trees displayed by a tree-child network*
(Theorem, cases through three reticulations)][atlasTreeChildDisplayCounts]. -/
theorem displayBound_le_of_le_three (simple : Function.Injective fun f => (N.src f, N.tgt f))
    (tc : N.IsTreeChild) (nt : ∀ a, ∀ p : N.toGraph.toSimpleGraph.Walk a a,
      p.IsCycle → p.length ≠ 3) (hk : Nat.card N.Reticulation ≤ 3) :
    displayBound (Nat.card N.Reticulation) ≤ (Set.range N.displayedClusters).ncard := by
  by_cases h : Nat.card N.Reticulation ≤ 2
  · exact displayBound_le_of_le_two N simple tc nt h
  have he : Nat.card N.Reticulation = 3 := by omega
  rw [he]
  exact ReticulationDisplayWitness.three_le_displayCount_of_three N simple tc nt he

private theorem shift_bound {a : ℕ} (ha : 2 ≤ a) : displayBound (a + 2) = 2 * displayBound a := by
  by_cases he : a % 2 = 0
  · obtain ⟨j, rfl⟩ : ∃ j, a = 2 * j + 2 := ⟨(a - 2) / 2, by omega⟩
    rw [show 2 * j + 2 + 2 = 2 * (j + 1) + 2 by omega, displayBound_even, displayBound_even,
      pow_succ, mul_comm]
  · obtain ⟨j, rfl⟩ : ∃ j, a = 2 * j + 3 := ⟨(a - 3) / 2, by omega⟩
    rw [show 2 * j + 3 + 2 = 2 * (j + 1) + 3 by omega, displayBound_odd, displayBound_odd,
      pow_succ]
    omega

private abbrev PairBound (a b : ℕ) :=
  displayBound (a + b) ≤ displayBound a * displayBound b ∧
    (displayBound (a + b) = displayBound a * displayBound b ↔
      2 ≤ a ∧ 2 ≤ b ∧ (a % 2 = 0 ∨ b % 2 = 0))

private theorem pair_symm {a b : ℕ} (h : PairBound a b) : PairBound b a := by
  simpa only [PairBound, add_comm b a, mul_comm (displayBound b), and_left_comm, or_comm] using h

private theorem pair_step {a b : ℕ} (ha : 2 ≤ a) (h : PairBound a b) : PairBound (a + 2) b := by
  change _ ≤ _ ∧ (_ = _ ↔ _) at h ⊢
  rw [show a + 2 + b = (a + b) + 2 by omega, shift_bound (show 2 ≤ a + b by omega),
    shift_bound ha, Nat.mul_assoc]
  omega

private theorem positive_steps (P : ℕ → Prop) (one : P 1) (two : P 2) (three : P 3)
    (step : ∀ i, 2 ≤ i → P i → P (i + 2)) (a : ℕ) (ha : 0 < a) : P a := by
  induction a using Nat.strong_induction_on with
  | ind a ih =>
    by_cases h₁ : a = 1
    · exact h₁ ▸ one
    by_cases h₂ : a = 2
    · exact h₂ ▸ two
    by_cases h₃ : a = 3
    · exact h₃ ▸ three
    have he : a - 2 + 2 = a := by omega
    exact he ▸ step (a - 2) (by omega) (ih (a - 2) (by omega) (by omega))

private theorem pair_positive {a b : ℕ} (ha : 0 < a) (hb : 0 < b) : PairBound a b := by
  apply positive_steps (fun i => PairBound i b) _ _ _ (fun _ h p => pair_step h p) a ha
  all_goals
    apply pair_symm
    apply positive_steps (fun i => PairBound i _) _ _ _ (fun _ h p => pair_step h p) b hb <;> decide

/-- **Product inequality for component sizes.** The numerical display bound satisfies
$b(a+b)\le b(a)b(b)$ for all nonnegative reticulation counts $a,b$.

Source: derived here from [ATLAS, *Sharp lower bound on the number of trees displayed by a
tree-child network* (Theorem, the bound function)][atlasTreeChildDisplayCounts]. -/
theorem displayBound_add_le_mul (a b : ℕ) :
    displayBound (a + b) ≤ displayBound a * displayBound b :=
  match a, b with
  | 0, j => by simp only [Nat.zero_add, show displayBound 0 = 1 from rfl, Nat.one_mul, le_refl]
  | j + 1, 0 => by simp only [Nat.add_zero, show displayBound 0 = 1 from rfl, Nat.mul_one, le_refl]
  | i + 1, j + 1 => (pair_positive (a := i + 1) (b := j + 1) (by omega) (by omega)).1

/-- **Equality in a product of two positive component bounds.** For $a,b>0$, equality
$b(a+b)=b(a)b(b)$ holds exactly if both component sizes are at least two and at most one size
is odd. A one-reticulation component contributes a strict factor even when the other is even.
The exact condition on the right is $a,b\ge2\land(2\mid a\lor 2\mid b)$.

Source: derived here from [ATLAS, *Sharp lower bound on the number of trees displayed by a
tree-child network* (Theorem, the bound function)][atlasTreeChildDisplayCounts]. -/
theorem displayBound_add_eq_mul_iff {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    displayBound (a + b) = displayBound a * displayBound b ↔
      2 ≤ a ∧ 2 ≤ b ∧ (a % 2 = 0 ∨ b % 2 = 0) := (pair_positive ha hb).2

private theorem cycle_block {W : Type*} [Finite W] {G : SimpleGraph W} {a : W}
    {walk : G.Walk a a} (hc : walk.IsCycle) :
    ∃ B : Set W, G.IsBlockSet B ∧ 3 ≤ B.ncard ∧ ∀ w ∈ walk.support, w ∈ B := by
  classical
  set S : Set W := {v | v ∈ walk.support} with hS
  have ok : S.Nonempty ∧ ∀ D : Set W, D.Subsingleton → (G.induce (S \ D)).Preconnected := by
    refine ⟨⟨a, walk.start_mem_support⟩, ?_⟩
    intro D hd x y
    by_cases meet : ∃ d ∈ D, d ∈ walk.support
    · obtain ⟨d, hD, mem⟩ := meet
      set q := walk.rotate d mem with hq
      have cyc : q.IsCycle := hc.rotate mem
      have atail (v : ↥(S \ D)) : v.val ∈ q.tail.support := by
        have neq : v.val ≠ d := fun e => v.property.2 (e ▸ hD)
        have inq : v.val ∈ q.support := (walk.mem_support_rotate_iff _ _).mpr v.property.1
        rwa [← Walk.cons_support_tail cyc.not_nil, List.mem_cons, or_iff_right neq] at inq
      have path (v : ↥(S \ D)) : ∀ w ∈ (q.tail.takeUntil v.val (atail v)).support, w ∈ S \ D := by
        intro w hw
        have tailMem := q.tail.support_takeUntil_subset_support (atail v) hw
        have wq : w ∈ q.support :=
          Walk.cons_support_tail cyc.not_nil ▸ List.mem_cons_of_mem d tailMem
        refine ⟨(walk.mem_support_rotate_iff _ _).mp wq, ?_⟩
        intro wd
        exact Walk.endpoint_notMem_support_takeUntil cyc.isPath_tail (atail v)
          (fun he => v.property.2 (he ▸ hD)) (hd wd hD ▸ hw)
      exact ((q.tail.takeUntil x.val (atail x)).induce _ (path x)).reachable.symm.trans
        ((q.tail.takeUntil y.val (atail y)).induce _ (path y)).reachable
    · have path (v : ↥(S \ D)) : ∀ w ∈ (walk.takeUntil v.val v.property.1).support, w ∈ S \ D := by
        intro w hw
        have wm := walk.support_takeUntil_subset_support v.property.1 hw
        exact ⟨wm, fun wd => meet ⟨w, wd, wm⟩⟩
      exact ((walk.takeUntil x.val x.property.1).induce _ (path x)).reachable.symm.trans
        ((walk.takeUntil y.val y.property.1).induce _ (path y)).reachable
  obtain ⟨B, sub, maximal⟩ := Finite.exists_le_maximal (p := fun T : Set W => T.Nonempty ∧
    ∀ D : Set W, D.Subsingleton → (G.induce (T \ D)).Preconnected) ok
  refine ⟨B, maximal, ?_, fun w hw => sub hw⟩
  have incl : (↑walk.support.dropLast.toFinset : Set W) ⊆ B := by
    intro w hw
    exact sub (List.dropLast_subset _ (List.mem_toFinset.mp hw))
  have bound := Set.ncard_le_ncard incl
  rw [Set.ncard_coe_finset, List.toFinset_card_of_nodup hc.nodup_dropLast_support,
    List.length_dropLast, walk.length_support, Nat.add_sub_cancel] at bound
  exact hc.three_le_length.trans bound

/-- **Every reticulation lies in a nontrivial block.** For a finite rooted binary network without
parallel arcs or underlying triangles, each reticulation belongs to an underlying biconnected
block $B$ with $|B|\ge3$. The cycle through the reticulation stays connected after any one
vertex deletion and hence is contained in a block.
For each reticulation $r$ there exists $B\in\mathcal B$ with $r\in B$.

Source: derived here for [ATLAS, *Sharp lower bound on the number of trees displayed by a
tree-child network* (Theorem, block characterization)][atlasTreeChildDisplayCounts]. -/
theorem reticulation_in_block (simple : Function.Injective fun f => (N.src f, N.tgt f))
    (nt : ∀ a, ∀ p : N.toGraph.toSimpleGraph.Walk a a, p.IsCycle → p.length ≠ 3)
    (r : N.Reticulation) : ∃ B, N.toGraph.toSimpleGraph.IsBlockSet B ∧
      3 ≤ B.ncard ∧ (⟨r.val, trivial⟩ : N.toGraph.vertexSet) ∈ B := by
  obtain ⟨_, _, hp, hm, _⟩ := long_cycle N simple nt r
  obtain ⟨B, hb, hd, hv⟩ := cycle_block hp
  exact ⟨B, hb, hd, hv _ hm⟩

end Domains.Biology.Phylogenetics.TreeChildDisplayCounts
