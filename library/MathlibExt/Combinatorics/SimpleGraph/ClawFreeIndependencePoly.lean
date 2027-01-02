/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.Splits
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Copy
public import Mathlib.Combinatorics.SimpleGraph.Star
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Int.Cast.Lemmas
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.Convex.Segment
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Tactic
import Mathlib.Topology.Connected.Basic
import Mathlib.Topology.Order.IntermediateValue

/-!
Real-rootedness of the independence polynomial of a claw-free graph
(Chudnovsky–Seymour theorem), via half-plane stability of a weighted
independence sum.
-/

namespace MetaMathlibExt

@[expose] public section

/-- **Claw-free finite graph.** A simple graph $G$ on a finite vertex set $V$ is claw-free if it
has no induced claw $K_{1,3}$: there are no vertices $c, \ell_1, \ell_2, \ell_3 \in V$ such that
$\ell_1, \ell_2, \ell_3$ are pairwise distinct, each is adjacent to $c$ and different from $c$,
and no two of them are adjacent.

Source: Moussa Benoumhani, "On the Modes of the Independence Polynomial of
the Centipede," Journal of Integer Sequences 15 (2012), Article 12.5.1,
unnumbered Chudnovsky–Seymour theorem, lines 142–144,
https://cs.uwaterloo.ca/journals/JIS/VOL15/Benoumhani/benoumhani8.tex
quoting M. Chudnovsky and P. Seymour, "The roots of the independence
polynomial of a clawfree graph," J. Combin. Theory Ser. B 97 (2007), 350–357
(biblio lines 499–501). -/
public def clawFree {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : Prop :=
  ¬ ∃ c l₁ l₂ l₃ : V, c ≠ l₁ ∧ c ≠ l₂ ∧ c ≠ l₃ ∧ l₁ ≠ l₂ ∧ l₁ ≠ l₃ ∧ l₂ ≠ l₃ ∧
    G.Adj c l₁ ∧ G.Adj c l₂ ∧ G.Adj c l₃ ∧ ¬ G.Adj l₁ l₂ ∧ ¬ G.Adj l₁ l₃ ∧ ¬ G.Adj l₂ l₃

open Classical in
public noncomputable def independencePoly {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : Polynomial ℤ :=
  Finset.sum (Finset.range (Fintype.card V + 1)) (fun k =>
    ((Finset.univ.filter
      (fun s : Finset V => s.card = k ∧ ∀ a ∈ s, ∀ b ∈ s, a ≠ b → ¬ G.Adj a b)).card : ℤ) •
      Polynomial.X ^ k)

end

/-! ## Private helpers: weighted independence sum and claw-free analysis -/

open Classical in
/-- Independence predicate: all distinct members of `J` are non-adjacent. -/
private def cfIndep {V : Type*} (G : SimpleGraph V) (J : Finset V) : Prop :=
  ∀ a ∈ J, ∀ b ∈ J, a ≠ b → ¬ G.Adj a b

open Classical in
/-- Weighted independence sum: `∑ J ⊆ S, [indep J] ∏ x ∈ J, w x * z`. -/
private noncomputable def cfZ {V : Type*} [DecidableEq V] (G : SimpleGraph V) (w : V → ℝ)
    (S : Finset V) (z : ℂ) : ℂ :=
  ∑ J ∈ S.powerset, (if cfIndep G J then ∏ x ∈ J, ((w x : ℂ) * z) else 0)

open Classical in
/-- `S` minus the closed neighbourhood of `v`. -/
private noncomputable def cfDel {V : Type*} [DecidableEq V] (G : SimpleGraph V) (S : Finset V)
    (v : V) : Finset V :=
  S.filter (fun x => x ≠ v ∧ ¬ G.Adj v x)

/-- Claw-freeness relativized to a finset, in positive form. -/
private noncomputable def cfClawFreeOn {V : Type*} (G : SimpleGraph V) (S : Finset V) : Prop :=
  ∀ c ∈ S, ∀ a ∈ S, ∀ b ∈ S, ∀ d ∈ S, G.Adj c a → G.Adj c b → G.Adj c d →
    a ≠ b → a ≠ d → b ≠ d → G.Adj a b ∨ G.Adj a d ∨ G.Adj b d

open Classical in
/-- Private neighbours of `u` (w.r.t. `v`): adjacent to `u`, not to `v`. -/
private noncomputable def cfPrivA {V : Type*} [DecidableEq V] (G : SimpleGraph V) (S : Finset V)
    (u v : V) : Finset V :=
  S.filter (fun x => G.Adj u x ∧ x ≠ v ∧ ¬ G.Adj v x)

open Classical in
/-- Private neighbours of `v` (w.r.t. `u`). -/
private noncomputable def cfPrivB {V : Type*} [DecidableEq V] (G : SimpleGraph V) (S : Finset V)
    (u v : V) : Finset V :=
  S.filter (fun x => G.Adj v x ∧ x ≠ u ∧ ¬ G.Adj u x)

open Classical in
/-- Vertices of `S` outside both closed neighbourhoods. -/
private noncomputable def cfR {V : Type*} [DecidableEq V] (G : SimpleGraph V) (S : Finset V)
    (u v : V) : Finset V :=
  S.filter (fun x => (x ≠ u ∧ ¬ G.Adj u x) ∧ (x ≠ v ∧ ¬ G.Adj v x))

/-- Contracted vertex set `R ∪ A ∪ B`. -/
private noncomputable def cfS' {V : Type*} [DecidableEq V] (G : SimpleGraph V) (S : Finset V)
    (u v : V) : Finset V :=
  cfR G S u v ∪ cfPrivA G S u v ∪ cfPrivB G S u v

/-- Contracted graph: add all edges between `A` and `B`. -/
private noncomputable def cfContract {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    (A B : Finset V) : SimpleGraph V :=
  G ⊔ SimpleGraph.fromRel (fun x y => x ∈ A ∧ y ∈ B)

open Classical in
/-- Rescaled weight for the contraction: `B` scaled by `s/(s+t)`, `A` by `t/(s+t)`. -/
private noncomputable def cfW {V : Type*} [DecidableEq V] (w : V → ℝ)
    (A B : Finset V) (s t : ℝ) : V → ℝ :=
  fun x => if x ∈ B then (s / (s + t)) * w x
    else if x ∈ A then (t / (s + t)) * w x else w x

/-- The upper half-plane plus the point `1`. -/
private def cfD : Set ℂ := {z : ℂ | 0 < z.im} ∪ {1}

/-- Vertex recurrence for the weighted independence sum. -/
private lemma cf_vertex_recurrence {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    (w : V → ℝ) (S : Finset V) (v : V) (hv : v ∈ S) (z : ℂ) :
    cfZ G w S z = cfZ G w (S.erase v) z + (w v : ℂ) * z * cfZ G w (cfDel G S v) z := by
  classical
  have hne : v ∉ S.erase v := Finset.notMem_erase v S
  have hdel : (cfDel G S v).powerset =
      (S.erase v).powerset.filter fun J => ∀ b ∈ J, ¬ G.Adj v b := by
    ext J
    simp only [cfDel, Finset.mem_powerset, Finset.mem_filter, Finset.subset_iff, Finset.mem_erase]
    grind
  conv_lhs => rw [← Finset.insert_erase hv, cfZ, Finset.sum_powerset_insert hne]
  rw [cfZ, cfZ, hdel, Finset.sum_filter, Finset.mul_sum]
  refine congrArg _ (Finset.sum_congr rfl fun J hJ => ?_)
  have hvJ : v ∉ J := fun h => hne (Finset.mem_powerset.mp hJ h)
  have hindep : cfIndep G (insert v J) ↔ (∀ b ∈ J, ¬ G.Adj v b) ∧ cfIndep G J := by
    simp only [cfIndep, Finset.forall_mem_insert]
    grind [G.adj_comm]
  simp only [Finset.prod_insert hvJ, hindep, ite_and, mul_ite, mul_zero]

/-- Base case: the sum over the empty set is `1`. -/
private lemma cf_empty_Z {V : Type*} [DecidableEq V] (G : SimpleGraph V) (w : V → ℝ)
    (z : ℂ) : cfZ G w ∅ z = 1 := by
  simp [cfZ, cfIndep]

/-- `cfZ` depends only on the graph restricted to `S` and weights on `S`. -/
private lemma cf_congr {V : Type*} [DecidableEq V] (G₁ G₂ : SimpleGraph V) (w₁ w₂ : V → ℝ)
    (S : Finset V) (z : ℂ)
    (hadj : ∀ x ∈ S, ∀ y ∈ S, (G₁.Adj x y ↔ G₂.Adj x y))
    (hw : ∀ x ∈ S, w₁ x = w₂ x) :
    cfZ G₁ w₁ S z = cfZ G₂ w₂ S z := by
  classical
  refine Finset.sum_congr rfl fun J hJ => ?_
  have hJS := Finset.mem_powerset.mp hJ
  have hindep : cfIndep G₁ J ↔ cfIndep G₂ J := forall₂_congr fun a ha =>
    forall₂_congr fun b hb => by rw [hadj a (hJS ha) b (hJS hb)]
  exact if_congr hindep (Finset.prod_congr rfl fun x hx => by rw [hw x (hJS hx)]) rfl

/-- Corollary: changing the weight outside `S` does not change `cfZ`. -/
private lemma cf_congr_update_outside {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    (w : V → ℝ) (S : Finset V) (z : ℂ) (v : V) (hv : v ∉ S) (r : ℝ) :
    cfZ G (Function.update w v r) S z = cfZ G w S z := by
  refine cf_congr _ _ _ _ _ _ (fun x _ y _ => Iff.rfl) ?_
  intro x hx
  exact Function.update_of_ne (fun heq : x = v => hv (heq ▸ hx)) r w

/-- Corollary: `cfDel` depends only on pairs `(x, y)` with `y ∈ S`. -/
private lemma cfDel_congr {V : Type*} [DecidableEq V] (G₁ G₂ : SimpleGraph V)
    (S : Finset V) (x : V)
    (hadj : ∀ y ∈ S, (G₁.Adj x y ↔ G₂.Adj x y)) :
    cfDel G₁ S x = cfDel G₂ S x := by
  classical
  exact Finset.filter_congr fun y hy => by rw [hadj y hy]

/-- `cfZ` is continuous in `z`. -/
private lemma cf_continuous {V : Type*} [DecidableEq V] (G : SimpleGraph V) (w : V → ℝ)
    (S : Finset V) : Continuous (fun z => cfZ G w S z) := by
  refine continuous_finsetSum _ fun J _ => ?_
  split_ifs <;> fun_prop

/-- At `z = 1` with weights that are nonnegative on `S`, `cfZ` is a positive real number. -/
private lemma cf_at_one {V : Type*} [DecidableEq V] (G : SimpleGraph V) (w : V → ℝ)
    (S : Finset V) (hpos : ∀ x ∈ S, 0 ≤ w x) :
    ∃ r : ℝ, 0 < r ∧ cfZ G w S 1 = (r : ℂ) := by
  classical
  refine ⟨∑ J ∈ S.powerset, if cfIndep G J then ∏ x ∈ J, w x else 0,
    Finset.sum_pos' (fun J hJ => ?_) ⟨∅, Finset.empty_mem_powerset S, by simp [cfIndep]⟩, ?_⟩
  · split_ifs
    exacts [Finset.prod_nonneg fun x hx => hpos x (Finset.mem_powerset.mp hJ hx), le_rfl]
  · simp [cfZ, apply_ite Complex.ofReal]

/-- The Wanted `clawFree` gives `cfClawFreeOn` over `univ`. -/
private lemma cf_clawFree_univ {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (h : clawFree G) : cfClawFreeOn G Finset.univ := by
  intro c _ a _ b _ d _ hca hcb hcd hab had hbd
  by_contra hcon
  push Not at hcon
  exact h ⟨c, a, b, d, G.ne_of_adj hca, G.ne_of_adj hcb, G.ne_of_adj hcd,
    hab, had, hbd, hca, hcb, hcd, hcon.1, hcon.2.1, hcon.2.2⟩

/-- `cfClawFreeOn` is monotone in the set. -/
private lemma cf_clawFree_mono {V : Type*} (G : SimpleGraph V) (S T : Finset V)
    (h : cfClawFreeOn G S) (hTS : T ⊆ S) : cfClawFreeOn G T := by
  intro c hc a ha b hb d hd h1 h2 h3 h4 h5 h6
  exact h c (hTS hc) a (hTS ha) b (hTS hb) d (hTS hd) h1 h2 h3 h4 h5 h6

/-- Private neighbourhoods of adjacent vertices are cliques. -/
private lemma cf_clique_priv {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    (S : Finset V) (u v : V) (hu : u ∈ S) (hv : v ∈ S) (hadj : G.Adj u v)
    (hcf : cfClawFreeOn G S) :
    (∀ a ∈ cfPrivA G S u v, ∀ b ∈ cfPrivA G S u v, a ≠ b → G.Adj a b) ∧
    (∀ a ∈ cfPrivB G S u v, ∀ b ∈ cfPrivB G S u v, a ≠ b → G.Adj a b) := by
  have h : ∀ p ∈ S, ∀ q ∈ S, G.Adj p q →
      ∀ a ∈ cfPrivA G S p q, ∀ b ∈ cfPrivA G S p q, a ≠ b → G.Adj a b := by
    intro p hp q hq hpq a ha b hb hne
    simp only [cfPrivA, Finset.mem_filter] at ha hb
    obtain ⟨haS, hpa, haq, hqa⟩ := ha
    obtain ⟨hbS, hpb, hbq, hqb⟩ := hb
    rcases hcf p hp q hq a haS b hbS hpq hpa hpb haq.symm hbq.symm hne with h | h | h
    exacts [absurd h hqa, absurd h hqb, h]
  exact ⟨h u hu v hv hadj, h v hv u hu hadj.symm⟩

/-- If `v` is adjacent to `c`, then erasing `c` from `S` does not change `cfDel G S v`. -/
private lemma cf_del_erase {V : Type*} [DecidableEq V] (G : SimpleGraph V) (S : Finset V)
    {v c : V} (hadj : G.Adj v c) : cfDel G (S.erase c) v = cfDel G S v := by
  ext x
  have hx : x = c → G.Adj v x := fun h => h ▸ hadj
  simp only [cfDel, Finset.mem_filter, Finset.mem_erase]
  tauto

/-- Expansion of `cfZ` along a clique. -/
private lemma cf_clique_expansion {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    (w : V → ℝ) (S C : Finset V) (hCsub : C ⊆ S)
    (hclique : ∀ a ∈ C, ∀ b ∈ C, a ≠ b → G.Adj a b) (z : ℂ) :
    cfZ G w S z = cfZ G w (S \ C) z +
      ∑ c ∈ C, (w c : ℂ) * z * cfZ G w (cfDel G S c) z := by
  induction C using Finset.induction_on generalizing S with
  | empty => simp
  | insert c C0 hc0 IH =>
    rw [Finset.insert_subset_iff] at hCsub
    simp only [Finset.forall_mem_insert] at hclique
    rw [cf_vertex_recurrence G w S c hCsub.1 z,
      IH (S.erase c) (Finset.subset_erase.mpr ⟨hCsub.2, hc0⟩) fun a ha => (hclique.2 a ha).2,
      Finset.erase_sdiff_comm, ← Finset.sdiff_insert, Finset.sum_insert hc0,
      Finset.sum_congr rfl fun a ha => by
        rw [cf_del_erase G S ((hclique.2 a ha).1 (ne_of_mem_of_not_mem ha hc0))]]
    ring

/-- Membership in `cfPrivA` is the defining conjunction. -/
private lemma cf_mem_privA {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    (S : Finset V) (u v x : V) :
    x ∈ cfPrivA G S u v ↔ x ∈ S ∧ G.Adj u x ∧ x ≠ v ∧ ¬ G.Adj v x := by
  classical
  unfold cfPrivA
  rw [Finset.mem_filter]

/-- Membership in `cfPrivB` is the defining conjunction. -/
private lemma cf_mem_privB {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    (S : Finset V) (u v x : V) :
    x ∈ cfPrivB G S u v ↔ x ∈ S ∧ G.Adj v x ∧ x ≠ u ∧ ¬ G.Adj u x := by
  classical
  unfold cfPrivB
  rw [Finset.mem_filter]

/-- Membership in `cfR` is the defining conjunction. -/
private lemma cf_mem_R {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    (S : Finset V) (u v x : V) :
    x ∈ cfR G S u v ↔ x ∈ S ∧ (x ≠ u ∧ ¬ G.Adj u x) ∧ (x ≠ v ∧ ¬ G.Adj v x) := by
  classical
  unfold cfR
  rw [Finset.mem_filter]

/-- Membership in `cfS'` is the three-way disjunction. -/
private lemma cf_mem_S' {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    (S : Finset V) (u v x : V) :
    x ∈ cfS' G S u v ↔ (x ∈ cfR G S u v ∨ x ∈ cfPrivA G S u v) ∨
      x ∈ cfPrivB G S u v := by
  unfold cfS'
  rw [Finset.mem_union, Finset.mem_union]

/-- `A`, `B`, `R` are pairwise disjoint. -/
private lemma cf_contract_disjoint {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    (S : Finset V) (u v : V) :
    Disjoint (cfPrivA G S u v) (cfPrivB G S u v) ∧
    Disjoint (cfR G S u v) (cfPrivA G S u v) ∧
    Disjoint (cfR G S u v) (cfPrivB G S u v) := by
  classical
  simp only [Finset.disjoint_left, cf_mem_R, cf_mem_privA, cf_mem_privB]
  refine ⟨?_, ?_, ?_⟩ <;> tauto

/-- The contracted set is a strict subset missing `u` and `v`. -/
private lemma cf_contract_ssubset {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    (S : Finset V) (u v : V) (hu : u ∈ S) :
    u ∉ cfS' G S u v ∧ v ∉ cfS' G S u v ∧ cfS' G S u v ⊆ S ∧ cfS' G S u v ⊂ S := by
  classical
  have hmem := cf_mem_S' G S u v
  simp only [cf_mem_R, cf_mem_privA, cf_mem_privB] at hmem
  have hsub : cfS' G S u v ⊆ S := fun x hx => by
    have h := (hmem x).mp hx
    tauto
  have hnu : u ∉ cfS' G S u v := by simp [hmem]
  have hnv : v ∉ cfS' G S u v := by simp [hmem]
  exact ⟨hnu, hnv, hsub, (Finset.ssubset_iff_of_subset hsub).mpr ⟨u, hu, hnu⟩⟩

/-- Joining two cliques makes their union a clique, preserves all edges and adds
no edges incident to a set disjoint from both. -/
private lemma cf_contract_adjacency {V : Type*} [decEq : DecidableEq V] (G : SimpleGraph V)
    {A B R : Finset V} (hA : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → G.Adj x y)
    (hB : ∀ x ∈ B, ∀ y ∈ B, x ≠ y → G.Adj x y) (hRA : Disjoint R A) (hRB : Disjoint R B) :
    (∀ x ∈ A ∪ B, ∀ y ∈ A ∪ B, x ≠ y → (cfContract G A B).Adj x y) ∧
    (∀ x y, ¬ (cfContract G A B).Adj x y → ¬ G.Adj x y) ∧
    (∀ x y, x ∈ R ∨ y ∈ R → (cfContract G A B).Adj x y → G.Adj x y) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x hx y hy hne
    rw [Finset.mem_union] at hx hy
    rw [cfContract, SimpleGraph.sup_adj, SimpleGraph.fromRel_adj]
    rcases hx with hxA | hxB <;> rcases hy with hyA | hyB
    · exact Or.inl (hA x hxA y hyA hne)
    · exact Or.inr ⟨hne, Or.inl ⟨hxA, hyB⟩⟩
    · exact Or.inr ⟨hne, Or.inr ⟨hyA, hxB⟩⟩
    · exact Or.inl (hB x hxB y hyB hne)
  · intro x y hn hxy
    exact hn ((SimpleGraph.sup_adj _ _ _ _).mpr (Or.inl hxy))
  · rintro x y (hx | hy)
    · simp [cfContract, Finset.disjoint_left.mp hRA hx, Finset.disjoint_left.mp hRB hx]
    · simp [cfContract, Finset.disjoint_left.mp hRA hy, Finset.disjoint_left.mp hRB hy]

/-- The contracted graph is claw-free on the contracted set. -/
private lemma cf_contract_clawFreeOn {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    (S : Finset V) (u v : V) (hu : u ∈ S) (hv : v ∈ S) (hadj : G.Adj u v)
    (hcf : cfClawFreeOn G S) :
    cfClawFreeOn (cfContract G (cfPrivA G S u v) (cfPrivB G S u v)) (cfS' G S u v) := by
  classical
  have hSsub : cfS' G S u v ⊆ S := (cf_contract_ssubset G S u v hu).2.2.1
  obtain ⟨hdisjAB, hdisjRA, hdisjRB⟩ := cf_contract_disjoint G S u v
  obtain ⟨hclA, hclB⟩ := cf_clique_priv G S u v hu hv hadj hcf
  obtain ⟨hcliqueAB, hGofG', hGR⟩ := cf_contract_adjacency G hclA hclB hdisjRA hdisjRB
  have hABmem : ∀ x ∈ cfS' G S u v, x ∉ cfR G S u v →
      x ∈ cfPrivA G S u v ∪ cfPrivB G S u v := by
    intro x hx hxR
    rw [cf_mem_S'] at hx
    obtain ((hxR' | hxA) | hxB) := hx
    · exact absurd hxR' hxR
    · exact Finset.mem_union_left _ hxA
    · exact Finset.mem_union_right _ hxB
  have hlp : ∀ c x y, c ∈ cfPrivA G S u v ∪ cfPrivB G S u v → x ∈ cfR G S u v →
      y ∈ cfR G S u v → x ≠ y →
      (cfContract G (cfPrivA G S u v) (cfPrivB G S u v)).Adj c x →
      (cfContract G (cfPrivA G S u v) (cfPrivB G S u v)).Adj c y →
      ¬ (cfContract G (cfPrivA G S u v) (cfPrivB G S u v)).Adj x y → False := by
    intro c x y hc hxR hyR hxy hcx hcy hnxy
    have hcx := hGR c x (Or.inr hxR) hcx
    have hcy := hGR c y (Or.inr hyR) hcy
    rw [cf_mem_R] at hxR hyR
    obtain ⟨hxS, ⟨hxu, hux⟩, hxv, hvx⟩ := hxR
    obtain ⟨hyS, ⟨hyu, huy⟩, hyv, hvy⟩ := hyR
    rw [Finset.mem_union, cf_mem_privA, cf_mem_privB] at hc
    rcases hc with ⟨hcS, huc, -, -⟩ | ⟨hcS, hvc, -, -⟩
    · rcases hcf c hcS u hu x hxS y hyS huc.symm hcx hcy hxu.symm hyu.symm hxy with h | h | h
      exacts [hux h, huy h, hGofG' x y hnxy h]
    · rcases hcf c hcS v hv x hxS y hyS hvc.symm hcx hcy hxv.symm hyv.symm hxy with h | h | h
      exacts [hvx h, hvy h, hGofG' x y hnxy h]
  intro c hcS a haS b hbS d hdS hca hcb hcd hab had hbd
  by_contra hcon
  rw [not_or, not_or] at hcon
  obtain ⟨nab, nad, nbd⟩ := hcon
  have hpair : (a ∈ cfR G S u v ∧ b ∈ cfR G S u v) ∨
      (a ∈ cfR G S u v ∧ d ∈ cfR G S u v) ∨
      (b ∈ cfR G S u v ∧ d ∈ cfR G S u v) := by
    by_contra hcon2
    rw [not_or, not_or, not_and, not_and, not_and] at hcon2
    obtain ⟨habI, hadI, hbdI⟩ := hcon2
    by_cases haR : a ∈ cfR G S u v
    · have hbAB := hABmem b hbS (habI haR)
      have hdAB := hABmem d hdS (hadI haR)
      exact nbd (hcliqueAB b hbAB d hdAB hbd)
    · by_cases hbR : b ∈ cfR G S u v
      · by_cases hdR : d ∈ cfR G S u v
        · exact (hbdI hbR) hdR
        · have haAB := hABmem a haS haR
          have hdAB := hABmem d hdS hdR
          exact nad (hcliqueAB a haAB d hdAB had)
      · have haAB := hABmem a haS haR
        have hbAB := hABmem b hbS hbR
        exact nab (hcliqueAB a haAB b hbAB hab)
  by_cases hcR : c ∈ cfR G S u v
  · rcases hcf c (hSsub hcS) a (hSsub haS) b (hSsub hbS) d (hSsub hdS)
      (hGR c a (Or.inl hcR) hca) (hGR c b (Or.inl hcR) hcb) (hGR c d (Or.inl hcR) hcd)
      hab had hbd with h | h | h
    exacts [hGofG' a b nab h, hGofG' a d nad h, hGofG' b d nbd h]
  · have hcAB := hABmem c hcS hcR
    rcases hpair with ⟨hxR, hyR⟩ | ⟨hxR, hyR⟩ | ⟨hxR, hyR⟩
    · exact hlp c a b hcAB hxR hyR hab hca hcb nab
    · exact hlp c a d hcAB hxR hyR had hca hcd nad
    · exact hlp c b d hcAB hxR hyR hbd hcb hcd nbd

/-- Membership in `cfDel` is the defining conjunction. -/
private lemma cf_mem_del {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    (S : Finset V) (v x : V) :
    x ∈ cfDel G S v ↔ x ∈ S ∧ x ≠ v ∧ ¬ G.Adj v x := by
  classical
  unfold cfDel
  rw [Finset.mem_filter]

/-- If `A` is a clique disjoint from `R`, then `cfZ` over `R ∪ A` is `cfZ` over `R` plus, for each
`a ∈ A`, the term `w a * z` times `cfZ` over `cfDel G R a`. -/
private lemma cf_union_clique_expansion {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    (w : V → ℝ) {R A : Finset V} (hRA : Disjoint R A)
    (hclique : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → G.Adj a b) (z : ℂ) :
    cfZ G w (R ∪ A) z =
      cfZ G w R z + ∑ a ∈ A, (w a : ℂ) * z * cfZ G w (cfDel G R a) z := by
  rw [cf_clique_expansion G w (R ∪ A) A Finset.subset_union_right hclique z,
    Finset.union_sdiff_cancel_right hRA]
  refine congrArg _ (Finset.sum_congr rfl fun a ha => ?_)
  have hdel : cfDel G (R ∪ A) a = cfDel G R a := by
    ext x
    have hx := hclique a ha x
    simp only [cf_mem_del, Finset.mem_union]
    grind
  rw [hdel]

/-- Contraction identity, plus positivity of the rescaled weight. -/
private lemma cf_contract_identity {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    (S : Finset V) (u v : V) (w : V → ℝ) (s t : ℝ) (hu : u ∈ S) (hv : v ∈ S)
    (hadj : G.Adj u v) (hcf : cfClawFreeOn G S)
    (hw : ∀ x ∈ S, 0 < w x) (hs : 0 < s) (ht : 0 < t) (z : ℂ) :
    (s : ℂ) * cfZ G w (cfDel G S u) z + (t : ℂ) * cfZ G w (cfDel G S v) z =
      (((s + t : ℝ)) : ℂ) * cfZ (cfContract G (cfPrivA G S u v) (cfPrivB G S u v))
        (cfW w (cfPrivA G S u v) (cfPrivB G S u v) s t) (cfS' G S u v) z ∧
    ∀ x ∈ cfS' G S u v, 0 < cfW w (cfPrivA G S u v) (cfPrivB G S u v) s t x := by
  classical
  obtain ⟨hdisjAB, hdisjRA, hdisjRB⟩ := cf_contract_disjoint G S u v
  obtain ⟨hclA, hclB⟩ := cf_clique_priv G S u v hu hv hadj hcf
  have hSsub : cfS' G S u v ⊆ S := (cf_contract_ssubset G S u v hu).2.2.1
  have hDelU : cfDel G S u = cfR G S u v ∪ cfPrivB G S u v := by
    ext x
    have hx : x = v → G.Adj u x := fun h => h ▸ hadj
    simp only [cf_mem_del, Finset.mem_union, cf_mem_R, cf_mem_privB]
    tauto
  have hDelV : cfDel G S v = cfR G S u v ∪ cfPrivA G S u v := by
    ext x
    have hx : x = u → G.Adj v x := fun h => h ▸ hadj.symm
    simp only [cf_mem_del, Finset.mem_union, cf_mem_R, cf_mem_privA]
    tauto
  refine ⟨?_, fun x hx => ?_⟩
  · rw [hDelU, hDelV, cfS', Finset.union_assoc]
    generalize cfR G S u v = R, cfPrivA G S u v = A, cfPrivB G S u v = B at *
    obtain ⟨hcliqueAB, -, hGR⟩ := cf_contract_adjacency G hclA hclB hdisjRA hdisjRB
    have hadjR : ∀ x, ∀ y ∈ R, (cfContract G A B).Adj x y ↔ G.Adj x y := fun x y hy =>
      ⟨hGR x y (Or.inr hy), fun h => (SimpleGraph.sup_adj _ _ _ _).mpr (Or.inl h)⟩
    have htrans : ∀ T ⊆ R, cfZ (cfContract G A B) (cfW w A B s t) T z = cfZ G w T z :=
      fun T hT => cf_congr _ _ _ _ _ _ (fun x _ y hy => hadjR x y (hT hy)) fun x hx => by
        simp [cfW, Finset.disjoint_left.mp hdisjRA (hT hx),
          Finset.disjoint_left.mp hdisjRB (hT hx)]
    have hside : ∀ (C : Finset V) (c : ℝ), (∀ x ∈ C, cfW w A B s t x = c * w x) →
        ∑ x ∈ C, (cfW w A B s t x : ℂ) * z *
          cfZ (cfContract G A B) (cfW w A B s t) (cfDel (cfContract G A B) R x) z =
        (c : ℂ) * ∑ x ∈ C, (w x : ℂ) * z * cfZ G w (cfDel G R x) z := by
      intro C c hC
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x hx => ?_
      rw [hC x hx, cfDel_congr _ G R x (hadjR x),
        htrans (cfDel G R x) (Finset.filter_subset _ _), Complex.ofReal_mul]
      ring
    have hst : (s : ℂ) + t ≠ 0 := by exact_mod_cast (add_pos hs ht).ne'
    rw [cf_union_clique_expansion G w hdisjRB hclB, cf_union_clique_expansion G w hdisjRA hclA,
      cf_union_clique_expansion _ _ (Finset.disjoint_union_right.mpr ⟨hdisjRA, hdisjRB⟩) hcliqueAB,
      Finset.sum_union hdisjAB, htrans R Finset.Subset.rfl,
      hside A (t / (s + t)) fun x hx => by simp [cfW, hx, Finset.disjoint_left.mp hdisjAB hx],
      hside B (s / (s + t)) fun x hx => by simp [cfW, hx],
      Complex.ofReal_div, Complex.ofReal_div, Complex.ofReal_add]
    simp only [mul_add, ← mul_assoc, mul_div_cancel₀ _ hst]
    ring
  · have hwx := hw x (hSsub hx)
    unfold cfW
    split_ifs <;> positivity

/-- Argument additivity along the preconnected domain `cfD`. -/
private lemma cf_arg_add_on_D (g₁₂ g₂₃ g₁₃ : ℂ → ℂ)
    (hcont₁₂ : ContinuousOn g₁₂ cfD) (hcont₂₃ : ContinuousOn g₂₃ cfD)
    (hmul : ∀ z ∈ cfD, g₁₃ z = g₁₂ z * g₂₃ z)
    (hslit₁₂ : ∀ z ∈ cfD, g₁₂ z ∈ Complex.slitPlane)
    (hslit₂₃ : ∀ z ∈ cfD, g₂₃ z ∈ Complex.slitPlane)
    (hslit₁₃ : ∀ z ∈ cfD, g₁₃ z ∈ Complex.slitPlane)
    (h1 : ∃ r₁₂ : ℝ, 0 < r₁₂ ∧ g₁₂ 1 = r₁₂)
    (h2 : ∃ r₂₃ : ℝ, 0 < r₂₃ ∧ g₂₃ 1 = r₂₃) :
    ∀ z ∈ cfD, Complex.arg (g₁₂ z) + Complex.arg (g₂₃ z) ∈ Set.Ioo (-Real.pi) Real.pi ∧
      Complex.arg (g₁₃ z) = Complex.arg (g₁₂ z) + Complex.arg (g₂₃ z) := by
  have hD : IsPreconnected cfD :=
    (convex_halfSpace_im_gt 0).isPreconnected.subset_closure (fun _ => Or.inl) <| by
      rintro z (hz | rfl)
      exacts [subset_closure hz, by simp [Complex.closure_setOfPred_lt_im]]
  set φ : ℂ → ℝ := fun z => Complex.arg (g₁₂ z) + Complex.arg (g₂₃ z)
  have hφ : ContinuousOn φ cfD :=
    (Complex.continuousOn_arg.comp hcont₁₂ hslit₁₂).add
      (Complex.continuousOn_arg.comp hcont₂₃ hslit₂₃)
  have himg := (hD.image φ hφ).ordConnected
  have h0 : 0 ∈ φ '' cfD := by
    obtain ⟨r, hr, hr1⟩ := h1
    obtain ⟨s, hs, hs1⟩ := h2
    exact ⟨1, Or.inr rfl, by
      simp [φ, hr1, hs1, Complex.arg_ofReal_of_nonneg, hr.le, hs.le]⟩
  have hne : ∀ θ ∈ φ '' cfD, (θ : Real.Angle) ≠ Real.pi := by
    rintro _ ⟨z, hz, rfl⟩ hπ
    refine Complex.slitPlane_arg_ne_pi (hslit₁₃ z hz) ?_
    rw [← Complex.arg_neg_one, ← Complex.arg_coe_angle_eq_iff, hmul z hz, Complex.arg_mul_coe_angle
      (Complex.slitPlane_ne_zero (hslit₁₂ z hz)) (Complex.slitPlane_ne_zero (hslit₂₃ z hz)),
      ← Real.Angle.coe_add, hπ, Complex.arg_neg_one]
  intro z hz
  have hbound : φ z ∈ Set.Ioo (-Real.pi) Real.pi := by
    have hzφ : φ z ∈ φ '' cfD := ⟨z, hz, rfl⟩
    refine ⟨lt_of_not_ge fun h => ?_, lt_of_not_ge fun h => ?_⟩
    · exact hne _ (himg.out hzφ h0 ⟨h, neg_nonpos.mpr Real.pi_pos.le⟩) (by simp)
    · exact hne _ (himg.out h0 hzφ ⟨Real.pi_pos.le, h⟩) rfl
  refine ⟨hbound, ?_⟩
  rw [hmul z hz]
  exact Complex.arg_mul (Complex.slitPlane_ne_zero (hslit₁₂ z hz))
    (Complex.slitPlane_ne_zero (hslit₂₃ z hz)) ⟨hbound.1, hbound.2.le⟩

/-- A positive combination of vectors in an open half-plane is nonzero. -/
private lemma cf_sum_rays_ne_zero {ι : Type*} (s : Finset ι) (α : ι → ℝ) (ρ : ι → ℝ)
    (hne : s.Nonempty) (hρ : ∀ i ∈ s, 0 < ρ i)
    (hα : ∀ i ∈ s, ∀ j ∈ s, |α i - α j| < Real.pi) :
    ∑ i ∈ s, (ρ i : ℂ) * Complex.exp ((α i : ℂ) * Complex.I) ≠ 0 := by
  obtain ⟨i₁, hi₁, hmax⟩ := s.exists_min_image (fun i => -α i) hne
  obtain ⟨i₂, hi₂, hmin⟩ := s.exists_min_image α hne
  have hrange := (abs_lt.mp (hα i₁ hi₁ i₂ hi₂)).2
  set m : ℝ := (α i₁ + α i₂) / 2 with hm
  intro hsum
  have hpos : 0 < ∑ i ∈ s, ρ i * Real.cos (α i - m) :=
    Finset.sum_pos (fun i hi => mul_pos (hρ i hi) (Real.cos_pos_of_mem_Ioo
      ⟨by linarith [hmin i hi], by linarith [hmax i hi]⟩)) hne
  refine hpos.ne' ?_
  calc ∑ i ∈ s, ρ i * Real.cos (α i - m)
      = (Complex.exp (-m * Complex.I) *
          ∑ i ∈ s, (ρ i : ℂ) * Complex.exp (α i * Complex.I)).re := by
        rw [Finset.mul_sum, Complex.re_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [mul_left_comm, ← Complex.exp_add, ← add_mul, Complex.re_ofReal_mul, neg_add_eq_sub,
          ← Complex.ofReal_sub, Complex.exp_ofReal_mul_I_re]
    _ = 0 := by rw [hsum, mul_zero, Complex.zero_re]

/-- Helper for the three-term compatibility lemma: a ratio `b / a` with `a` and `b` nonzero and
`a + r * b ≠ 0` for all `r > 0` lies in the slit plane. -/
private lemma cf_slit_of_pair (a b : ℂ) (ha : a ≠ 0) (hb : b ≠ 0)
    (hp : ∀ r : ℝ, 0 < r → a + (r : ℂ) * b ≠ 0) :
    b / a ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  by_contra! h
  have hlt : (b / a).re < 0 :=
    h.1.lt_of_ne fun h0 => div_ne_zero hb ha (Complex.ext h0 h.2)
  have hba : b = ((b / a).re : ℂ) * a := (div_eq_iff ha).mp (Complex.ext rfl h.2)
  generalize (b / a).re = q at hlt hba
  refine hp (-q⁻¹) (neg_pos.mpr (inv_lt_zero.mpr hlt)) ?_
  rw [hba, ← mul_assoc, ← Complex.ofReal_mul, neg_mul, inv_mul_cancel₀ hlt.ne]
  simp

/-- A function `f` with a positive real value at `1` and no zero in the upper half-plane has no
zero on `cfD`. -/
private lemma cf_ne_zero_on_D {f : ℂ → ℂ} (h1 : ∃ r : ℝ, 0 < r ∧ f 1 = (r : ℂ))
    (hnz : ∀ z : ℂ, 0 < z.im → f z ≠ 0) : ∀ z ∈ cfD, f z ≠ 0 := by
  obtain ⟨r, hr, hr1⟩ := h1
  rintro z (hz | rfl)
  · exact hnz z hz
  · rw [hr1]
    exact Complex.ofReal_ne_zero.mpr hr.ne'

/-- Let `f` and `g` be continuous, with positive real values at `1` and no zeros in the upper
half-plane, and suppose that `f + r * g` has no zero there for any `r > 0`. Then `g / f` is
continuous on `cfD`, maps `cfD` into the slit plane and has a positive real value at `1`. -/
private lemma cf_quotient_on_D {f g : ℂ → ℂ} (hf : Continuous f) (hg : Continuous g)
    (hf1 : ∃ r : ℝ, 0 < r ∧ f 1 = (r : ℂ)) (hg1 : ∃ r : ℝ, 0 < r ∧ g 1 = (r : ℂ))
    (hf0 : ∀ z : ℂ, 0 < z.im → f z ≠ 0) (hg0 : ∀ z : ℂ, 0 < z.im → g z ≠ 0)
    (hp : ∀ z : ℂ, 0 < z.im → ∀ r : ℝ, 0 < r → f z + (r : ℂ) * g z ≠ 0) :
    ContinuousOn (fun z => g z / f z) cfD ∧ (∀ z ∈ cfD, g z / f z ∈ Complex.slitPlane) ∧
      ∃ r : ℝ, 0 < r ∧ g 1 / f 1 = (r : ℂ) := by
  have hfD := cf_ne_zero_on_D hf1 hf0
  obtain ⟨a, ha, hfa⟩ := hf1
  obtain ⟨b, hb, hgb⟩ := hg1
  have h1 : g 1 / f 1 = ((b / a : ℝ) : ℂ) := by rw [hgb, hfa, Complex.ofReal_div]
  refine ⟨hg.continuousOn.div hf.continuousOn hfD, ?_, b / a, div_pos hb ha, h1⟩
  rintro z (hz | rfl)
  · exact cf_slit_of_pair _ _ (hf0 z hz) (hg0 z hz) (hp z hz)
  · rw [h1, Complex.ofReal_mem_slitPlane]
    exact div_pos hb ha

/-- Three-term compatibility from pairwise compatibility. -/
private lemma cf_three_compat (f₁ f₂ f₃ : ℂ → ℂ)
    (hcont₁ : Continuous f₁) (hcont₂ : Continuous f₂) (hcont₃ : Continuous f₃)
    (h1 : ∃ r₁ : ℝ, 0 < r₁ ∧ f₁ 1 = (r₁ : ℂ))
    (h2 : ∃ r₂ : ℝ, 0 < r₂ ∧ f₂ 1 = (r₂ : ℂ))
    (h3 : ∃ r₃ : ℝ, 0 < r₃ ∧ f₃ 1 = (r₃ : ℂ))
    (hnz : ∀ z : ℂ, 0 < z.im → f₁ z ≠ 0 ∧ f₂ z ≠ 0 ∧ f₃ z ≠ 0)
    (hp₁₂ : ∀ z : ℂ, 0 < z.im → ∀ r : ℝ, 0 < r → f₁ z + (r : ℂ) * f₂ z ≠ 0)
    (hp₁₃ : ∀ z : ℂ, 0 < z.im → ∀ r : ℝ, 0 < r → f₁ z + (r : ℂ) * f₃ z ≠ 0)
    (hp₂₃ : ∀ z : ℂ, 0 < z.im → ∀ r : ℝ, 0 < r → f₂ z + (r : ℂ) * f₃ z ≠ 0) :
    ∀ z : ℂ, 0 < z.im → ∀ c₁ c₂ c₃ : ℝ, 0 < c₁ → 0 < c₂ → 0 < c₃ →
      (c₁ : ℂ) * f₁ z + (c₂ : ℂ) * f₂ z + (c₃ : ℂ) * f₃ z ≠ 0 := by
  have hnz1 := fun z hz => (hnz z hz).1
  have hnz2 := fun z hz => (hnz z hz).2.1
  have hnz3 := fun z hz => (hnz z hz).2.2
  obtain ⟨hcont12, hs12, hg12⟩ := cf_quotient_on_D hcont₁ hcont₂ h1 h2 hnz1 hnz2 hp₁₂
  obtain ⟨hcont23, hs23, hg23⟩ := cf_quotient_on_D hcont₂ hcont₃ h2 h3 hnz2 hnz3 hp₂₃
  obtain ⟨-, hs13, -⟩ := cf_quotient_on_D hcont₁ hcont₃ h1 h3 hnz1 hnz3 hp₁₃
  intro z hz c₁ c₂ c₃ hc₁ hc₂ hc₃ hcon
  have hzD : z ∈ cfD := Or.inl hz
  have hadd : Complex.arg (f₃ z / f₁ z) =
      Complex.arg (f₂ z / f₁ z) + Complex.arg (f₃ z / f₂ z) :=
    (cf_arg_add_on_D _ _ (fun z => f₃ z / f₁ z) hcont12 hcont23
      (fun z hz => (div_mul_div_cancel₀' (cf_ne_zero_on_D h2 hnz2 z hz) _ _).symm)
      hs12 hs23 hs13 hg12 hg23 z hzD).2
  have harg : ∀ x ∈ Complex.slitPlane, |Complex.arg x| < Real.pi := fun x hx =>
    abs_lt.mpr ⟨Complex.neg_pi_lt_arg x,
      (Complex.arg_le_pi x).lt_of_ne (Complex.mem_slitPlane_iff_arg.mp hx).1⟩
  have hA12 := harg _ (hs12 z hzD)
  have hA23 := harg _ (hs23 z hzD)
  have hA13 := harg _ (hs13 z hzD)
  have hρ : ∀ c : ℝ, 0 < c → ∀ x ∈ Complex.slitPlane, 0 < c * ‖x‖ := fun c hc x hx =>
    mul_pos hc (norm_pos_iff.mpr (Complex.slitPlane_ne_zero hx))
  have hray : ∀ (c : ℝ) (x : ℂ),
      ((c * ‖x‖ : ℝ) : ℂ) * Complex.exp ((Complex.arg x : ℂ) * Complex.I) = c * x := by
    intro c x
    rw [Complex.ofReal_mul, mul_assoc, Complex.norm_mul_exp_arg_mul_I]
  refine cf_sum_rays_ne_zero (Finset.univ : Finset (Fin 3))
    ![0, Complex.arg (f₂ z / f₁ z), Complex.arg (f₃ z / f₁ z)]
    ![c₁, c₂ * ‖f₂ z / f₁ z‖, c₃ * ‖f₃ z / f₁ z‖] ⟨0, Finset.mem_univ 0⟩ ?_ ?_ ?_
  · intro i _
    fin_cases i
    exacts [hc₁, hρ c₂ hc₂ _ (hs12 z hzD), hρ c₃ hc₃ _ (hs13 z hzD)]
  · rw [hadd] at hA13 ⊢
    intro i _ j _
    fin_cases i <;> fin_cases j <;> simp [hA12, hA23, hA13, Real.pi_pos, -neg_add_rev]
  · rw [Fin.sum_univ_three]
    change (c₁ : ℂ) * Complex.exp ((0 : ℝ) * Complex.I) +
      ((c₂ * ‖f₂ z / f₁ z‖ : ℝ) : ℂ) * Complex.exp (Complex.arg (f₂ z / f₁ z) * Complex.I) +
      ((c₃ * ‖f₃ z / f₁ z‖ : ℝ) : ℂ) * Complex.exp (Complex.arg (f₃ z / f₁ z) * Complex.I) = 0
    rw [hray, hray, Complex.ofReal_zero, zero_mul, Complex.exp_zero]
    linear_combination (f₁ z)⁻¹ * hcon - (c₁ : ℂ) * mul_inv_cancel₀ (hnz1 z hz)

/-- Vertex recurrence at `v ∈ S` for the weight that is `r` at `v` and `w` elsewhere, written with
the sums for `w`. -/
private lemma cf_update_recurrence {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    (w : V → ℝ) {S : Finset V} {v : V} (hv : v ∈ S) (r : ℝ) (z : ℂ) :
    cfZ G (Function.update w v r) S z =
      cfZ G w (S.erase v) z + (r : ℂ) * (z * cfZ G w (cfDel G S v) z) := by
  rw [cf_vertex_recurrence G _ S v hv z, Function.update_self,
    cf_congr_update_outside G w _ z v (Finset.notMem_erase v S) r,
    cf_congr_update_outside G w _ z v (fun h => ((cf_mem_del G S v v).mp h).2.1 rfl) r,
    mul_assoc]

/-- The weighted independence sum has no zeros in the upper half-plane. -/
private lemma cf_main_nonvanishing {V : Type*} [DecidableEq V] (S : Finset V)
    (G : SimpleGraph V) (w : V → ℝ) (hcf : cfClawFreeOn G S)
    (hpos : ∀ x ∈ S, 0 < w x) (z : ℂ) (hz : 0 < z.im) : cfZ G w S z ≠ 0 := by
  classical
  induction S using Finset.strongInduction generalizing G w z with | H S IH
  obtain rfl | ⟨v, hv⟩ := S.eq_empty_or_nonempty
  · simp [cf_empty_Z]
  have hz0 : ∀ z : ℂ, 0 < z.im → z ≠ 0 := by
    rintro _ hz rfl
    exact hz.ne rfl
  have hsub : ∀ T ⊂ S, ∀ z : ℂ, 0 < z.im → cfZ G w T z ≠ 0 := fun T hT z hz =>
    IH T hT G w (cf_clawFree_mono G S T hcf hT.subset) (fun x hx => hpos x (hT.subset hx)) z hz
  have hone : ∀ T ⊂ S, ∃ r : ℝ, 0 < r ∧ cfZ G w T 1 = (r : ℂ) := fun T hT =>
    cf_at_one G w T fun x hx => (hpos x (hT.subset hx)).le
  by_cases hN : ∃ u ∈ S, G.Adj v u
  · obtain ⟨u, hu, hvu⟩ := hN
    have huE : u ∈ S.erase v := Finset.mem_erase.mpr ⟨hvu.ne', hu⟩
    have hvE : v ∈ S.erase u := Finset.mem_erase.mpr ⟨hvu.ne, hv⟩
    have hE : (S.erase v).erase u ⊂ S :=
      (Finset.erase_ssubset huE).trans (Finset.erase_ssubset hv)
    have hDel : ∀ p ∈ S, cfDel G S p ⊂ S := fun p hp =>
      Finset.filter_ssubset.mpr ⟨p, hp, by simp⟩
    have hcont : ∀ p, Continuous fun z => z * cfZ G w (cfDel G S p) z := fun p =>
      continuous_id.mul (cf_continuous G w _)
    have hval : ∀ p ∈ S, ∃ r : ℝ, 0 < r ∧ 1 * cfZ G w (cfDel G S p) 1 = (r : ℂ) := fun p hp => by
      simpa only [one_mul] using hone _ (hDel p hp)
    have hstep : ∀ p ∈ S, ∀ q ∈ S.erase p, G.Adj q p → ∀ z : ℂ, 0 < z.im → ∀ r : ℝ, 0 < r →
        cfZ G w ((S.erase p).erase q) z + (r : ℂ) * (z * cfZ G w (cfDel G S q) z) ≠ 0 := by
      intro p hp q hq hqp z hz r hr
      rw [← cf_del_erase G S hqp, ← cf_update_recurrence G w hq r z]
      refine IH _ (Finset.erase_ssubset hp) G _
        (cf_clawFree_mono G S _ hcf (Finset.erase_subset p S)) (fun x hx => ?_) z hz
      obtain rfl | hxq := eq_or_ne x q
      · rwa [Function.update_self]
      · rw [Function.update_of_ne hxq]
        exact hpos x (Finset.mem_of_mem_erase hx)
    have huv : ∀ z : ℂ, 0 < z.im → ∀ r : ℝ, 0 < r →
        z * cfZ G w (cfDel G S u) z + (r : ℂ) * (z * cfZ G w (cfDel G S v) z) ≠ 0 := by
      intro z hz r hr
      obtain ⟨hid, hpos'⟩ :=
        cf_contract_identity G S u v w 1 r hu hv hvu.symm hcf hpos one_pos hr z
      have h := mul_ne_zero (hz0 z hz) (mul_ne_zero
        (Complex.ofReal_ne_zero.mpr (add_pos one_pos hr).ne')
        (IH _ (cf_contract_ssubset G S u v hu).2.2.2 _ _
          (cf_contract_clawFreeOn G S u v hu hv hvu.symm hcf) hpos' z hz))
      rwa [← hid, Complex.ofReal_one, one_mul, mul_add, mul_left_comm z] at h
    have h := cf_three_compat _ _ _ (cf_continuous G w _) (hcont u) (hcont v) (hone _ hE)
      (hval u hu) (hval v hv)
      (fun z hz => ⟨hsub _ hE z hz, mul_ne_zero (hz0 z hz) (hsub _ (hDel u hu) z hz),
        mul_ne_zero (hz0 z hz) (hsub _ (hDel v hv) z hz)⟩)
      (hstep v hv u huE hvu.symm)
      (by simpa only [Finset.erase_right_comm] using hstep u hu v hvE hvu)
      huv z hz 1 (w u) (w v) one_pos (hpos u hu) (hpos v hv)
    rwa [cf_vertex_recurrence G w S v hv z, cf_vertex_recurrence G w (S.erase v) u huE z,
      cf_del_erase G S hvu.symm, mul_assoc, mul_assoc, ← one_mul (cfZ G w _ z),
      ← Complex.ofReal_one]
  · have hDel : cfDel G S v = S.erase v := by
      ext x
      rw [cf_mem_del, Finset.mem_erase]
      grind
    rw [cf_vertex_recurrence G w S v hv z, hDel, ← one_add_mul]
    refine mul_ne_zero (fun h => (mul_pos (hpos v hv) hz).ne' ?_)
      (hsub _ (Finset.erase_ssubset hv) z hz)
    simpa using congrArg Complex.im h

open Classical in
/-- For a graph `G` on a finite vertex set, the value of `independencePoly G` at an element `x` of a
commutative ring is the sum of `x ^ J.card` over the independent sets `J` of `G`. -/
private lemma cf_aeval_independencePoly {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {R : Type*} [CommRing R] (x : R) :
    Polynomial.aeval x (independencePoly G) =
      ∑ J : Finset V, if cfIndep G J then x ^ J.card else 0 := by
  rw [independencePoly, map_sum, ← Finset.sum_fiberwise_of_maps_to (g := Finset.card)
    (t := Finset.range (Fintype.card V + 1))
    fun J _ => Finset.mem_range_succ_iff.mpr J.card_le_univ]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Finset.sum_filter, Finset.filter_filter,
    Finset.sum_congr rfl fun J hJ => by rw [(Finset.mem_filter.mp hJ).2.1], Finset.sum_const]
  simp only [zsmul_eq_mul, Int.cast_natCast, map_mul, map_natCast, map_pow, Polynomial.aeval_X,
    nsmul_eq_mul]
  congr!

/-- A real polynomial with no zeros in the open upper half-plane splits. -/
private lemma cf_splits_of_no_roots_upperHalfPlane (p : Polynomial ℝ)
    (h : ∀ z : ℂ, 0 < z.im → Polynomial.aeval z p ≠ 0) : p.Splits := by
  refine .of_splits_map (algebraMap ℝ ℂ) (IsAlgClosed.splits _) fun a ha =>
    ⟨a.re, Complex.ext rfl ?_⟩
  have hroot : Polynomial.aeval a p = 0 := (Polynomial.mem_aroots.mp ha).2
  rcases lt_trichotomy a.im 0 with hlt | h0 | hgt
  · refine absurd ?_ (h (starRingEnd ℂ a) (by simpa using hlt))
    rw [Polynomial.aeval_conj, hroot, map_zero]
  · exact h0.symm
  · exact absurd hroot (h a hgt)

/-- If every `k`-element set is independent, the independent `k`-sets are the full layer. -/
private lemma cf_indepSetFinset_eq_powersetCard {V : Type*} [fin : Fintype V]
    [decEq : DecidableEq V] (G : SimpleGraph V) [decAdj : DecidableRel G.Adj] (k : ℕ)
    (hindep : ∀ s : Finset V, s.card = k → G.IsIndepSet (s : Set V)) :
    G.indepSetFinset k = Finset.univ.powersetCard k := by
  ext s
  rw [SimpleGraph.mem_indepSetFinset_iff, SimpleGraph.isNIndepSet_iff, Finset.mem_powersetCard]
  exact ⟨fun h => ⟨Finset.subset_univ s, h.2⟩, fun h => ⟨hindep s h.2, h.2⟩⟩

@[expose] public section

/-- **Chudnovsky–Seymour theorem.** Let $G$ be a claw-free simple graph on a finite vertex set
$V$, and let $I(G) = \sum_{k=0}^{|V|} i_k X^k \in \mathbb{Z}[X]$ be its independence polynomial,
where $i_k$ is the number of independent sets of $G$ with $k$ vertices. Then $I(G)$, viewed as a
polynomial with real coefficients, splits over $\mathbb{R}$: it is a constant times a product of
linear factors $X - r$ with $r \in \mathbb{R}$, so all its roots are real.

Proves `Wanted` entry `independence_poly_of_claw_free_splits`.

Source: Moussa Benoumhani, "On the Modes of the Independence Polynomial of
the Centipede," Journal of Integer Sequences 15 (2012), Article 12.5.1,
unnumbered Chudnovsky–Seymour theorem, lines 142–144,
https://cs.uwaterloo.ca/journals/JIS/VOL15/Benoumhani/benoumhani8.tex
quoting M. Chudnovsky and P. Seymour, "The roots of the independence
polynomial of a clawfree graph," J. Combin. Theory Ser. B 97 (2007), 350–357
(biblio lines 499–501). -/
public theorem independence_poly_of_claw_free_splits :
    ∀ {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      clawFree G → ((independencePoly G).map (Int.castRingHom ℝ)).Splits := by
  intro V _ _ G _ hcf
  refine cf_splits_of_no_roots_upperHalfPlane _ fun z hz => ?_
  rw [← algebraMap_int_eq, Polynomial.aeval_map_algebraMap, cf_aeval_independencePoly]
  simpa [cfZ] using cf_main_nonvanishing _ G _ (cf_clawFree_univ G hcf) (fun _ _ => one_pos) z hz

/-- **Coefficients of the independence polynomial.** Let $G$ be a simple graph on a finite vertex
set $V$, and let $I(G) = \sum_{k=0}^{|V|} i_k X^k \in \mathbb{Z}[X]$ be its independence
polynomial, where $i_k$ is the number of independent sets of $G$ with $k$ vertices. Then for every
natural number $k$, the coefficient of $X^k$ in $I(G)$ is the number of independent sets of $G$
with exactly $k$ vertices. -/
public theorem independencePoly_coeff {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) :
    (independencePoly G).coeff k = ((G.indepSetFinset k).card : ℤ) := by
  classical
  have hcard : ∀ j : ℕ, (Finset.univ.filter
      fun s : Finset V => s.card = j ∧ ∀ a ∈ s, ∀ b ∈ s, a ≠ b → ¬ G.Adj a b) =
      G.indepSetFinset j := by
    intro j
    ext s
    simp [SimpleGraph.isNIndepSet_iff, Set.Pairwise, and_comm]
  simp only [independencePoly, hcard, Polynomial.finsetSum_coeff, zsmul_eq_mul,
    Polynomial.coeff_intCast_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.mem_range, Nat.lt_succ_iff, Int.cast_id]
  split_ifs with h
  · rfl
  · symm
    rw [Nat.cast_eq_zero, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro s hs
    rw [SimpleGraph.mem_indepSetFinset_iff, SimpleGraph.isNIndepSet_iff] at hs
    exact h (hs.2 ▸ s.card_le_univ)

/-- **Evaluating the independence polynomial.** Let $G$ be a simple graph on a finite vertex set
$V$, and let $I(G) = \sum_{k=0}^{|V|} i_k X^k \in \mathbb{Z}[X]$ be its independence polynomial,
where $i_k$ is the number of independent sets of $G$ with $k$ vertices. Then for every element
$x$ of a commutative ring $R$, the value of $I(G)$ at $x$ is $\sum_S x^{|S|}$, the sum running
over all independent sets $S \subseteq V$ of $G$, the empty set included. -/
public theorem aeval_independencePoly {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {R : Type*} [CommRing R] (x : R) :
    Polynomial.aeval x (independencePoly G)
      = ∑ s ∈ Finset.univ.filter (fun s : Finset V => G.IsIndepSet (s : Set V)),
        x ^ s.card := by
  rw [cf_aeval_independencePoly, Finset.sum_filter]
  congr!

/-- **Independence polynomial of the edgeless graph.** Let $V$ be a finite set. For a simple
graph $G$ on $V$, let $I(G) = \sum_{k=0}^{|V|} i_k X^k \in \mathbb{Z}[X]$ be its independence
polynomial, where $i_k$ is the number of independent sets of $G$ with $k$ vertices. If $G$ is the
graph on $V$ with no edges, then $I(G) = (1 + X)^{|V|}$. -/
public theorem independencePoly_bot {V : Type*} [Fintype V] [DecidableEq V] :
    independencePoly (⊥ : SimpleGraph V) = (1 + Polynomial.X) ^ Fintype.card V := by
  classical
  rw [Polynomial.ext_iff]
  intro k
  have hindep : ∀ s : Finset V, (⊥ : SimpleGraph V).IsIndepSet (s : Set V) := by
    intro s
    rw [SimpleGraph.isIndepSet_iff]
    intro a _ b _ _
    simp only [SimpleGraph.bot_adj, not_false_eq_true]
  have hset := cf_indepSetFinset_eq_powersetCard (⊥ : SimpleGraph V) k (fun s _ => hindep s)
  rw [independencePoly_coeff, Polynomial.coeff_one_add_X_pow, hset,
    Finset.card_powersetCard, Finset.card_univ]

/-- **Independence polynomial of the complete graph.** Let $V$ be a finite set. For a simple
graph $G$ on $V$, let $I(G) = \sum_{k=0}^{|V|} i_k X^k \in \mathbb{Z}[X]$ be its independence
polynomial, where $i_k$ is the number of independent sets of $G$ with $k$ vertices. If $G$ is the
complete graph on $V$, then $I(G) = 1 + |V|\,X$. -/
public theorem independencePoly_top {V : Type*} [Fintype V] [DecidableEq V] :
    independencePoly (⊤ : SimpleGraph V)
      = 1 + Polynomial.C (Fintype.card V : ℤ) * Polynomial.X := by
  classical
  have hindep : ∀ s : Finset V,
      (⊤ : SimpleGraph V).IsIndepSet (s : Set V) ↔ s.card ≤ 1 := by
    intro s
    simp [Set.Pairwise, Finset.card_le_one]
  rw [Polynomial.ext_iff]
  intro k
  rw [independencePoly_coeff]
  obtain hk | hk := le_or_gt k 1
  · rw [cf_indepSetFinset_eq_powersetCard _ k fun s hs => (hindep s).mpr (hs.trans_le hk),
      Finset.card_powersetCard, Finset.card_univ]
    obtain rfl | rfl := Nat.le_one_iff_eq_zero_or_eq_one.mp hk <;>
      simp [Polynomial.coeff_one, Polynomial.coeff_X]
  · have hempty : (⊤ : SimpleGraph V).indepSetFinset k = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro s hs
      rw [SimpleGraph.mem_indepSetFinset_iff, SimpleGraph.isNIndepSet_iff, hindep] at hs
      omega
    simp [hempty, Polynomial.coeff_one, Polynomial.coeff_X, hk.ne', (zero_lt_one.trans hk).ne']

end

end MetaMathlibExt

@[expose] public section

namespace SimpleGraph

/-- **Claw-free graph.** A simple graph $G$ on a vertex set $V$, not necessarily finite, is
claw-free if it has no induced claw $K_{1,3}$: there are no vertices
$c, \ell_1, \ell_2, \ell_3 \in V$ such that $\ell_1, \ell_2, \ell_3$ are pairwise distinct, each
is adjacent to $c$ and different from $c$, and no two of them are adjacent. -/
public def IsClawFree {V : Type*} (G : SimpleGraph V) : Prop :=
  ¬ ∃ c l₁ l₂ l₃ : V, c ≠ l₁ ∧ c ≠ l₂ ∧ c ≠ l₃ ∧ l₁ ≠ l₂ ∧ l₁ ≠ l₃ ∧ l₂ ≠ l₃ ∧
    G.Adj c l₁ ∧ G.Adj c l₂ ∧ G.Adj c l₃ ∧ ¬ G.Adj l₁ l₂ ∧ ¬ G.Adj l₁ l₃ ∧ ¬ G.Adj l₂ l₃

/-- **Claw-free graphs have no induced claw.** Let $G$ be a simple graph on an arbitrary vertex
set. Then $G$ is claw-free if and only if the claw $K_{1,3}$, the star graph on four vertices
whose center is adjacent to the other three, is not an induced subgraph of $G$, that is, there is
no injective map from its vertices to those of $G$ that preserves both adjacency and
nonadjacency. -/
public theorem isClawFree_iff_not_isIndContained {V : Type*} (G : SimpleGraph V) :
    G.IsClawFree ↔ ¬ (starGraph (0 : Fin 4)).IsIndContained G := by
  constructor
  · rintro hcf ⟨f⟩
    exact hcf ⟨f 0, f 1, f 2, f 3, by simp [f.injective.eq_iff, starGraph_adj]⟩
  · rintro hnd ⟨c, l₁, l₂, l₃, hc1, hc2, hc3, h12, h13, h23, ha1, ha2, ha3, hn12, hn13, hn23⟩
    have hinj : Function.Injective ![c, l₁, l₂, l₃] := by
      simp [Function.Injective, Fin.forall_fin_succ, *, Ne.symm]
    have hadj : ∀ a b, G.Adj (![c, l₁, l₂, l₃] a) (![c, l₁, l₂, l₃] b) ↔
        (starGraph (0 : Fin 4)).Adj a b := by
      simp [Fin.forall_fin_succ, starGraph_adj, *, G.adj_comm _ c, G.adj_comm l₂ l₁,
        G.adj_comm l₃ l₁, G.adj_comm l₃ l₂]
    exact hnd ⟨⟨⟨_, hinj⟩, hadj _ _⟩⟩

end SimpleGraph

namespace MetaMathlibExt

/-- **The two definitions of claw-free agree.** A simple graph on a finite vertex set is a
claw-free finite graph if and only if it is a claw-free graph in the sense defined for graphs on
arbitrary vertex sets. -/
public theorem clawFree_iff_isClawFree {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    clawFree G ↔ G.IsClawFree :=
  Iff.rfl

/-- **Claw-free finite graphs have no induced claw.** Let $G$ be a simple graph on a finite
vertex set. Then $G$ is claw-free if and only if the claw $K_{1,3}$, the star graph on four
vertices whose center is adjacent to the other three, is not an induced subgraph of $G$, that is,
there is no injective map from its vertices to those of $G$ that preserves both adjacency and
nonadjacency. -/
public theorem clawFree_iff_not_isIndContained {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    clawFree G ↔ ¬ (SimpleGraph.starGraph (0 : Fin 4)).IsIndContained G :=
  (clawFree_iff_isClawFree G).trans G.isClawFree_iff_not_isIndContained

end MetaMathlibExt

end
