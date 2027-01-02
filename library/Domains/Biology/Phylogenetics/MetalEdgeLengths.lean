/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Phylogenetics.CoalescentPairPaths
public import CSLibExt.Bioinformatics.Phylogenetics.Splits
import all Domains.Biology.Phylogenetics.CoalescentPairPaths

/-!
**Additive edge lengths for the two-lineage marginal.** Every child edge is assigned its
ordinary substitution length plus $3/8$ times the logarithm of the ratio of child to parent
ancestral signals. The corrections telescope along paths to the common ancestor.

Source: G. Dasarathy, R. Nowak and S. Roch, *Data requirement for phylogenetic inference from
multiple loci: a new distance method*, [arXiv:1404.7055][dasarathy2015metal],
Theorem 3.
-/

public noncomputable section

open Finset Real
open Domains.Biology.Phylogenetics.StochasticFarris (SpeciesPhylogeny)
open Domains.Biology.Phylogenetics.CoalescentPairPaths
open Domains.Biology.Phylogenetics.MetalAncestralSignal
open MathlibExt.Biology.PopulationGenetics.MultispeciesCoalescent (SpeciesTree)

namespace Domains.Biology.Phylogenetics.MetalEdgeLengths

private def atChild {n : ℕ} (S : SpeciesPhylogeny n) (q : ℝ) : SpeciesTree n → ℝ
  | .leaf _ => 1
  | T@(.node _ _ t) => branchSignal (8 * S.mutationRate T.taxa / 3) t q

private def duration {n : ℕ} (S : SpeciesPhylogeny n) : SpeciesTree n → ℝ
  | .leaf i => S.terminalTime i
  | .node _ _ t => t

private def edgeWeight {n : ℕ} (S : SpeciesPhylogeny n) (q : ℝ) (T : SpeciesTree n) : ℝ :=
  duration S T * S.mutationRate T.taxa + 3 / 8 * (log (atChild S q T) - log q)

private def descendants {n : ℕ} (S : SpeciesPhylogeny n) (q : ℝ) :
    SpeciesTree n → List (Finset (Fin n) × ℝ)
  | T@(.leaf _) => [(T.taxa, edgeWeight S q T)]
  | T@(.node l h _) => (T.taxa, edgeWeight S q T) ::
      (descendants S (atChild S q T) l ++ descendants S (atChild S q T) h)

/-- **Corrected edge lengths on the original topology.** Each nonroot edge with child clade
$U$ contributes $(U,\mu_U\tau_U+\frac38(\log q_U-\log q_{\rm parent}))$. At a tip $q_U=1$;
the root has $q=1/(1+8\mu_{\rm root}/3)$. Both root-child edges are retained.

Source: Dasarathy, Nowak and Roch, [arXiv:1404.7055][dasarathy2015metal],
Theorem 3; telescoping edge representation derived here. -/
def correctedEdges {n : ℕ} (S : SpeciesPhylogeny n) : List (Finset (Fin n) × ℝ) :=
  match S.tree with
  | .leaf _ => []
  | .node l r _ => descendants S (1 / (1 + 8 * S.mutationRate univ / 3)) l ++
      descendants S (1 / (1 + 8 * S.mutationRate univ / 3)) r

private def cut {n : ℕ} (x y : Fin n) (e : Finset (Fin n) × ℝ) : ℝ :=
  if x ∈ e.1 ↔ y ∈ e.1 then 0 else e.2

private def raw {n : ℕ} (S : SpeciesPhylogeny n) (x y : Fin n) (T : SpeciesTree n) : ℝ :=
  SpeciesPhylogeny.heights.through
      { S with mutationRate := fun U ↦ if y ∈ U then 0 else S.mutationRate U } x T +
    SpeciesPhylogeny.heights.through
      { S with mutationRate := fun U ↦ if x ∈ U then 0 else S.mutationRate U } y T

private def shift {n : ℕ} (S : SpeciesPhylogeny n) (x y : Fin n) (q : ℝ) (T : SpeciesTree n) : ℝ :=
  if x ∈ T.taxa ∧ y ∈ T.taxa then -3 / 4 * log (descend S.mutationRate x y q T)
  else if x ∈ T.taxa ∨ y ∈ T.taxa then -3 / 8 * log q else 0

private theorem through_leaf {n : ℕ} (S : SpeciesPhylogeny n) (i x : Fin n) :
    SpeciesPhylogeny.heights.through S x (.leaf i) =
      if i = x then S.terminalTime i * S.mutationRate {i} else 0 := rfl

private theorem through_node {n : ℕ} (S : SpeciesPhylogeny n) (x : Fin n) (l r : SpeciesTree n)
    (t : ℝ) : SpeciesPhylogeny.heights.through S x (.node l r t) =
      (if x ∈ l.taxa ∪ r.taxa then t * S.mutationRate (l.taxa ∪ r.taxa) else 0) +
      SpeciesPhylogeny.heights.through S x l + SpeciesPhylogeny.heights.through S x r := rfl

private theorem descend_node {n : ℕ} (rate : Finset (Fin n) → ℝ) (x y : Fin n) (l r : SpeciesTree n)
    (q t : ℝ) : descend rate x y q (.node l r t) =
      if x ∈ l.taxa ∪ r.taxa ∧ y ∈ l.taxa ∪ r.taxa then
        if x ∈ l.taxa ∧ y ∈ l.taxa then
          descend rate x y (branchSignal (8 * rate (l.taxa ∪ r.taxa) / 3) t q) l
        else if x ∈ r.taxa ∧ y ∈ r.taxa then
          descend rate x y (branchSignal (8 * rate (l.taxa ∪ r.taxa) / 3) t q) r
        else branchSignal (8 * rate (l.taxa ∪ r.taxa) / 3) t q
      else q := rfl

private theorem raw_node {n : ℕ} (S : SpeciesPhylogeny n) (x y : Fin n) (l r : SpeciesTree n)
    (t : ℝ) : raw S x y (.node l r t) = raw S x y l + raw S x y r +
      cut x y ((l.taxa ∪ r.taxa), t * S.mutationRate (l.taxa ∪ r.taxa)) := by
  delta raw
  simp only [through_node, cut]
  by_cases hx : x ∈ l.taxa ∪ r.taxa <;> by_cases hy : y ∈ l.taxa ∪ r.taxa <;>
    simp [hx, hy] <;> ring

private theorem disjoint_children {n : ℕ} {l r : SpeciesTree n} {t : ℝ}
    (h : (SpeciesTree.node l r t).shape.leaves.Nodup) :
    l.shape.leaves.Nodup ∧ r.shape.leaves.Nodup ∧ Disjoint l.taxa r.taxa := by
  change (l.shape.leaves + r.shape.leaves).Nodup at h
  obtain ⟨hl, hr, hd⟩ := Multiset.nodup_add.mp h
  exact ⟨hl, hr, disjoint_left.mpr fun {_} hxl hxr ↦ Multiset.disjoint_left.mp hd
    ((l.mem_taxa_iff_mem_leaves _).mp hxl) ((r.mem_taxa_iff_mem_leaves _).mp hxr)⟩

private theorem telescope {n : ℕ} (S : SpeciesPhylogeny n) {x y : Fin n} (hxy : x ≠ y)
    (T : SpeciesTree n) (q : ℝ) (hnd : T.shape.leaves.Nodup) :
    ((descendants S q T).map (cut x y)).sum = raw S x y T + shift S x y q T := by
  induction T generalizing q with
  | leaf i =>
    simp only [descendants, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    simp only [cut, edgeWeight, raw, shift, duration, atChild, SpeciesTree.taxa, mem_singleton,
      through_leaf, log_one, zero_sub]
    by_cases hx : x = i <;> by_cases hy : y = i <;> simp_all [eq_comm] <;> ring
  | node l r t hl hr =>
    obtain ⟨hl', hr', hd⟩ := disjoint_children hnd
    simp only [descendants, List.map_cons, List.sum_cons, List.map_append, List.sum_append,
      hl _ hl', hr _ hr', raw_node]
    simp only [cut, shift, edgeWeight, duration, atChild, SpeciesTree.taxa, mem_union]
    have hx : x ∈ l.taxa → x ∉ r.taxa := fun hmem ↦ disjoint_left.mp hd hmem
    have hy : y ∈ l.taxa → y ∉ r.taxa := fun hmem ↦ disjoint_left.mp hd hmem
    by_cases hxl : x ∈ l.taxa <;> by_cases hxr : x ∈ r.taxa <;>
      by_cases hyl : y ∈ l.taxa <;> by_cases hyr : y ∈ r.taxa <;>
        simp_all [descend_node] <;> ring

private theorem raw_root {n : ℕ} (S : SpeciesPhylogeny n) {l r : SpeciesTree n} {t : ℝ}
    (ht : S.tree = .node l r t) (x y : Fin n) :
    speciesPath S S.mutationRate x y = raw S x y l + raw S x y r := by
  delta speciesPath exclusiveHeight raw SpeciesPhylogeny.heights
  simp only [ht]
  ring

/-- **Telescoping the corrected distances.** For two distinct species $x,y$, the two-lineage
corrected distance is the sum of corrected lengths on exactly the edges separating $x,y$.
The leaf labels must occur once each and the signal at the common ancestor must be positive.

Source: Dasarathy, Nowak and Roch, [arXiv:1404.7055][dasarathy2015metal], Theorem 3. -/
theorem marginalDistance_edge_sum {n : ℕ} (S : SpeciesPhylogeny n)
    (hlab : S.tree.shape.leaves = (univ : Finset (Fin n)).val) {x y : Fin n} (hxy : x ≠ y)
    (hq : 0 < ancestralSignal S x y) :
    marginalDistance S x y =
      ((correctedEdges S).map (fun e ↦ if x ∈ e.1 ↔ y ∈ e.1 then 0 else e.2)).sum := by
  have hall (z : Fin n) : z ∈ S.tree.taxa := (S.tree.mem_taxa_iff_mem_leaves z).2 (by simp [hlab])
  have hnd : S.tree.shape.leaves.Nodup := hlab ▸ univ.nodup
  change _ = ((correctedEdges S).map (cut x y)).sum
  rw [marginalDistance_eq S hxy hq]
  cases ht : S.tree with
  | leaf i =>
    have hx := hall x
    have hy := hall y
    simp only [ht, SpeciesTree.taxa, mem_singleton] at hx hy
    exact (hxy (hx.trans hy.symm)).elim
  | node l r t =>
    rw [ht] at hnd
    obtain ⟨hl, hr, hd⟩ := disjoint_children hnd
    have hx := hall x
    have hy := hall y
    simp only [ht, SpeciesTree.taxa, mem_union] at hx hy
    have hdx : x ∈ l.taxa → x ∉ r.taxa := fun h ↦ disjoint_left.mp hd h
    have hdy : y ∈ l.taxa → y ∉ r.taxa := fun h ↦ disjoint_left.mp hd h
    simp only [correctedEdges, ht, List.map_append, List.sum_append, telescope S hxy _ _ hl,
      telescope S hxy _ _ hr, raw_root S ht, shift, ancestralSignal]
    by_cases hxl : x ∈ l.taxa <;> by_cases hxr : x ∈ r.taxa <;>
      by_cases hyl : y ∈ l.taxa <;> by_cases hyr : y ∈ r.taxa <;> simp_all <;> ring

private def lowerBounds {n : ℕ} (S : SpeciesPhylogeny n) (f b : ℝ) : SpeciesTree n → Prop
  | T@(.leaf i) => f ≤ S.terminalTime i ∧ b ≤ S.mutationRate T.taxa
  | T@(.node l r t) => f ≤ t ∧ b ≤ S.mutationRate T.taxa ∧ lowerBounds S f b l ∧ lowerBounds S f b r

/-- **Lower bounds on physical branches.** Each finite species edge has duration at least
$f$ and mutation rate at least $b$. The infinite root population has rate at least $b$;
its fictitious stored duration is not tested.

Source: Dasarathy, Nowak and Roch, [arXiv:1404.7055][dasarathy2015metal], §2. -/
def boundedBelow {n : ℕ} (S : SpeciesPhylogeny n) (f b : ℝ) : Prop :=
  b ≤ S.mutationRate univ ∧ match S.tree with
    | .leaf _ => True
    | .node l r _ => lowerBounds S f b l ∧ lowerBounds S f b r

private theorem children_valid {n : ℕ} (S : SpeciesPhylogeny n) {f b : ℝ}
    (hf : 0 < f) (hb : 0 < b) (T : SpeciesTree n) (hT : lowerBounds S f b T)
    {q : ℝ} (hq : 0 < q) (hqu : q ≤ 1 / (1 + 8 * b / 3)) :
    (∀ x y, 0 < descend S.mutationRate x y q T) ∧
    ∀ e ∈ descendants S q T, 0 < e.2 ∧
      (1 < e.1.card → 3 / 4 * log (1 + (8 * b / 3) * (1 - exp (-f))) < 2 * e.2) := by
  induction T generalizing q with
  | leaf i =>
    obtain ⟨ht, hμ⟩ := hT
    have hqle : q ≤ 1 := hqu.trans ((div_le_iff₀ (by positivity)).mpr (by linarith))
    constructor
    · exact fun _ _ ↦ hq
    · intro e he
      obtain rfl := List.mem_singleton.mp he
      refine ⟨?_, by simp [SpeciesTree.taxa]⟩
      change 0 < S.terminalTime i * S.mutationRate _ + 3 / 8 * (log 1 - log q)
      have hw := mul_pos (hf.trans_le ht) (hb.trans_le hμ)
      linarith [log_nonpos hq.le hqle, log_one]
  | node l r t hl hr =>
    obtain ⟨ht, hμ, hleft, hright⟩ := hT
    have hscale : 8 * b / 3 ≤ 8 * S.mutationRate (l.taxa ∪ r.taxa) / 3 := by
      change b ≤ S.mutationRate (l.taxa ∪ r.taxa) at hμ
      linarith
    have hpos : 0 < 8 * b / 3 := by positivity
    have hq' := branchSignal_bounds hpos.le hscale (hf.trans_le ht).le hq hqu
    obtain ⟨hld, hle⟩ := hl hleft hq'.1 hq'.2
    obtain ⟨hrd, hre⟩ := hr hright hq'.1 hq'.2
    constructor
    · intro x y
      rw [descend_node]
      split_ifs <;> first | exact hld x y | exact hrd x y | exact hq'.1 | exact hq
    · intro e he
      rcases List.mem_cons.mp he with rfl | hs
      · have hgap := branchSignal_log_gap hpos hscale hf ht hq hqu
        have hlog : 0 < log (1 + (8 * b / 3) * (1 - exp (-f))) := by
          apply log_pos
          have he := exp_lt_one_iff.mpr (neg_lt_zero.mpr hf)
          nlinarith [mul_pos hpos (sub_pos.mpr he)]
        change 0 < t * S.mutationRate _ + 3 / 8 * (log _ - log q) ∧ _
        simp only [edgeWeight, duration, atChild, SpeciesTree.taxa] at *
        exact ⟨by linarith, fun _ ↦ by linarith⟩
      · exact (List.mem_append.mp hs).elim (hle e) (hre e)

/-- **Positivity and edge separation.** Suppose $f,b>0$ bound the finite branch times and
all rates below. The pair signal is positive. Every corrected edge has positive length,
and each nonsingleton child clade has corrected length strictly greater than half of
$\alpha=\tfrac34\log(1+\tfrac83 b(1-e^{-f}))$.

Source: Dasarathy, Nowak and Roch, [arXiv:1404.7055][dasarathy2015metal],
Theorem 3, branchwise gap. -/
theorem correctedEdges_valid {n : ℕ} (S : SpeciesPhylogeny n) {f b : ℝ} (hf : 0 < f)
    (hb : 0 < b) (h : boundedBelow S f b) :
    (∀ x y, 0 < ancestralSignal S x y) ∧ ∀ e ∈ correctedEdges S, 0 < e.2 ∧
      (1 < e.1.card → 3 / 4 * log (1 + (8 * b / 3) * (1 - exp (-f))) < 2 * e.2) := by
  obtain ⟨hroot, h⟩ := h
  have hμ := hb.trans_le hroot
  have hq : 0 < 1 / (1 + 8 * S.mutationRate univ / 3) := by positivity
  have hqu : 1 / (1 + 8 * S.mutationRate univ / 3) ≤ 1 / (1 + 8 * b / 3) :=
    one_div_le_one_div_of_le (by positivity) (by linarith)
  cases ht : S.tree with
  | leaf i => simp [correctedEdges, ancestralSignal, ht]
  | node l r t =>
    rw [ht] at h
    obtain ⟨hl, hr⟩ := h
    obtain ⟨hld, hle⟩ := children_valid S hf hb l hl hq hqu
    obtain ⟨hrd, hre⟩ := children_valid S hf hb r hr hq hqu
    constructor
    · intro x y
      delta ancestralSignal
      rw [ht]
      dsimp only
      split_ifs <;> first | exact hld x y | exact hrd x y | exact hq
    · intro e he
      rw [correctedEdges, ht] at he
      exact (List.mem_append.mp he).elim (hle e) (hre e)

private theorem descendant_clades {n : ℕ} (S : SpeciesPhylogeny n) {T : SpeciesTree n} (q : ℝ)
    {C : Finset (Fin n)} : (∃ w, (C, w) ∈ descendants S q T) ↔ C ∈ T.clusters := by
  induction T generalizing q with
  | leaf i => simp [descendants, SpeciesTree.clusters, SpeciesTree.taxa]
  | node l r t hl hr =>
    simp only [descendants, List.mem_cons, List.mem_append, Prod.mk.injEq, SpeciesTree.clusters,
      SpeciesTree.taxa, mem_insert, mem_union, exists_or, exists_and_left, exists_eq, and_true]
    rw [hl, hr]

private theorem all_clades {n : ℕ} {S : SpeciesPhylogeny n} {C : Finset (Fin n)} :
    C ∈ S.tree.clusters ↔ C = S.tree.taxa ∨ ∃ w, (C, w) ∈ correctedEdges S := by
  cases ht : S.tree with
  | leaf i => simp [correctedEdges, ht, SpeciesTree.taxa, SpeciesTree.clusters]
  | node l r t =>
    simp [correctedEdges, ht, SpeciesTree.clusters, SpeciesTree.taxa, exists_or, descendant_clades]

private theorem clusters_binary {n : ℕ} (T : SpeciesTree n) (hnd : T.shape.leaves.Nodup) :
    MathlibExt.Biology.Phylogenetics.UnrootedTreeCount.IsBinaryHierarchy T.taxa T.clusters := by
  induction T with
  | leaf i => exact Cslib.Bioinformatics.Phylogenetics.Splits.isBinaryHierarchy_singleton i
  | node l r t hl hr =>
    obtain ⟨h₁, h₂, hd⟩ := disjoint_children hnd
    exact Cslib.Bioinformatics.Phylogenetics.Splits.isBinaryHierarchy_combine
      (hl h₁) (hr h₂) hd rfl

private def excess {n : ℕ} (a b c d : Fin n) (e : Finset (Fin n) × ℝ) : ℝ :=
  cut a c e + cut b d e - (cut a b e + cut c d e)

private theorem cut_comparison {n : ℕ} (a b c d : Fin n) (e : Finset (Fin n) × ℝ) (he : 0 ≤ e.2)
    (hside : (a ∈ e.1 ↔ b ∈ e.1) ∨ (c ∈ e.1 ↔ d ∈ e.1)) :
    cut a c e + cut b d e = cut a d e + cut b c e ∧ 0 ≤ excess a b c d e := by
  by_cases h₁ : a ∈ e.1 <;> by_cases h₂ : b ∈ e.1 <;>
    by_cases h₃ : c ∈ e.1 <;> by_cases h₄ : d ∈ e.1 <;> simp_all [excess, cut]

private theorem sum_excess {n : ℕ} (a b c d : Fin n) (L : List (Finset (Fin n) × ℝ)) :
    (L.map (excess a b c d)).sum = (L.map (cut a c)).sum + (L.map (cut b d)).sum -
      ((L.map (cut a b)).sum + (L.map (cut c d)).sum) := by
  induction L with
  | nil => simp
  | cons e L ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    delta excess
    ring

private theorem nested_agree {n : ℕ} {K U : Finset (Fin n)} {a b c d : Fin n}
    (hnest : K ⊆ U ∨ U ⊆ K ∨ Disjoint K U) (ha : a ∈ K) (hb : b ∈ K) (hc : c ∉ K) (hd : d ∉ K) :
    (a ∈ U ↔ b ∈ U) ∨ (c ∈ U ↔ d ∈ U) := by
  rcases hnest with h | h | h
  · exact Or.inl (iff_of_true (h ha) (h hb))
  · exact Or.inr (iff_of_false (fun h' ↦ hc (h h')) (fun h' ↦ hd (h h')))
  · exact Or.inl (iff_of_false (disjoint_left.mp h ha) (disjoint_left.mp h hb))

/-- **Quartet gap for the two-lineage marginal on a species tree.** Suppose $a,b$ lie in
one clade that excludes $c,d$, with $a\ne b$ and $c\ne d$. Both cross sums are equal and
they exceed the within-cherry sum by more than $\frac34\log(1+\frac83b_0(1-e^{-f}))$,
where $b_0>0$ bounds all mutation rates below and $f>0$ bounds finite branch times below.
This applies to balanced and caterpillar restrictions, with no clock assumption.

Source: Dasarathy, Nowak and Roch, [arXiv:1404.7055][dasarathy2015metal], Theorem 3. -/
theorem marginal_quartet_gap {n : ℕ} (S : SpeciesPhylogeny n) {f b₀ : ℝ} (hf : 0 < f)
    (hb₀ : 0 < b₀) (hbd : boundedBelow S f b₀) (hlab : S.tree.shape.leaves = univ.val)
    {a b c d : Fin n} (hab : a ≠ b) (hcd : c ≠ d) {K : Finset (Fin n)} (hK : K ∈ S.tree.clusters)
    (ha : a ∈ K) (hb : b ∈ K) (hc : c ∉ K) (hd : d ∉ K) :
    marginalDistance S a c + marginalDistance S b d =
      marginalDistance S a d + marginalDistance S b c ∧
    marginalDistance S a b + marginalDistance S c d +
      3 / 4 * log (1 + (8 * b₀ / 3) * (1 - exp (-f))) <
      marginalDistance S a c + marginalDistance S b d := by
  obtain ⟨hpos, hlen⟩ := correctedEdges_valid S hf hb₀ hbd
  have hmetric {x y : Fin n} (h : x ≠ y) : marginalDistance S x y =
      ((correctedEdges S).map (cut x y)).sum := marginalDistance_edge_sum S hlab h (hpos x y)
  have hroot : c ∈ S.tree.taxa := (S.tree.mem_taxa_iff_mem_leaves c).2 (by simp [hlab])
  obtain ⟨w, hw⟩ := ((all_clades (S := S) (C := K)).mp hK).resolve_left (fun h ↦ hc (h ▸ hroot))
  have hlarge := (hlen (K, w) hw).2 (one_lt_card.mpr ⟨a, ha, b, hb, hab⟩)
  have hnd : S.tree.shape.leaves.Nodup := hlab ▸ univ.nodup
  have hlam := (clusters_binary S.tree hnd).2.2.2.1
  have hcon (e : Finset (Fin n) × ℝ) (he : e ∈ correctedEdges S) :=
    cut_comparison a b c d e (hlen e he).1.le (nested_agree (hlam K hK e.1
      ((all_clades (S := S) (C := e.1)).mpr (Or.inr ⟨e.2, he⟩))) ha hb hc hd)
  rw [hmetric hab, hmetric hcd, hmetric (show a ≠ c from fun h ↦ hc (h ▸ ha)),
    hmetric (show a ≠ d from fun h ↦ hd (h ▸ ha)), hmetric (show b ≠ c from fun h ↦ hc (h ▸ hb)),
    hmetric (show b ≠ d from fun h ↦ hd (h ▸ hb))]
  constructor
  · rw [← List.sum_map_add, ← List.sum_map_add]
    exact congrArg List.sum (List.map_congr_left fun e he ↦ (hcon e he).1)
  · have hnonneg : ∀ s ∈ (correctedEdges S).map (excess a b c d), 0 ≤ s := by
      intro s hs
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hs
      exact (hcon e he).2
    have htotal := List.single_le_sum hnonneg _ (List.mem_map.mpr ⟨(K, w), hw, rfl⟩)
    have hmark : excess a b c d (K, w) = w + w := by simp [excess, cut, ha, hb, hc, hd]
    rw [hmark, sum_excess] at htotal
    change _ < 2 * w at hlarge
    linarith

/-- **The observed quartet test on a species clade.** With the same parameter bounds as the
population quartet gap, if every observed entry differs from its two-lineage distance by less
than $\alpha/4$, the strict minimum of the three four-point sums selects the true split.
No equality between the two noisy cross sums is assumed.

Source: Dasarathy, Nowak and Roch, [arXiv:1404.7055][dasarathy2015metal], Theorem 4. -/
theorem noisy_species_quartet {n : ℕ} (S : SpeciesPhylogeny n) {f b₀ : ℝ} (hf : 0 < f)
    (hb₀ : 0 < b₀) (hbd : boundedBelow S f b₀) (hlab : S.tree.shape.leaves = univ.val)
    {a b c d : Fin n} (hab : a ≠ b) (hcd : c ≠ d) {K : Finset (Fin n)} (hK : K ∈ S.tree.clusters)
    (ha : a ∈ K) (hb : b ∈ K) (hc : c ∉ K) (hd : d ∉ K) (p : Fin n → Fin n → ℝ)
    (herr : ∀ x y, |p x y - marginalDistance S x y| <
      (3 / 4 * log (1 + (8 * b₀ / 3) * (1 - exp (-f)))) / 4) :
    p a b + p c d < min (p a c + p b d) (p a d + p b c) := by
  obtain ⟨hcross, hgap⟩ := marginal_quartet_gap S hf hb₀ hbd hlab hab hcd hK ha hb hc hd
  have h₁ := (abs_lt.mp (herr a b)).2
  have h₂ := (abs_lt.mp (herr c d)).2
  apply lt_min
  · linarith [(abs_lt.mp (herr a c)).1, (abs_lt.mp (herr b d)).1]
  · linarith [(abs_lt.mp (herr a d)).1, (abs_lt.mp (herr b c)).1]

end Domains.Biology.Phylogenetics.MetalEdgeLengths
