/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Phylogenetics.MultilocusSignalBounds
import all Domains.Biology.Phylogenetics.CoalescentPairPaths
import all Domains.Biology.Phylogenetics.MetalEdgeLengths

/-!
**Dated species-tree geometry.** For contemporaneous taxa the distance between leaves is
twice their common root-to-tip length minus twice the length shared by their root paths.
A clade containing two taxa but not a third contributes at least one full internal branch
to the shared path of the first pair. This yields an exact identification of displayed
triplets and a separation of at least twice the shortest finite duration.

Source: G. Dasarathy, R. Nowak and S. Roch, *Data requirement for phylogenetic inference from
multiple loci: a new distance method*, [arXiv:1404.7055][dasarathy2015metal],
§2 and Theorem 1.
-/

public noncomputable section

open Finset
open Domains.Biology.Phylogenetics.StochasticFarris (SpeciesPhylogeny)
open Domains.Biology.Phylogenetics.MetalEdgeLengths
open Domains.Biology.Phylogenetics.CoalescentPairPaths
open MathlibExt.Biology.PopulationGenetics.MultispeciesCoalescent (SpeciesTree)
open Cslib.Bioinformatics.Phylogenetics.Splits (DisplaysTriplet IsUltrametric)

namespace Domains.Biology.Phylogenetics.ClockSpeciesGeometry

private abbrev Edge (n : ℕ) := Finset (Fin n) × ℝ

private def child {n : ℕ} (S : SpeciesPhylogeny n) : SpeciesTree n → List (Edge n)
  | .leaf i => [({i}, S.terminalTime i)]
  | .node l r t => (l.taxa ∪ r.taxa, t) :: (child S l ++ child S r)

private def edges {n : ℕ} (S : SpeciesPhylogeny n) : List (Edge n) := match S.tree with
  | .leaf _ => []
  | .node l r _ => child S l ++ child S r

private theorem member {n : ℕ} (S : SpeciesPhylogeny n) {T : SpeciesTree n} {K : Finset (Fin n)} :
    K ∈ T.clusters ↔ ∃ w, (K, w) ∈ child S T := by
  induction T with
  | leaf i => simp [child, SpeciesTree.clusters]
  | node l r t hl hr => simp [child, SpeciesTree.clusters, hl, hr, exists_or]

private theorem clade {n : ℕ} {S : SpeciesPhylogeny n} {K : Finset (Fin n)} :
    K ∈ S.tree.clusters ↔ K = S.tree.taxa ∨ ∃ w, (K, w) ∈ edges S := by
  cases ht : S.tree with
  | leaf i => simp [edges, ht, SpeciesTree.clusters, SpeciesTree.taxa]
  | node l r t =>
    simp [edges, ht, SpeciesTree.clusters, SpeciesTree.taxa, exists_or, member S (T := l),
      member S (T := r)]

private theorem child_bound {n : ℕ} (S : SpeciesPhylogeny n) {f : ℝ} (T : SpeciesTree n)
    (h : lowerBounds S f 0 T) : ∀ e ∈ child S T, f ≤ e.2 := by
  induction T with
  | leaf i => intro e he; exact List.mem_singleton.mp he ▸ h.1
  | node l r t hl hr =>
    intro e he
    rcases List.mem_cons.mp he with rfl | he
    · exact h.1
    · exact (List.mem_append.mp he).elim (hl h.2.2.1 e) (hr h.2.2.2 e)

private theorem edge_bound {n : ℕ} (S : SpeciesPhylogeny n) {f : ℝ} (h : boundedBelow S f 0) :
    ∀ e ∈ edges S, f ≤ e.2 := by
  obtain ⟨_, h⟩ := h
  cases ht : S.tree with
  | leaf i => simp [edges, ht]
  | node l r t =>
    rw [ht] at h
    intro e he
    rw [edges, ht] at he
    exact (List.mem_append.mp he).elim (child_bound S l h.1 e) (child_bound S r h.2 e)

private def single {n : ℕ} (x : Fin n) (r : Finset (Fin n) → ℝ) (e : Edge n) : ℝ :=
  if x ∈ e.1 then e.2 * r e.1 else 0

private theorem height_child {n : ℕ} (S : SpeciesPhylogeny n) (x : Fin n) (r : Finset (Fin n) → ℝ)
    (T : SpeciesTree n) : SpeciesPhylogeny.heights.through {S with mutationRate := r} x T =
      ((child S T).map (single x r)).sum := by
  induction T with
  | leaf i => exact (through_leaf _ i x).trans (by simp [child, single, eq_comm])
  | node l R t hl hr =>
    exact (through_node _ x l R t).trans (by simp [child, single, hl, hr, add_assoc])

private theorem height_eq {n : ℕ} (S : SpeciesPhylogeny n) (x : Fin n) (r : Finset (Fin n) → ℝ) :
    ({S with mutationRate := r} : SpeciesPhylogeny n).heights x =
      ((edges S).map (single x r)).sum := by
  delta SpeciesPhylogeny.heights
  cases ht : S.tree with
  | leaf i => simp [edges, ht]
  | node l R t =>
    have he (T : SpeciesTree n) := height_child S x r T
    rw [ht] at he
    simp [edges, ht, he]

private def both {n : ℕ} (x y : Fin n) (e : Edge n) : ℝ := if x ∈ e.1 ∧ y ∈ e.1 then e.2 else 0

private def shared {n : ℕ} (S : SpeciesPhylogeny n) (x y : Fin n) := ((edges S).map (both x y)).sum

private theorem path_eq {n : ℕ} (S : SpeciesPhylogeny n) (x y : Fin n) :
    speciesPath S (fun _ ↦ 1) x y =
      ({S with mutationRate := fun _ ↦ 1} : SpeciesPhylogeny n).heights x +
      ({S with mutationRate := fun _ ↦ 1} : SpeciesPhylogeny n).heights y - 2 * shared S x y := by
  delta speciesPath exclusiveHeight shared
  simp only [height_eq]
  induction edges S with
  | nil => simp
  | cons e es ih =>
    simp only [List.map_cons, List.sum_cons]
    by_cases hx : x ∈ e.1 <;> by_cases hy : y ∈ e.1 <;> simp [single, both, hx, hy] <;> linarith

private theorem split_diff {n : ℕ} (S : SpeciesPhylogeny n) (hlab : S.tree.shape.leaves = univ.val)
    {f : ℝ} (hf : 0 < f) (hb : boundedBelow S f 0) {x y z : Fin n}
    (h : DisplaysTriplet S.tree.clusters ⟨x, y, z⟩) :
    shared S x z = shared S y z ∧ shared S x z + f ≤ shared S x y := by
  obtain ⟨K, hK, hx, hy, hz⟩ := h
  have hall := (S.tree.mem_taxa_iff_mem_leaves z).mpr (hlab ▸ mem_univ z)
  obtain ⟨w, hw⟩ := ((clade (S := S) (K := K)).mp hK).resolve_left (fun e ↦ hz (e ▸ hall))
  have hlam := (clusters_binary S.tree (hlab ▸ univ.nodup)).2.2.2.1
  have hdiff (e : Edge n) (he : e ∈ edges S) : both x z e = both y z e ∧
      0 ≤ both x y e - both x z e := by
    have hnonneg := hf.le.trans (edge_bound S hb e he)
    rcases hlam K hK e.1 ((clade (S := S) (K := e.1)).mpr (Or.inr ⟨e.2, he⟩)) with hsub | hsub | hd
    · simp [both, hsub hx, hsub hy]; split_ifs <;> linarith
    · have hze : z ∉ e.1 := fun hze ↦ hz (hsub hze)
      simp [both, hze]; split_ifs <;> linarith
    · simp [both, disjoint_left.mp hd hx, disjoint_left.mp hd hy]
  have hsum := List.single_le_sum (l := (edges S).map (fun e ↦ both x y e - both x z e))
    (fun v hv ↦ (List.mem_map.mp hv).elim fun e he ↦ he.2 ▸ (hdiff e he.1).2) _
    (List.mem_map.mpr ⟨(K, w), hw, rfl⟩)
  change x ∈ K at hx
  change y ∈ K at hy
  change z ∉ K at hz
  have hval : both x y (K, w) - both x z (K, w) = w := by simp [both, hx, hy, hz]
  have hsub (L : List (Edge n)) : (L.map (fun e ↦ both x y e - both x z e)).sum =
      (L.map (both x y)).sum - (L.map (both x z)).sum := by
    induction L with
    | nil => simp
    | cons e es ih => simp only [List.map_cons, List.sum_cons, ih]; ring
  rw [hval, hsub] at hsum
  exact ⟨congrArg List.sum (List.map_congr_left fun e he ↦ (hdiff e he).1),
    by delta shared; linarith [edge_bound S hb (K, w) hw]⟩

/-- **Equal coalescent heights of the sampled tips.** With unit rate on finite populations,
the height $h_x=\sum_{e:x\in C_e}\tau_e$ is constant across all taxa. This timing condition
on contemporaneous samples is distinct from constancy of the mutation rates.

Source: Dasarathy, Nowak and Roch, [arXiv:1404.7055][dasarathy2015metal], §2. -/
def Contemporaneous {n : ℕ} (S : SpeciesPhylogeny n) : Prop :=
  ∀ x y, ({S with mutationRate := fun _ ↦ 1} : SpeciesPhylogeny n).heights x =
    ({S with mutationRate := fun _ ↦ 1} : SpeciesPhylogeny n).heights y

private abbrev path {n : ℕ} (S : SpeciesPhylogeny n) := speciesPath S (fun _ ↦ 1)

private theorem path_self {n : ℕ} (S : SpeciesPhylogeny n) (x : Fin n) : path S x x = 0 := by
  change speciesPath S _ x x = _
  rw [path_eq, height_eq]
  have he (e : Edge n) : single x (fun _ ↦ 1) e = both x x e := by simp [single, both]
  rw [funext he]
  delta shared
  ring

private theorem path_symm {n : ℕ} (S : SpeciesPhylogeny n) (x y : Fin n) :
    path S x y = path S y x :=
  add_comm _ _

private theorem lt_displays {n : ℕ} (S : SpeciesPhylogeny n) (hclock : Contemporaneous S)
    {f : ℝ} (hf : 0 < f) (hb : boundedBelow S f 0) {x y z : Fin n}
    (hlt : path S x y < path S x z) : DisplaysTriplet S.tree.clusters ⟨x, y, z⟩ := by
  by_contra hno
  have he (e : Edge n) (he : e ∈ edges S) : both x y e ≤ both x z e := by
    have hK := (clade (S := S) (K := e.1)).mpr (Or.inr ⟨e.2, he⟩)
    have hs : x ∈ e.1 → y ∈ e.1 → z ∈ e.1 := fun hx hy ↦ by
      by_contra hz
      exact hno ⟨e.1, hK, hx, hy, hz⟩
    by_cases hx : x ∈ e.1 <;> by_cases hy : y ∈ e.1 <;> by_cases hz : z ∈ e.1 <;>
      simp_all [both, (hf.le.trans (edge_bound S hb _ he))]
  have hsum (L : List (Edge n)) (hL : ∀ e ∈ L, e ∈ edges S) :
      (L.map (both x y)).sum ≤ (L.map (both x z)).sum := by
    induction L with
    | nil => rfl
    | cons e es ih =>
      exact add_le_add (he e (hL e List.mem_cons_self))
        (ih (fun v hv ↦ hL v (List.mem_cons_of_mem _ hv)))
  change speciesPath S _ x y < speciesPath S _ x z at hlt
  rw [path_eq, path_eq, hclock y z] at hlt
  exact (not_lt_of_ge (hsum (edges S) (fun _ he ↦ he))) (by delta shared at hlt; linarith)

/-- **Displayed triple distances in coalescent units.** For contemporaneous taxa, a clade
containing $x,y$ but not $z$ gives $\tau_{xz}=\tau_{yz}$ and $\tau_{xy}+2f\le\tau_{xz}$,
where all finite branches have length at least $f>0$. Conversely $\tau_{xy}<\tau_{xz}$
requires such a clade.

Source: Dasarathy, Nowak and Roch, [arXiv:1404.7055][dasarathy2015metal], Theorem 1. -/
theorem clock_species_triplet {n : ℕ} (S : SpeciesPhylogeny n)
    (hlab : S.tree.shape.leaves = univ.val)
    (hclock : Contemporaneous S) {f : ℝ} (hf : 0 < f) (hb : boundedBelow S f 0) (x y z : Fin n) :
    (DisplaysTriplet S.tree.clusters ⟨x, y, z⟩ →
      speciesPath S (fun _ ↦ 1) x z = speciesPath S (fun _ ↦ 1) y z ∧
      speciesPath S (fun _ ↦ 1) x y + 2 * f ≤ speciesPath S (fun _ ↦ 1) x z) ∧
      (speciesPath S (fun _ ↦ 1) x y < speciesPath S (fun _ ↦ 1) x z →
        DisplaysTriplet S.tree.clusters ⟨x, y, z⟩) := by
  refine ⟨fun ht ↦ ?_, lt_displays S hclock hf hb⟩
  obtain ⟨he, hgap⟩ := split_diff S hlab hf hb ht
  simp only [path_eq, hclock x z, hclock y z]
  exact ⟨by linarith, by linarith⟩

/-- **Ultrametricity of the physical species paths.** The total coalescent distances of
contemporaneous tips on a binary species tree with positive finite durations satisfy the
three-point inequality. Distinct species have strictly positive separation.

Source: Dasarathy, Nowak and Roch, [arXiv:1404.7055][dasarathy2015metal], Theorem 1. -/
theorem clock_species_ultrametric {n : ℕ} (S : SpeciesPhylogeny n)
    (hlab : S.tree.shape.leaves = univ.val) (hclock : Contemporaneous S) {f : ℝ} (hf : 0 < f)
    (hb : boundedBelow S f 0) : IsUltrametric (speciesPath S (fun _ ↦ 1)) := by
  have htr := clock_species_triplet S hlab hclock hf hb
  refine ⟨path_symm S, path_self S, fun x y hxy ↦ ?_, fun x y z ↦ ?_⟩
  · have hnd := clusters_binary S.tree (hlab ▸ univ.nodup)
    have hx := (S.tree.mem_taxa_iff_mem_leaves x).mpr (hlab ▸ mem_univ x)
    have hs := ((htr x x y).1 ⟨{x}, hnd.2.2.1 x hx, mem_singleton_self _, mem_singleton_self _,
      fun hy ↦ hxy (mem_singleton.mp hy).symm⟩).2
    rw [show speciesPath S (fun _ ↦ 1) x x = 0 from path_self S x] at hs
    exact lt_of_lt_of_le (by linarith : 0 < 0 + 2 * f) hs
  · by_cases he : path S x z ≤ path S x y
    · exact he.trans (le_max_left _ _)
    · have htr' := (htr x y z).1 ((htr x y z).2 (lt_of_not_ge he))
      exact htr'.1.le.trans (le_max_right _ _)

private theorem triple_resolved {n : ℕ} (T : SpeciesTree n) (hnd : T.shape.leaves.Nodup)
    {x y z : Fin n} (hab : x ≠ y)
    (hx : x ∈ T.taxa) (hy : y ∈ T.taxa) (hz : z ∈ T.taxa) :
    DisplaysTriplet T.clusters ⟨x, y, z⟩ ∨ DisplaysTriplet T.clusters ⟨x, z, y⟩ ∨
      DisplaysTriplet T.clusters ⟨y, z, x⟩ := by
  induction T with
  | leaf i => exact (hab ((mem_singleton.mp hx).trans (mem_singleton.mp hy).symm)).elim
  | node l r t hl hr =>
    obtain ⟨hl', hr', hd⟩ := disjoint_children hnd
    have hLift {C D : Finset (Finset (Fin n))} {a b c : Fin n} (h : C ⊆ D)
        (h' : DisplaysTriplet C ⟨a, b, c⟩) : DisplaysTriplet D ⟨a, b, c⟩ := by
      obtain ⟨U, hU, h₁, h₂, h₃⟩ := h'
      exact ⟨U, h hU, h₁, h₂, h₃⟩
    have hleft : l.clusters ⊆ (l.node r t).clusters := fun _ h ↦
      mem_insert_of_mem (mem_union_left _ h)
    have hright : r.clusters ⊆ (l.node r t).clusters := fun _ h ↦
      mem_insert_of_mem (mem_union_right _ h)
    have hchL {a b c : Fin n} (ha : a ∈ l.taxa) (hb : b ∈ l.taxa) (hc : c ∈ r.taxa) :
        DisplaysTriplet (l.node r t).clusters ⟨a, b, c⟩ :=
      ⟨l.taxa, hleft (SpeciesTree.taxa_mem_clusters _), ha, hb, disjoint_right.mp hd hc⟩
    have hchR {a b c : Fin n} (ha : a ∈ r.taxa) (hb : b ∈ r.taxa) (hc : c ∈ l.taxa) :
        DisplaysTriplet (l.node r t).clusters ⟨a, b, c⟩ :=
      ⟨r.taxa, hright (SpeciesTree.taxa_mem_clusters _), ha, hb, disjoint_left.mp hd hc⟩
    rcases mem_union.mp hx with hx | hx <;> rcases mem_union.mp hy with hy | hy <;>
      rcases mem_union.mp hz with hz | hz
    · exact (hl hl' hx hy hz).imp (hLift hleft) (Or.imp (hLift hleft) (hLift hleft))
    · exact Or.inl (hchL hx hy hz)
    · exact Or.inr (Or.inl (hchL hx hz hy))
    · exact Or.inr (Or.inr (hchR hy hz hx))
    · exact Or.inr (Or.inr (hchL hy hz hx))
    · exact Or.inr (Or.inl (hchR hx hz hy))
    · exact Or.inl (hchR hx hy hz)
    · exact (hr hr' hx hy hz).imp (hLift hright) (Or.imp (hLift hright) (hLift hright))

end Domains.Biology.Phylogenetics.ClockSpeciesGeometry
