/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.HamiltonianCircuitPlanarRegular.Internal.HittingSet
public import CSLibExt.Complexity.NPComplete.HamiltonianCircuitPlanarRegular.Internal.LabelGraph
public import CSLibExt.Complexity.NPComplete.HamiltonianCircuitPlanarRegular.Internal.Thicken
public import CSLibExt.Complexity.NPComplete.HamiltonianCircuitPlanarRegularDefs
import CSLibExt.Complexity.NPComplete.HamiltonianCircuitPlanarRegular.Internal.MatrixGraph.Connected
import CSLibExt.Complexity.NPComplete.HamiltonianCircuitPlanarRegular.Internal.MatrixGraph.Layout
import CSLibExt.Complexity.NPComplete.HamiltonianCircuitPlanarRegular.Internal.TwoFactor
import MathlibExt.Combinatorics.Graph.FiveColorDrawing

/-!
# Planar regular graphs from instances of exact hitting set

For a list of sets `L`, the graph of the matrix `hit L` is planar, and it is Hamiltonian if and only
if some set contains exactly one element of every set of `L`. This module applies the construction
of `Thicken` to it. For `k = 4` and `k = 5`, the instance `thickOf k L` is planar and regular of
degree `k` (`wellFormed_thickOf`), it is feasible under the same condition (`feasible_thickOf_iff`),
and it can be written in polynomial time (`rawThickOf`).
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.HamiltonianCircuitPlanarRegular.Internal

open Cslib.Complexity.PolynomialEncoding
open MatrixGraph (Vtx IsVtx verts)
open ExactHittingSet (ExactHittingSetFeasible)
open HamiltonianCycleUndirected (HamiltonianCycleUndirectedInstance Graph
  HamiltonianCycleUndirectedFeasible)

variable {k : ℕ}

/- The two colour classes of the graph of a matrix. -/
abbrev shade (v : Vtx) : Bool := MatrixGraph.color v.2.2

theorem isTable (L : List (List ℕ)) :
    IsTable (IsVtx L.length (L.flatten.length + 1)) (table L) shade where
  symm := MatrixGraph.nbrs_symm hit_lt
  color := MatrixGraph.color_of_mem_nbrs
  nodup := MatrixGraph.nodup_nbrs _ _ _
  two_or_three := by
    rintro ⟨i, j, t⟩ ⟨-, -, hy, -⟩
    dsimp only at hy
    cases t <;> simp only [table, MatrixGraph.nbrs] <;> (try split_ifs) <;> first
      | exact .inl ⟨_, _, rfl⟩
      | exact .inr ⟨_, _, _, rfl, by simp_all, by simp_all, by simp_all⟩

/- The labels of the new graph for a list of old vertices. -/
def labels (k : ℕ) (N : Vtx → List Vtx) (l : List Vtx) : List (Vtx × Vtx × ℕ) :=
  (l.map fun v => (v, v, 0)) ++ l.flatMap fun x => (N x).flatMap fun y =>
    if shade x = false ∧ forced N x y = true then
      (List.range (size k (isFirst N x y) (isFirst N y x))).map fun i => (x, y, i + 1) else []

private theorem mem_labels {S : Vtx → Prop} {N : Vtx → List Vtx} (h : IsTable S N shade)
    {l : List Vtx} (hl : ∀ v, v ∈ l ↔ S v) (x : Vtx × Vtx × ℕ) :
    x ∈ labels k N l ↔ x ∈ Set.range (h.label k) := by
  simp only [labels, List.mem_append, List.mem_map, List.mem_flatMap, List.mem_ite_nil_right,
    List.mem_range, hl]
  constructor
  · rintro (⟨v, hv, rfl⟩ | ⟨u, hu, v, hv, ⟨hc, hf⟩, i, hi, rfl⟩)
    · exact ⟨.inl ⟨v, hv⟩, rfl⟩
    · exact ⟨.inr ⟨⟨(u, v), hu, hc, hv, hf⟩, i, hi⟩, rfl⟩
  · rintro ⟨v | ⟨e, i⟩, rfl⟩
    · exact .inl ⟨v.1, v.2, rfl⟩
    · exact .inr ⟨_, e.2.1, _, e.2.2.2.1, ⟨e.2.2.1, e.2.2.2.2⟩, i, i.2, rfl⟩

private theorem nodup_labels {N : Vtx → List Vtx} (hN : ∀ u, (N u).Nodup) {l : List Vtx}
    (hl : l.Nodup) : (labels k N l).Nodup := by
  refine List.nodup_append.mpr ⟨hl.map fun u v h => (Prod.mk.inj h).1, ?_, ?_⟩
  · refine List.nodup_flatMap.mpr ⟨fun x _ => List.nodup_flatMap.mpr ⟨fun y _ => ?_,
      (hN x).imp fun hab z hz hz' => hab ?_⟩, hl.imp fun hab z hz hz' => hab ?_⟩
    · split_ifs
      · exact List.nodup_range.map fun a b h => by simpa using h
      · exact List.nodup_nil
    · simp only [List.mem_ite_nil_right, List.mem_map] at hz hz'
      obtain ⟨-, _, -, rfl⟩ := hz
      obtain ⟨-, _, -, h⟩ := hz'
      exact (Prod.mk.inj (Prod.mk.inj h).2).1.symm
    · simp only [List.mem_flatMap, List.mem_ite_nil_right, List.mem_map] at hz hz'
      obtain ⟨_, -, -, _, -, rfl⟩ := hz
      obtain ⟨_, -, -, _, -, h⟩ := hz'
      exact (Prod.mk.inj h).1.symm
  · intro a ha b hb hab
    subst hab
    simp only [List.mem_map, List.mem_flatMap, List.mem_ite_nil_right] at ha hb
    obtain ⟨_, -, rfl⟩ := ha
    obtain ⟨_, -, _, -, -, _, -, h⟩ := hb
    simp at h

/- The instance of HAMILTONIAN CIRCUIT for a list of sets. -/
def thickOf (k : ℕ) (L : List (List ℕ)) : HamiltonianCycleUndirectedInstance :=
  LabelGraph.ofLabels (labels k (table L) (verts L.length (L.flatten.length + 1))) fun x y =>
    decide (y ∈ thickNbrs k (table L) shade x)

section Correct

variable (hk : k = 4 ∨ k = 5) (L : List (List ℕ))

private noncomputable def thickIso : Graph (thickOf k L) ≃g (isTable L).thick k :=
  LabelGraph.iso (nodup_labels (isTable L).nodup (MatrixGraph.nodup_verts _ _))
    ((isTable L).label_injective k) (mem_labels _ MatrixGraph.mem_verts) fun x y => by
      rw [decide_eq_true_iff, (isTable L).mem_thickNbrs_label hk]
      exact ⟨fun h => ⟨y, rfl, h⟩, fun ⟨z, hz, h⟩ => (isTable L).label_injective k hz ▸ h⟩

include hk

private theorem three_le : 3 ≤ (thickOf k L).1 := by
  let e := thickIso hk L
  have : Fintype {v : Vtx // IsVtx L.length (L.flatten.length + 1) v} := Fintype.ofFinite _
  have := (MatrixGraph.three_le_card_vtx (m := L.length) (Nat.succ_pos L.flatten.length)).trans
    (Fintype.card_le_of_injective _ (e.symm.injective.comp Sum.inl_injective))
  rwa [Fintype.card_fin] at this

theorem wellFormed_thickOf : WellFormed k (thickOf k L) := by
  classical
  let e := thickIso hk L
  refine ⟨LabelGraph.wellFormed_ofLabels (Nat.zero_lt_of_lt (three_le hk L)), ?_, fun v => ?_⟩
  · obtain ⟨r, hr⟩ := MatrixGraph.graph_orders (hB := hit_lt (L := L))
    exact FiveColor.planar_of_injective_hom ((isTable L).thick_isPlanar hk hr) e.toHom e.injective
  · rw [← SimpleGraph.ncard_neighborSet, ← Nat.card_coe_set_eq, Nat.card_congr (e.mapNeighborSet v),
      Nat.card_coe_set_eq]
    exact (isTable L).thick_ncard hk _

theorem feasible_thickOf_iff {r : ℕ} (hw : ExactHittingSet.WellFormed (r, L)) :
    HamiltonianCycleUndirectedFeasible (thickOf k L) ↔ ExactHittingSetFeasible (r, L) := by
  classical
  let e := thickIso hk L
  have : Fintype {v : Vtx // IsVtx L.length (L.flatten.length + 1) v} := Fintype.ofFinite _
  let _ := Fintype.ofEquiv _ e.toEquiv
  have h3 := MatrixGraph.three_le_card_vtx (m := L.length) (Nat.succ_pos L.flatten.length)
  rw [feasible_iff hw, ← MatrixGraph.graph_isHamiltonian_iff (hB := hit_lt) (Nat.succ_pos _)]
  have := ((isHamiltonian_iff_of_iso e).trans ((isTable L).thick_isHamiltonian_iff hk h3))
  exact ⟨fun h => this.mp h.2, fun h => ⟨three_le hk L, this.mpr h⟩⟩

end Correct

/-! ### Polynomial time -/

section Poly

variable {α : Type} [BitstringEncoding α]

@[local fun_prop]
private theorem rawShade {u : α → Vtx} (hu : PolyRaw u) : PolyRaw fun a => shade (u a) :=
  MatrixGraph.rawKind (g := fun _ t => MatrixGraph.color t) (fun _ => .const _) (by fun_prop)

@[local fun_prop]
private theorem rawRange {f g : α → Bool} (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw fun a => List.range (size k (f a) (g a)) := by
  simp only [size, apply_ite List.range]
  fun_prop

theorem rawThickOf : PolyRaw (thickOf k) := by
  have hV : PolyRaw fun L : List (List ℕ) => verts L.length (L.flatten.length + 1) :=
    MatrixGraph.rawVerts .id .flatten
  refine LabelGraph.polyRaw_ofLabels ?_ ?_
  · unfold labels forced isFirst
    fun_prop
  · unfold thickNbrs link kept forced isFirst inner left right edges
    fun_prop

end Poly

end MetaMathlibExt.Complexity.NPComplete.HamiltonianCircuitPlanarRegular.Internal
