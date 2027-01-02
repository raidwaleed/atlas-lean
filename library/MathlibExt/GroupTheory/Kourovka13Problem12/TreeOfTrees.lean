/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GroupTheory.Kourovka13Problem12.Side

/-!
# A tree of trees is a tree
-/

@[expose] public section

namespace MathlibExt.GroupTheory.Kourovka13Problem12Wanted.Internal

open SimpleGraph

variable {Y Z : Type*} {B : SimpleGraph Y} {F : SimpleGraph Z} {π : Z → Y} {a : B.Dart → Z}

/- The ends of an edge are separated in its complement when some set of vertices contains
exactly one of them and is closed under all other edges. -/
theorem isBridge_of_cut {V : Type*} {K : SimpleGraph V} {u v : V} (A : Set V) (hu : u ∉ A)
    (hv : v ∈ A) (h : ∀ x y, K.Adj x y → s(x, y) ≠ s(u, v) → (x ∈ A → y ∈ A)) :
    K.IsBridge s(u, v) := by
  rw [isBridge_iff]
  intro hr
  obtain ⟨p⟩ := hr.symm
  have key {x y : V} (p : (K.deleteEdges {s(u, v)}).Walk x y) (hx : x ∈ A) : y ∈ A := by
    induction p with
    | nil => exact hx
    | cons hxy _ ih =>
      rw [deleteEdges_adj] at hxy
      exact ih (h _ _ hxy.1 hxy.2 hx)
  exact hu (key p hv)

/- A forest over the vertices of a tree with one tree in each fibre, and an attaching vertex for
every oriented edge of the base. -/
structure TreeOfTrees (B : SimpleGraph Y) (F : SimpleGraph Z) (π : Z → Y) (a : B.Dart → Z) :
    Prop where
  base : B.IsTree
  fibre : ∀ z z', F.Adj z z' → π z = π z'
  attach : ∀ d, π (a d) = d.fst
  acyclic : F.IsAcyclic
  connected : ∀ z z', π z = π z' → F.Reachable z z'
  surj : Function.Surjective π

namespace TreeOfTrees

variable (h : TreeOfTrees B F π a)

include h in
/- The attaching vertex of the reversed edge lies over the end of the edge. -/
private theorem attach_symm (d : B.Dart) : π (a d.symm) = d.snd := h.attach d.symm

/- The edges in the fibres together with one edge for every edge of the base. -/
def total : SimpleGraph Z where
  Adj z z' := F.Adj z z' ∨ ∃ d : B.Dart, a d = z ∧ a d.symm = z'
  symm := ⟨by
    rintro z z' (hz | ⟨d, rfl, rfl⟩)
    · exact Or.inl hz.symm
    · exact Or.inr ⟨d.symm, rfl, by rw [Dart.symm_symm]⟩⟩
  loopless := ⟨by
    rintro z (hz | ⟨d, hd, hd'⟩)
    · exact hz.ne rfl
    · refine d.adj.ne ?_
      rw [← h.attach d, ← h.attach_symm d, hd, hd']⟩

/- Adjacency in the total graph. -/
theorem total_adj {z z' : Z} :
    h.total.Adj z z' ↔ F.Adj z z' ∨ ∃ d : B.Dart, a d = z ∧ a d.symm = z' := Iff.rfl

/- Vertices over the ends of a walk in the base are joined in the total graph. -/
private theorem reach_total (y y' : Y) (p : B.Walk y y') :
    ∀ z z', π z = y → π z' = y' → h.total.Reachable z z' := by
  have mono {z z' : Z} (hz : F.Reachable z z') : h.total.Reachable z z' :=
    hz.mono fun _ _ hzz => Or.inl hzz
  induction p with
  | nil => exact fun z z' hz hz' => mono (h.connected _ _ (hz.trans hz'.symm))
  | @cons y c y' hy p ih =>
    intro z z' hz hz'
    let d : B.Dart := ⟨(y, c), hy⟩
    have h₁ : h.total.Reachable z (a d) := mono (h.connected _ _ (hz.trans (h.attach d).symm))
    have h₂ : h.total.Adj (a d) (a d.symm) := Or.inr ⟨d, rfl, rfl⟩
    exact (h₁.trans h₂.reachable).trans (ih _ _ (h.attach_symm d) hz')

/- The total graph is a tree. -/
theorem total_isTree : h.total.IsTree := by
  have hne : Nonempty Z := by
    obtain ⟨y⟩ := h.base.connected.nonempty
    obtain ⟨z, -⟩ := h.surj y
    exact ⟨z⟩
  refine ⟨(connected_iff _).mpr ⟨fun z z' => ?_, hne⟩, ?_⟩
  · obtain ⟨p⟩ := h.base.connected (π z) (π z')
    exact h.reach_total _ _ p z z' rfl rfl
  rw [isAcyclic_iff_forall_adj_isBridge]
  rintro u v (huv | ⟨d, rfl, rfl⟩)
  · -- an edge in a fibre
    let y := π u
    let C := side F u v
    have hvy : π v = y := (h.fibre _ _ huv).symm
    let A : Set Z := {z | (π z = y ∧ z ∈ C) ∨
      ∃ d : B.Dart, d.fst = y ∧ π z ∈ side B d.fst d.snd ∧ a d ∈ C}
    have hC : u ∉ C := fun hu =>
      isBridge_iff.mp (isAcyclic_iff_forall_adj_isBridge.mp h.acyclic huv) (Reachable.symm hu)
    have hfst (d : B.Dart) (hd : d.fst = y) (w : Y) (hw : w = y) : w ∉ side B d.fst d.snd := by
      rw [hw, ← hd]
      exact notMem_side h.base d.adj
    refine isBridge_of_cut A ?_ (Or.inl ⟨hvy, mem_side _ _⟩) ?_
    · rintro (⟨-, hu⟩ | ⟨d, hd, hu, -⟩)
      · exact hC hu
      · exact hfst d hd _ rfl hu
    rintro z z' (hz | ⟨e, rfl, rfl⟩) hne hzA
    · have hπ := h.fibre _ _ hz
      rcases hzA with ⟨h₁, h₂⟩ | ⟨d, hd, h₁, h₂⟩
      · exact Or.inl ⟨hπ ▸ h₁, (side_step hz hne).mp h₂⟩
      · exact Or.inr ⟨d, hd, hπ ▸ h₁, h₂⟩
    · rcases hzA with ⟨h₁, h₂⟩ | ⟨d, hd, h₁, h₂⟩
      · rw [h.attach] at h₁
        refine Or.inr ⟨e, h₁, ?_, h₂⟩
        rw [h.attach_symm]
        exact mem_side _ _
      · rw [h.attach] at h₁
        by_cases he : s(e.fst, e.snd) = s(d.fst, d.snd)
        · rcases (dart_edge_eq_iff e d).mp he with rfl | rfl
          · exact (hfst e hd _ hd h₁).elim
          · refine Or.inl ⟨?_, ?_⟩
            · rw [h.attach_symm]; exact hd
            · rwa [Dart.symm_symm]
        · have h₃ := (side_step e.adj he).mp h₁
          refine Or.inr ⟨d, hd, ?_, h₂⟩
          rwa [h.attach_symm]
  · -- an edge of the base
    refine isBridge_of_cut (π ⁻¹' side B d.fst d.snd) ?_ ?_ ?_
    · change π (a d) ∉ side B d.fst d.snd
      rw [h.attach]
      exact notMem_side h.base d.adj
    · change π (a d.symm) ∈ side B d.fst d.snd
      rw [h.attach_symm]
      exact mem_side _ _
    rintro z z' (hz | ⟨e, rfl, rfl⟩) hne hzA
    · change π z' ∈ side B d.fst d.snd
      rw [← h.fibre _ _ hz]
      exact hzA
    · change π (a e.symm) ∈ side B d.fst d.snd
      have hzA' : e.fst ∈ side B d.fst d.snd := by rw [← h.attach e]; exact hzA
      rw [h.attach_symm]
      refine (side_step e.adj fun he => hne ?_).mp hzA'
      rcases (dart_edge_eq_iff e d).mp he with rfl | rfl
      · rfl
      · rw [Dart.symm_symm, Sym2.eq_swap]

/- The oriented edges of the total tree. -/
def dartMap : F.Dart ⊕ B.Dart → h.total.Dart :=
  Sum.elim (fun d => ⟨(d.fst, d.snd), Or.inl d.adj⟩)
    (fun d => ⟨(a d, a d.symm), Or.inr ⟨d, rfl, rfl⟩⟩)

/- The oriented edges of the total tree are those of the forest and those of the base. -/
theorem dartMap_bijective : Function.Bijective h.dartMap := by
  have cross (d : F.Dart) (e : B.Dart) (he : h.dartMap (Sum.inl d) = h.dartMap (Sum.inr e)) :
      False := by
    have h₁ : d.fst = a e := congrArg (fun d : h.total.Dart => d.fst) he
    have h₂ : d.snd = a e.symm := congrArg (fun d : h.total.Dart => d.snd) he
    refine e.adj.ne ?_
    rw [← h.attach e, ← h.attach_symm e, ← h₁, ← h₂]
    exact h.fibre _ _ d.adj
  constructor
  · rintro (d | d) (e | e) he
    · have h₁ : d.fst = e.fst := congrArg (fun d : h.total.Dart => d.fst) he
      have h₂ : d.snd = e.snd := congrArg (fun d : h.total.Dart => d.snd) he
      exact congrArg Sum.inl (Dart.ext _ _ (Prod.ext h₁ h₂))
    · exact (cross d e he).elim
    · exact (cross e d he.symm).elim
    · have h₁ : a d = a e := congrArg (fun d : h.total.Dart => d.fst) he
      have h₂ : a d.symm = a e.symm := congrArg (fun d : h.total.Dart => d.snd) he
      refine congrArg Sum.inr (Dart.ext _ _ (Prod.ext ?_ ?_))
      · exact (h.attach d).symm.trans ((congrArg π h₁).trans (h.attach e))
      · exact (h.attach_symm d).symm.trans ((congrArg π h₂).trans (h.attach_symm e))
  · rintro ⟨⟨z, z'⟩, hz⟩
    rcases id hz with hz | ⟨d, hd, hd'⟩
    · exact ⟨Sum.inl ⟨(z, z'), hz⟩, rfl⟩
    · exact ⟨Sum.inr d, Dart.ext _ _ (Prod.ext hd hd')⟩

end TreeOfTrees

end MathlibExt.GroupTheory.Kourovka13Problem12Wanted.Internal
