/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.CWComplex.CountableProduct
import MathlibExt.Topology.CWComplex.CharacteristicRecognition
import MathlibExt.Topology.CWComplex.CompactGeneration
import MathlibExt.Topology.CWComplex.ProductTopology
import MathlibExt.Topology.CWComplex.SkeletalAttachment
import MathlibExt.Topology.Compactness.CompactlyGeneratedProduct

/-!
# Products of CW complexes

For any two CW complexes `X` and `Y`, the product set `X × Y` is a CW complex for the compactly
generated topology, with one cell for each pair of cells. The ordinary product topology is the
same if one factor is locally compact or both have at most countably many cells. A CW complex is
here a Hausdorff space `X` with a structure `CWComplex (univ : Set X)`.

## Main results

* `exists_cwComplex_compactlyGenerated_prod`: the topology, the product cell structure with its
  characteristic maps, and the two cases in which the topology is the ordinary one.

## References

* [A. Hatcher, *Algebraic Topology* (Chapter 0, “Products”, p. 8; Appendix, Theorem A.6,
  pp. 523–524)][hatcher2022online].
-/

public section

open Set Metric TopologicalSpace CategoryTheory
open scoped TopCat

universe u

namespace Topology.CWComplex

open Characteristic RelCWComplex.SkeletalAttachment

/-! ### The compactly generated topology on a product -/

-- The set `X × Y`, to carry the compactly generated topology beside the ordinary one.
private def KProd (X Y : Type u) := X × Y

section Topology

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]

private theorem isClosed_iff_forall_isCompact [T2Space X] [T2Space Y] (F : Set (X × Y)) :
    IsClosed[compactlyGenerated.{u} (X × Y)] F ↔
      ∀ K : Set (X × Y), IsCompact K → IsClosed (Subtype.val ⁻¹' F : Set K) := by
  rw [compactlyGenerated, isClosed_coinduced, isClosed_sigma_iff]
  constructor
  · intro h K hK
    have : CompactSpace K := isCompact_iff_compactSpace.mp hK
    exact h ⟨CompHaus.of K, ⟨Subtype.val, continuous_subtype_val⟩⟩
  · rintro h ⟨S, g⟩
    exact (h _ (isCompact_range g.continuous)).preimage
      (g.continuous.subtype_mk fun s ↦ mem_range_self s)

private instance instTopologicalSpaceKProd : TopologicalSpace (KProd X Y) :=
  compactlyGenerated.{u} (X × Y)

private def forget (z : KProd X Y) : X × Y := z

private theorem continuous_forget : Continuous (forget (X := X) (Y := Y)) :=
  have h : Continuous[compactlyGenerated.{u} (X × Y), _] (fun z : X × Y ↦ z) :=
    continuous_from_compactlyGenerated _ fun _ g ↦ g.continuous
  h

private instance instT2SpaceKProd [T2Space X] [T2Space Y] : T2Space (KProd X Y) :=
  .of_injective_continuous (f := forget) (fun _ _ h ↦ h) continuous_forget

-- Continuous maps from compact Hausdorff spaces to the ordinary product stay continuous.
private theorem continuous_toKProd {D : Type} [TopologicalSpace D] [CompactSpace D] [T2Space D]
    {g : D → KProd X Y} (hg : Continuous (forget ∘ g)) : Continuous g := by
  let g' : C(CompHaus.of (ULift.{u} D), X × Y) :=
    ⟨forget ∘ g ∘ ULift.down, hg.comp continuous_uliftDown⟩
  have h (F : Set (X × Y)) (hF : IsClosed[compactlyGenerated.{u} (X × Y)] F) :
      IsClosed (g' ⁻¹' F) := by
    rw [compactlyGenerated, isClosed_coinduced, isClosed_sigma_iff] at hF
    exact hF ⟨_, g'⟩
  exact continuous_iff_isClosed.mpr fun F hF ↦ (h F hF).preimage continuous_uliftUp

end Topology

variable {X Y : Type u} [TopologicalSpace X] [CWComplex (univ : Set X)]
  [TopologicalSpace Y] [CWComplex (univ : Set Y)]

/-! ### The product of two source disks -/

section Disks

variable {n : ℕ} (e : ProdCell X Y n)

-- The first coordinates belong to the cell of `X`, the last ones to the cell of `Y`.
private abbrev join : (Fin e.val.1.1 → ℝ) × (Fin e.val.2.1 → ℝ) ≃ᵢ (Fin n → ℝ) :=
  Fin.appendIsometryOfEq e.2

private theorem norm_join_symm (z : Fin n → ℝ) : ‖(join e).symm z‖ = ‖z‖ := by
  have h0 : (join e).symm 0 = 0 := by
    obtain ⟨⟨⟨_, _⟩, ⟨_, _⟩⟩, rfl⟩ := e
    ext <;> rfl
  rw [← dist_zero_right, ← h0, (join e).symm.dist_eq, dist_zero_right]

-- Splitting the coordinates identifies a source disk, and its interior, with a product.
private def splitDisk : Disk n ≃ₜ Disk e.val.1.1 × Disk e.val.2.1 :=
  ((join e).symm.toHomeomorph.subtype (q := (· ∈ closedBall 0 1 ×ˢ closedBall 0 1)) fun z ↦ by
    rw [closedBall_prod_same, mem_closedBall_zero_iff, ← norm_join_symm e]
    exact mem_closedBall_zero_iff.symm).trans (Homeomorph.Set.prod _ _)

private def splitInterior : Interior n ≃ₜ Interior e.val.1.1 × Interior e.val.2.1 :=
  ((join e).symm.toHomeomorph.subtype (q := (· ∈ ball 0 1 ×ˢ ball 0 1)) fun z ↦ by
    rw [ball_prod_same, mem_ball_zero_iff, ← norm_join_symm e]
    exact mem_ball_zero_iff.symm).trans (Homeomorph.Set.prod _ _)

end Disks

/-! ### The characteristic maps -/

private def charMap (X : Type u) [TopologicalSpace X] [CWComplex (univ : Set X)] (n : ℕ)
    (i : RelCWComplex.cell (univ : Set X) n) : C(Disk n, X) :=
  ⟨fun z ↦ RelCWComplex.map n i z.val, (RelCWComplex.continuousOn n i).domRestrict⟩

private theorem range_interiorMap_charMap (n : ℕ) (i : RelCWComplex.cell (univ : Set X) n) :
    range (interiorMap (charMap X n i)) = openCell n i :=
  (image_eq_range _ _).symm

private theorem isEmbedding_interiorMap_charMap (n : ℕ)
    (i : RelCWComplex.cell (univ : Set X) n) : IsEmbedding (interiorMap (charMap X n i)) := by
  have hs := RelCWComplex.source_eq (C := (univ : Set X)) n i
  let g : PartialHomeomorph (Fin n → ℝ) X := ⟨RelCWComplex.map n i,
    (RelCWComplex.continuousOn n i).mono (hs.trans_subset ball_subset_closedBall),
    RelCWComplex.continuousOn_symm n i⟩
  exact IsEmbedding.subtypeVal.comp (g.toHomeomorphSourceTarget.isEmbedding.comp
    (Homeomorph.setCongr hs.symm).isEmbedding)

-- A closed cell lies in finitely many open cells, those met by its boundary being of lower
-- dimension.
private theorem exists_finite_faces (p : ℕ) (i : RelCWComplex.cell (univ : Set X) p) :
    ∃ S : Finset (Σ m, RelCWComplex.cell (univ : Set X) m), ∀ z : Disk p, ∃ c ∈ S,
      charMap X p i z ∈ openCell c.1 c.2 ∧ c.1 ≤ p ∧ (‖z.val‖ = 1 → c.1 < p) := by
  classical
  obtain ⟨S, hS⟩ := cellFrontier_subset_finite_openCell p i
  refine ⟨insert ⟨p, i⟩ ((Finset.range p).sigma S), fun z ↦ ?_⟩
  by_cases hz : ‖z.val‖ = 1
  · have h := hS (mem_image_of_mem _ (mem_sphere_zero_iff_norm.mpr hz))
    simp only [mem_iUnion, exists_prop] at h
    obtain ⟨m, hm, j, hj, h⟩ := h
    exact ⟨⟨m, j⟩, by simp [hm, hj], h, hm.le, fun _ ↦ hm⟩
  · have h := lt_of_le_of_ne (mem_closedBall_zero_iff.mp z.2) hz
    exact ⟨⟨p, i⟩, by simp, mem_image_of_mem _ (mem_ball_zero_iff.mpr h), le_rfl, (absurd · hz)⟩

private def prodMap (n : ℕ) (e : ProdCell X Y n) : C(Disk n, KProd X Y) where
  toFun z := Prod.map (charMap X _ e.val.1.2) (charMap Y _ e.val.2.2) (splitDisk e z)
  continuous_toFun := continuous_toKProd
    (((charMap X _ e.val.1.2).continuous.prodMap (charMap Y _ e.val.2.2).continuous).comp
      (splitDisk e).continuous)

private theorem range_interiorMap_prodMap {n : ℕ} (e : ProdCell X Y n) :
    range (interiorMap (prodMap n e)) = openCell _ e.val.1.2 ×ˢ openCell _ e.val.2.2 := by
  rw [← range_interiorMap_charMap, ← range_interiorMap_charMap, ← range_prodMap]
  exact (splitInterior e).surjective.range_comp
    (Prod.map (interiorMap (charMap X _ e.val.1.2)) (interiorMap (charMap Y _ e.val.2.2)))

private theorem cellConditions_prodMap : CellConditions (prodMap (X := X) (Y := Y)) where
  embedding n e := .of_comp ((prodMap n e).continuous.comp
      (continuous_subtype_val.subtype_mk _)) continuous_forget
    (((isEmbedding_interiorMap_charMap _ e.val.1.2).prodMap
      (isEmbedding_interiorMap_charMap _ e.val.2.2)).comp (splitInterior e).isEmbedding)
  disjoint := by
    rintro ⟨_, ⟨c, rfl⟩⟩ - ⟨_, ⟨d, rfl⟩⟩ - hcd
    change Disjoint (range (interiorMap (prodMap _ _))) (range (interiorMap (prodMap _ _)))
    rw [range_interiorMap_prodMap, range_interiorMap_prodMap]
    refine Set.disjoint_prod.mpr ?_
    by_cases h : c.1 = d.1
    · refine .inr (disjoint_openCell_of_ne fun h' ↦ hcd ?_)
      obtain rfl : c = d := Prod.ext h h'
      rfl
    · exact .inl (disjoint_openCell_of_ne h)
  cover := by
    rintro ⟨x, y⟩
    obtain ⟨p, i, hx⟩ := mem_iUnion₂.mp (iUnion_openCell_eq_complex.ge (mem_univ x))
    obtain ⟨q, j, hy⟩ := mem_iUnion₂.mp (iUnion_openCell_eq_complex.ge (mem_univ y))
    exact ⟨p + q, ⟨(⟨p, i⟩, ⟨q, j⟩), rfl⟩, (range_interiorMap_prodMap _).ge ⟨hx, hy⟩⟩
  boundary := by
    classical
    rintro _ ⟨⟨⟨p, i⟩, ⟨q, j⟩⟩, rfl⟩
    obtain ⟨S, hS⟩ := exists_finite_faces p i
    obtain ⟨T, hT⟩ := exists_finite_faces q j
    refine ⟨fun m ↦ (S ×ˢ T).preimage (Subtype.val : ProdCell X Y m → _)
      Subtype.val_injective.injOn, fun z hz ↦ ?_⟩
    let e : ProdCell X Y (p + q) := ⟨(⟨p, i⟩, ⟨q, j⟩), rfl⟩
    obtain ⟨c, hcS, hc, hcp, hcp'⟩ := hS (splitDisk e z).1
    obtain ⟨d, hdT, hd, hdq, hdq'⟩ := hT (splitDisk e z).2
    have hlt : c.1 + d.1 < p + q := by
      rcases max_eq_iff.mp ((norm_join_symm e z).trans (mem_sphere_zero_iff_norm.mp hz)) with h | h
      · exact Nat.add_lt_add_of_lt_of_le (hcp' h.1) hdq
      · exact Nat.add_lt_add_of_le_of_lt hcp (hdq' h.1)
    exact ⟨c.1 + d.1, hlt, ⟨(c, d), rfl⟩, Finset.mem_preimage.mpr
      (Finset.mem_product.mpr ⟨hcS, hdT⟩), (range_interiorMap_prodMap _).ge ⟨hc, hd⟩⟩

/-! ### The weak topology -/

-- A CW structure on `X` has a categorical presentation with the same characteristic maps, up to
-- homeomorphisms between their source disks.
private theorem exists_presentation (X : Type u) [TopologicalSpace X] [T2Space X]
    [CWComplex (univ : Set X)] : ∃ c : TopCat.CWComplex (TopCat.of X), ∀ γ : c.Cells,
      ∃ (i : RelCWComplex.cell (univ : Set X) γ.j) (a : Disk γ.j ≃ₜ TopCat.disk.{u} γ.j),
        ∀ z, γ.ι (a z) = charMap X γ.j i z := by
  -- The presentation of the subset `univ`, transported to `X`.
  let p := presentation (univ : Set X)
  let l : TopCat.of (∅ : Set X) ≅ Limits.initial TopCat.{u} :=
    TopCat.isoOfHomeo (Homeomorph.empty : (∅ : Set X) ≃ₜ PEmpty) ≪≫ TopCat.initialIsoPEmpty.symm
  let r : TopCat.of (univ : Set X) ≅ TopCat.of X := TopCat.isoOfHomeo (Homeomorph.Set.univ X)
  refine ⟨{ p.toTransfiniteCompositionOfShape.ofArrowIso (f' := Limits.initial.to (TopCat.of X))
      (Arrow.isoMk l r (TopCat.hom_ext (ContinuousMap.ext fun x ↦ x.2.elim))) with
    attachCells := p.attachCells }, ?_⟩
  rintro ⟨n, hn, k⟩
  obtain ⟨a, ha, -⟩ := exists_characteristic_coordinates (univ : Set X) n
  obtain ⟨i, rfl⟩ := (labelEquiv (univ : Set X) n).surjective k
  exact ⟨i, a, ha i⟩

-- The products of the characteristic maps detect the closed sets.
private theorem isClosed_of_forall_prodMap (c : TopCat.CWComplex (TopCat.of X))
    (hc : ∀ γ : c.Cells, ∃ (i : RelCWComplex.cell (univ : Set X) γ.j)
      (a : Disk γ.j ≃ₜ TopCat.disk.{u} γ.j), ∀ z, γ.ι (a z) = charMap X γ.j i z)
    (d : TopCat.CWComplex (TopCat.of Y))
    (hd : ∀ δ : d.Cells, ∃ (j : RelCWComplex.cell (univ : Set Y) δ.j)
      (b : Disk δ.j ≃ₜ TopCat.disk.{u} δ.j), ∀ z, δ.ι (b z) = charMap Y δ.j j z)
    {F : Set (X × Y)} (hF : ∀ n (e : ProdCell X Y n), IsClosed (prodMap n e ⁻¹' F)) :
    IsClosed[compactlyGenerated.{u} (X × Y)] F := by
  change IsClosed[compactlyGenerated.{u} (TopCat.of X × TopCat.of Y)] F
  rw [TopCat.CWComplex.compactlyGenerated_prod_eq c d]
  simp only [isClosed_iSup_iff, isClosed_coinduced]
  intro γ δ
  obtain ⟨i, a, ha⟩ := hc γ
  obtain ⟨j, b, hb⟩ := hd δ
  let e : ProdCell X Y (γ.j + δ.j) := ⟨(⟨γ.j, i⟩, ⟨δ.j, j⟩), rfl⟩
  have hmap (p : (𝔻 γ.j) × (𝔻 δ.j)) :
      prodMap _ e ((splitDisk e).symm (a.symm p.1, b.symm p.2)) = (γ.ι p.1, δ.ι p.2) := by
    change Prod.map _ _ (splitDisk e ((splitDisk e).symm _)) = _
    rw [Homeomorph.apply_symm_apply]
    exact Prod.ext ((ha _).symm.trans (congrArg γ.ι (a.apply_symm_apply _)))
      ((hb _).symm.trans (congrArg δ.ι (b.apply_symm_apply _)))
  convert (hF _ e).preimage ((splitDisk e).symm.continuous.comp
    (a.symm.continuous.prodMap b.symm.continuous)) using 1
  ext p
  exact iff_of_eq (congrArg (· ∈ F) (hmap p).symm)

/-- **Products of CW complexes.** Let $X$ and $Y$ be CW complexes, that is, Hausdorff spaces with
CW structures. Give the set $X\times Y$ the compactly generated topology
(`TopologicalSpace.compactlyGenerated`).

1. (the topology) A set $F$ is closed in this topology if and only if $F\cap K$ is closed in $K$
   for every compact subspace $K$ of the ordinary product.
2. (the cells) This topology is Hausdorff and has a CW structure whose $n$-cells correspond to the
   pairs $(e,f)$ of a $p$-cell $e$ of $X$ and a $q$-cell $f$ of $Y$ with $p+q=n$, so that there is
   one cell $e\times f$ for every cell $e$ of $X$ and every cell $f$ of $Y$. Source disks are the
   closed unit balls of $\mathbb R^p$ for the maximum norm. Listing the coordinates of
   $x\in\mathbb R^p$ before those of $y\in\mathbb R^q$ identifies the product of the source disks
   of $e$ and $f$ with the source disk of $e\times f$, and the characteristic map of $e\times f$
   sends $(x,y)$ in this product to the pair of the images of $x$ and $y$ under the
   characteristic maps of $e$ and $f$.
3. (the ordinary product) This is the ordinary product topology if $X$ or $Y$ is locally compact,
   or if each of $X$ and $Y$ has at most countably many cells.

Source: [A. Hatcher, *Algebraic Topology* (Chapter 0, “Products”, p. 8; Appendix, Theorem A.6,
pp. 523–524)][hatcher2022online]. -/
theorem exists_cwComplex_compactlyGenerated_prod (X Y : Type u)
    [TopologicalSpace X] [T2Space X] [CWComplex (univ : Set X)]
    [TopologicalSpace Y] [T2Space Y] [CWComplex (univ : Set Y)] :
    -- 1. the topology
    (∀ F : Set (X × Y), IsClosed[compactlyGenerated.{u} (X × Y)] F ↔
      ∀ K : Set (X × Y), IsCompact K → IsClosed (Subtype.val ⁻¹' F : Set K)) ∧
    -- 2. the cells
    @T2Space (X × Y) (compactlyGenerated.{u} (X × Y)) ∧
    (∃ (P : @CWComplex (X × Y) (compactlyGenerated.{u} (X × Y)) univ)
      (cells : ∀ n, ProdCell X Y n ≃ P.cell n), ∀ n (e : ProdCell X Y n),
        Fin.appendIsometryOfEq e.2 '' (closedBall 0 1 ×ˢ closedBall 0 1) =
          closedBall (0 : Fin n → ℝ) 1 ∧
        ∀ x ∈ closedBall (0 : Fin e.val.1.1 → ℝ) 1, ∀ y ∈ closedBall (0 : Fin e.val.2.1 → ℝ) 1,
          P.map n (cells n e) (Fin.appendIsometryOfEq e.2 (x, y)) =
            (RelCWComplex.map _ e.val.1.2 x, RelCWComplex.map _ e.val.2.2 y)) ∧
    -- 3. the ordinary product
    (LocallyCompactSpace X ∨ LocallyCompactSpace Y ∨
      Countable (Σ n, RelCWComplex.cell (univ : Set X) n) ∧
        Countable (Σ n, RelCWComplex.cell (univ : Set Y) n) →
      compactlyGenerated.{u} (X × Y) = instTopologicalSpaceProd) := by
  refine ⟨isClosed_iff_forall_isCompact, inferInstanceAs (T2Space (KProd X Y)), ?_, ?_⟩
  · obtain ⟨c, hc⟩ := exists_presentation X
    obtain ⟨d, hd⟩ := exists_presentation Y
    have h : Conditions (prodMap (X := X) (Y := Y)) :=
      ⟨cellConditions_prodMap, fun F hF ↦ isClosed_of_forall_prodMap c hc d hd fun n e ↦
        (isClosed_inter_iff _ F).mp (hF n e)⟩
    let P := ofConditions _ h
    refine ⟨P, indexEquiv _ h, fun n e ↦ ⟨?_, fun x hx y hy ↦ ?_⟩⟩
    · ext z
      rw [closedBall_prod_same, ← IsometryEquiv.preimage_symm, mem_closedBall_zero_iff,
        ← norm_join_symm e]
      exact mem_closedBall_zero_iff
    · refine (ofConditions_map _ h n e ((splitDisk e).symm (⟨x, hx⟩, ⟨y, hy⟩))).trans ?_
      change Prod.map _ _ (splitDisk e ((splitDisk e).symm _)) = _
      rw [Homeomorph.apply_symm_apply]
      rfl
  · have hX := uCompactlyGeneratedSpace_of_classicalCW X
    have hY := uCompactlyGeneratedSpace_of_classicalCW Y
    rintro (h | h | ⟨_, _⟩)
    · have := uCompactlyGeneratedSpace_prod_of_locallyCompact_left.{u} (A := X) (B := Y)
      exact eq_compactlyGenerated.symm
    · have := uCompactlyGeneratedSpace_prod_of_locallyCompact_right.{u} (A := X) (B := Y)
      exact eq_compactlyGenerated.symm
    · exact prod_eq_compactlyGenerated_of_countable.symm

end Topology.CWComplex
