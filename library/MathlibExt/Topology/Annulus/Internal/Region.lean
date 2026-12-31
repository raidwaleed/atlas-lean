/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.AnnulusShared
public import MathlibExt.Topology.Annulus.Internal.CompactSupport
public import MathlibExt.Topology.Annulus.Internal.FlatSphere
/-!
# The region between two nested locally flat spheres

The inside of a locally flat sphere of `ℝⁿ`, `n ≥ 2`, is the image of the open unit ball under a
homeomorphism of `ℝⁿ`. If every self-homeomorphism of `ℝⁿ` agrees on the closed unit ball with a
linear isometry followed by a compactly supported homeomorphism, then the closed region between two
disjoint nested locally flat spheres is homeomorphic to the product of the unit sphere with the
unit interval.

## Map of the first part

The proof of the annulus theorem in dimensions at least five (`annulus_theorem_high_dim`) has seven
parts, which are listed below. This file is the main one of the first part. One half of the part
reduces the theorem to a statement on homeomorphisms of `ℝⁿ`, the other half is algebra for the last
steps. Files without a path are in this folder.

* *Flat spheres* (`SideFunction`, `Collar`, `Cellular`, `Schoenflies`, `FlatSphere`, this file). For
  `n ≥ 2`, every continuous injective map of the unit sphere of `ℝⁿ` into `ℝⁿ` with locally flat
  image extends to a homeomorphism of `ℝⁿ` (`exists_homeomorph_extending_flat_sphere`). So the
  region between two such spheres, one inside the other, is homeomorphic to `Sⁿ⁻¹ × [0, 1]` *if*
  every homeomorphism of `ℝⁿ` agrees on the closed unit ball with a linear isometry followed by a
  homeomorphism that is the identity off a compact set (`nonempty_homeomorph_region`).
* *Stable homeomorphisms* (`StableHomeomorph`). This condition holds for every homeomorphism of `ℝⁿ`
  at bounded distance from one with an invertible strict derivative at some point
  (`IsStableUpToIsometry.of_norm_sub_le_of_hasStrictFDerivAt`). So it remains to show that for
  `n ≥ 5` every homeomorphism of `ℝⁿ` is at bounded distance from a diffeomorphism.
* *Bounded integer matrices* (`MathlibExt/LinearAlgebra/BoundedMatrix`, `EuclideanUnits`,
  `MatrixReduction`). The rows and columns of a matrix belong to points of a space, and the matrix
  is *bounded* if its nonzero entries belong to points at bounded distance. Over a locally finite
  family of points of `ℝⁿ`, `n > 0`, every bounded integer matrix with a bounded two-sided inverse
  becomes a product of bounded elementary matrices after adding an identity block, up to a bounded
  permutation (`unitsStablyMonomial_euc`). So bounded row operations turn it, after adding an
  identity block, into the matrix of a bounded bijection (`exists_reduction`).
* *Quadratic forms over Euclidean spaces* (`GeometricModule`, `ReachPoint`, `FormStep`,
  `IsometryStep`, `LineTowerForms`, `PortedMatrix` and others). For locally finite positions of the
  rows and columns in `ℝ²ⁿ`, let the rows of a pair `(a, b)` of bounded integer matrices be a basis
  of a lagrangian in the symmetric hyperbolic module, with a bounded left inverse for the embedding
  that this basis defines. Then there are a bounded `π` and a bounded skew matrix `Λ` such that the
  block matrix with the rows `(a, b π)` and `(-πᵀ, Λ)` has a bounded two-sided inverse
  (`exists_completed_matrix`).

## The seven parts

Let `h` be a homeomorphism of `ℝⁿ`. The other parts construct a diffeomorphism at bounded distance
from `h`, if `n ≥ 5`. The names are those of their main files.

2. `FlowCob`: a *flow cobordism* on a set `W` has a bounded smooth vector field and two sections of
   its flow. Here the sections are parametrised by `ℝⁿ`, and a control map to `ℝⁿ` changes by a
   bounded amount along each orbit. If this map is near `h` on the lower section and near the
   identity on the upper one, and the field has no zeros in `W`, then the flow gives such a
   diffeomorphism.
3. `LinkCancel`: the zeros of the field are ordered by their index, and pairs of zeros are born and
   cancelled.
4. `RightInverse`: zeros of small and of large index are removed, and the zeros of two neighbouring
   indices get a matrix of incidence numbers.
5. `DimensionStep`: under the conditions of `IsMatrixState.exists_empty` the zeros can be removed if
   this matrix has a bounded two-sided inverse. The matrix that is constructed for the product with
   the line, on `ℝⁿ × ℝ`, has one. So if `n ≥ 5` and `h × id` is at bounded distance from a
   diffeomorphism of `ℝⁿ × ℝ`, then `h` is at bounded distance from a diffeomorphism.
6. `SurgeryStages`: up to a linear isometry, there is a flow cobordism of dimension `n + 1` for
   every `h`, `n ≥ 2`, and surgery and trades leave only zeros of index near the middle.
7. The theorem: for `n = 2 * q` with `q ≥ 4` even, the algebra of the first part leads to a
   cobordism whose matrix has a bounded two-sided inverse. The fifth part then goes down to all
   `n ≥ 5`.
-/

@[expose] public section

open Metric Set
open scoped unitInterval
open MathlibExt.Topology.AnnulusShared

namespace MathlibExt.Topology.Annulus.Internal

section Inside

variable {n : ℕ}

private theorem inside_sphere : inside (sphere (0 : Amb n) 1) = ball 0 1 := by
  ext y
  constructor
  · rintro ⟨hy, hyb⟩
    by_contra h
    have h1 : 1 < ‖y‖ := by
      refine lt_of_le_of_ne (by simpa using h) fun h1 => hy (by simp [← h1])
    -- the ray through `y` avoids the sphere
    have h2 : IsPreconnected ((fun t : ℝ => t • y) '' Ici 1) :=
      isPreconnected_Ici.image _ (by fun_prop)
    have hn : ∀ t ∈ Ici (1 : ℝ), ‖t • y‖ = t * ‖y‖ := fun t ht => by
      rw [norm_smul, Real.norm_of_nonneg (zero_le_one.trans ht)]
    have h3 : (fun t : ℝ => t • y) '' Ici 1 ⊆ (sphere (0 : Amb n) 1)ᶜ := by
      rintro _ ⟨t, ht, rfl⟩ hts
      rw [mem_sphere_zero_iff_norm, hn t ht] at hts
      have ht' : 1 ≤ t := ht
      nlinarith
    have h4 := hyb.subset (h2.subset_connectedComponentIn (x := y)
      ⟨1, mem_Ici.2 le_rfl, one_smul ℝ y⟩ h3)
    obtain ⟨C, hC⟩ := h4.exists_norm_le
    have h5 := hC _ ⟨max 1 (C + 1), mem_Ici.2 (le_max_left _ _), rfl⟩
    rw [hn _ (mem_Ici.2 (le_max_left _ _))] at h5
    have h6 := le_max_right 1 (C + 1)
    have h7 := le_max_left 1 (C + 1)
    nlinarith
  · intro hy
    have hy1 : ‖y‖ < 1 := by simpa using hy
    have hyS : y ∉ sphere (0 : Amb n) 1 := by
      rw [mem_sphere_zero_iff_norm]
      exact hy1.ne
    refine ⟨hyS, isBounded_ball.subset (t := ball (0 : Amb n) 1) ?_⟩
    refine (isPreconnected_connectedComponentIn).subset_left_of_subset_union isOpen_ball
      (isClosed_closedBall (x := (0 : Amb n)) (ε := 1)).isOpen_compl ?_ ?_ ⟨y,
        mem_connectedComponentIn hyS, hy⟩
    · exact disjoint_left.2 fun x hx hx' => hx' (ball_subset_closedBall hx)
    · intro x hx
      have h1 : x ∉ sphere (0 : Amb n) 1 := connectedComponentIn_subset _ _ hx
      by_cases h2 : x ∈ ball (0 : Amb n) 1
      · exact Or.inl h2
      · refine Or.inr fun h3 => h1 ?_
        rw [mem_sphere_zero_iff_norm]
        exact le_antisymm (by simpa using h3) (by simpa using h2)

private theorem image_inside (H : Amb n ≃ₜ Amb n) (S : Set (Amb n)) :
    H '' inside S = inside (H '' S) := by
  have hb : ∀ (H : Amb n ≃ₜ Amb n) (T : Set (Amb n)), Bornology.IsBounded T →
      Bornology.IsBounded (H '' T) :=
    fun H T hT => (hT.isCompact_closure.image H.continuous).isBounded.subset
      (image_mono subset_closure)
  have key : ∀ (H : Amb n ≃ₜ Amb n) (S : Set (Amb n)), H '' inside S ⊆ inside (H '' S) := by
    rintro H S _ ⟨x, ⟨hx, hxb⟩, rfl⟩
    refine ⟨fun h => hx (H.injective.mem_set_image.1 h), ?_⟩
    rw [← image_compl_eq H.bijective, ← H.image_connectedComponentIn hx]
    exact hb H _ hxb
  refine subset_antisymm (key H S) ?_
  intro y hy
  have h1 := key H.symm (H '' S) (mem_image_of_mem _ hy)
  rw [← image_comp, H.symm_comp_self, image_id] at h1
  exact ⟨_, h1, H.apply_symm_apply y⟩

end Inside

variable {n : ℕ} [NeZero n]

-- The region between two nested flat spheres, given the stable homeomorphism theorem. Let
-- `n ≥ 2` and suppose that every self-homeomorphism of `ℝⁿ` agrees on the closed unit ball with a
-- linear isometry followed by a homeomorphism that is the identity off a compact set. Let `f`
-- and `g` be continuous injections of the unit sphere with locally flat images such that the
-- image of `g` lies inside that of `f`. Then the closure of the inside of the image of `f` minus
-- the inside of the image of `g` is homeomorphic to the product of the unit sphere with the unit
-- interval.
theorem nonempty_homeomorph_region (hn : 2 ≤ n)
    (hstable : ∀ h : EuclideanSpace ℝ (Fin n) ≃ₜ EuclideanSpace ℝ (Fin n),
      ∃ (r : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
        (g : EuclideanSpace ℝ (Fin n) ≃ₜ EuclideanSpace ℝ (Fin n)),
        (∃ K : Set (EuclideanSpace ℝ (Fin n)), IsCompact K ∧ ∀ x ∉ K, g x = x) ∧
          ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) 1, h x = g (r x))
    {f g : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → EuclideanSpace ℝ (Fin n)}
    (hf : Continuous f) (hfi : Function.Injective f)
    (hff : ∀ x ∈ range f,
      ∃ h : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)),
        x ∈ h.source ∧ IsFlatChart (range f) h)
    (hg : Continuous g) (hgi : Function.Injective g)
    (hgf : ∀ x ∈ range g,
      ∃ h : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)),
        x ∈ h.source ∧ IsFlatChart (range g) h)
    (hnest : range g ⊆ inside (range f)) :
    Nonempty (↥(closure (inside (range f)) \ inside (range g)) ≃ₜ
      sphere (0 : EuclideanSpace ℝ (Fin n)) 1 × I) := by
  obtain ⟨F, hF⟩ := exists_homeomorph_extending_flat_sphere hn hf hfi hff
  obtain ⟨G, hG⟩ := exists_homeomorph_extending_flat_sphere hn hg hgi hgf
  have himg : ∀ (H : EuclideanSpace ℝ (Fin n) ≃ₜ EuclideanSpace ℝ (Fin n))
      (f : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → EuclideanSpace ℝ (Fin n)),
      (∀ x : sphere (0 : EuclideanSpace ℝ (Fin n)) 1, H x = f x) →
      H '' sphere 0 1 = range f ∧ H '' ball 0 1 = inside (range f) := by
    intro H f hH
    have h1 : H '' sphere 0 1 = range f := by
      ext y
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact ⟨⟨x, hx⟩, (hH ⟨x, hx⟩).symm⟩
      · rintro ⟨x, rfl⟩
        exact ⟨x, x.2, hH x⟩
    exact ⟨h1, by rw [← h1, ← image_inside, inside_sphere]⟩
  obtain ⟨hF1, hF2⟩ := himg F f hF
  obtain ⟨hG1, hG2⟩ := himg G g hG
  have hrank : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin n)) := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    exact_mod_cast (by omega : 1 < n)
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) := by
    rw [← rank_pos_iff_nontrivial (R := ℝ)]
    exact zero_lt_one.trans hrank
  have hclF : closure (inside (range f)) = F '' closedBall 0 1 := by
    rw [← hF2, ← F.image_closure, closure_ball _ one_ne_zero]
  -- the closed inner ball lies in the open outer ball
  have hGF : G '' closedBall 0 1 ⊆ F '' ball 0 1 := by
    rw [← ball_union_sphere, image_union, hG1, hF2]
    refine union_subset ?_ hnest
    -- the complement of the outer ball is connected, unbounded and avoids the inner sphere
    have hcon : IsPreconnected (F '' (ball 0 1)ᶜ) :=
      (isPreconnected_compl_ball_zero hrank one_pos).image _ F.continuous.continuousOn
    have hav : F '' (ball 0 1)ᶜ ⊆ (range g)ᶜ := by
      rw [subset_compl_comm]
      refine hnest.trans ?_
      rw [← hF2, image_compl_eq F.bijective, compl_compl]
    have hunb : ¬ Bornology.IsBounded (F '' (ball 0 1)ᶜ) := by
      intro hb
      have h1 : IsCompact (closure (F '' (ball 0 1)ᶜ)) := hb.isCompact_closure
      rw [← F.image_closure, isOpen_ball.isClosed_compl.closure_eq] at h1
      have h2 : IsCompact ((ball (0 : EuclideanSpace ℝ (Fin n)) 1)ᶜ) := by
        have := h1.image F.symm.continuous
        rwa [← image_comp, F.symm_comp_self, image_id] at this
      have h3 : IsCompact (univ : Set (EuclideanSpace ℝ (Fin n))) := by
        rw [← union_compl_self (ball (0 : EuclideanSpace ℝ (Fin n)) 1)]
        exact ((isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) 1).union h2).of_isClosed_subset
          (by rw [union_compl_self]; exact isClosed_univ)
          (union_subset_union_left _ ball_subset_closedBall)
      exact noncompact_univ _ h3
    rw [hG2]
    intro x hx
    rw [← hF2]
    by_contra hxF
    have hxc : x ∈ F '' (ball 0 1)ᶜ := by
      rwa [image_compl_eq F.bijective]
    exact hunb (hx.2.subset (hcon.subset_connectedComponentIn hxc hav))
  -- transport by `F`
  set h : EuclideanSpace ℝ (Fin n) ≃ₜ EuclideanSpace ℝ (Fin n) := G.trans F.symm with hh
  have hhapp : ∀ x, F (h x) = G x := fun x => by simp [hh]
  have hhsub : h '' closedBall 0 1 ⊆ ball 0 1 := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨y, hy, hxy⟩ := hGF (mem_image_of_mem G hx)
    rw [← hhapp, F.injective.eq_iff] at hxy
    rwa [← hxy]
  obtain ⟨r, k, hk, hkr⟩ := hstable h
  have hrball : r '' ball 0 1 = ball 0 1 := by rw [r.image_ball, map_zero]
  have hrcball : r '' closedBall 0 1 = closedBall 0 1 := by rw [r.image_closedBall, map_zero]
  have hkball : h '' ball 0 1 = k '' ball 0 1 := by
    conv_rhs => rw [← hrball, ← image_comp]
    exact image_congr fun x hx => hkr x (ball_subset_closedBall hx)
  have hkcball : h '' closedBall 0 1 = k '' closedBall 0 1 := by
    conv_rhs => rw [← hrcball, ← image_comp]
    exact image_congr fun x hx => hkr x hx
  obtain ⟨e⟩ := nonempty_homeomorph_closedBall_sdiff_image_ball k hk (hkcball ▸ hhsub)
  have hreg : closure (inside (range f)) \ inside (range g) =
      F '' (closedBall 0 1 \ k '' ball 0 1) := by
    rw [hclF, ← hG2, image_sdiff F.injective, ← hkball, ← image_comp]
    congr 1
    exact image_congr fun x _ => (hhapp x).symm
  exact ⟨((Homeomorph.setCongr hreg).trans (F.image _).symm).trans e⟩

end MathlibExt.Topology.Annulus.Internal
