/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Annulus.Internal.ReachPointBasic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
/-!
# Isometries over a point: the moves

The coordinates of the images of vectors under the generators: an invertible block on two
coordinates, a swap of one coordinate and an elementary isometry built from one matrix unit.
-/

@[expose] public section

open Set Function Module

namespace MathlibExt.Topology.Annulus.Internal

variable {X : Type} [PseudoMetricSpace X] {N : Type} [AddCommGroup N] {B : Geo X N} {ε : ℤ}

-- The coefficients of the projection to a set of basis vectors.
theorem repr_proj (S : Set B.ι) (v : N) (k : B.ι) [Decidable (k ∈ S)] :
    B.basis.repr (HIso.proj B S v) k = if k ∈ S then B.basis.repr v k else 0 := by
  have h1 : ∀ f : S →₀ ℤ, BHom.incl B S f = B.basis.repr.symm (Finsupp.mapDomain Subtype.val f) :=
      fun f => by
    change Finsupp.linearCombination ℤ (fun i : S => B.basis i) f = _
    rw [Basis.repr_symm_apply, Finsupp.linearCombination_mapDomain]
    rfl
  simp only [HIso.proj, BHom.comp_apply, h1, LinearEquiv.apply_symm_apply]
  split_ifs with hk
  · rw [show k = ((⟨k, hk⟩ : S) : B.ι) from rfl, Finsupp.mapDomain_apply_of_injective
      Subtype.val_injective]
    rfl
  · exact Finsupp.mapDomain_of_notMem_range _ _ (by simpa using hk)

-- A two by two block on the coordinates `j` and `l`. It is invertible if `j ≠ l` and
-- `s * a + t * b = 1`.
@[nolint docBlame]
noncomputable def blockMap (B : Geo X N) (j l : B.ι) (s t a b : ℤ) : N →ₗ[ℤ] N :=
  LinearMap.id + (s - 1) • B.unit j j + t • B.unit l j + (-b) • B.unit j l + (a - 1) • B.unit l l

-- The coefficients of the image under a two by two block.
theorem repr_blockMap [DecidableEq B.ι] {j l : B.ι} (hjl : j ≠ l) (s t a b : ℤ) (v : N) (k : B.ι) :
    B.basis.repr (blockMap B j l s t a b v) k = if k = j then s * B.basis.repr v j + t *
    B.basis.repr v l else
      if k = l then -b * B.basis.repr v j + a * B.basis.repr v l else B.basis.repr v k := by
  simp only [blockMap, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply, map_add,
    map_zsmul, Finsupp.add_apply, Finsupp.smul_apply, Geo.repr_unit, smul_eq_mul]
  by_cases h1 : k = j
  · subst h1
    simp [hjl]
    ring
  · by_cases h2 : k = l
    · subst h2
      simp [h1]
      ring
    · simp [h1, h2]

-- A two by two block of determinant one is inverted by the adjugate block.
theorem blockMap_blockMap {j l : B.ι} (hjl : j ≠ l) {s t a b : ℤ} (h : s * a + t * b = 1) (v : N) :
    blockMap B j l s t a b (blockMap B j l a (-t) s (-b) v) = v := by
  classical
  refine B.basis.ext_elem fun k => ?_
  rw [repr_blockMap hjl, repr_blockMap hjl, repr_blockMap hjl, repr_blockMap hjl]
  by_cases h1 : k = j
  · subst h1
    simp only [ite_true, ite_eq_right hjl.symm]
    linear_combination (B.basis.repr v k) * h
  · by_cases h2 : k = l
    · subst h2
      simp only [ite_eq_right h1, ite_true, ite_eq_right hjl]
      linear_combination (B.basis.repr v k) * h
    · simp only [ite_eq_right h1, ite_eq_right h2]

variable [Finite B.ι]

-- The isometry of an invertible two by two block.
@[nolint docBlame]
noncomputable def HIso.block {j l : B.ι} (hjl : j ≠ l) {s t a b : ℤ} (h : s * a + t * b = 1) :
    HIso (-ε) B B :=
  HIso.hmap (BHom.ofLin (blockMap B j l s t a b)) (BHom.ofLin (blockMap B j l a (-t) s (-b)))
    (fun v => blockMap_blockMap hjl h v) fun v => by
      have h1 := blockMap_blockMap (B := B) (s := a) (t := -t) (a := s) (b := -b) hjl
        (by linear_combination h) v
      simp only [neg_neg] at h1
      exact h1

-- The first component of the image under the isometry of a two by two block.
theorem HIso.block_f_fst {j l : B.ι} (hjl : j ≠ l) {s t a b : ℤ} (h : s * a + t * b = 1)
    (x : N × N) : ((HIso.block (ε := ε) hjl h).f x).1 = blockMap B j l s t a b x.1 := by
  simp [HIso.block, HIso.hmap]

-- The isometry of a two by two block fixes the other basis vectors.
theorem HIso.block_f_basis {j l : B.ι} (hjl : j ≠ l) {s t a b : ℤ} (h : s * a + t * b = 1)
    {k : B.ι} (hkj : k ≠ j) (hkl : k ≠ l) : (HIso.block (ε := ε) hjl h).f (B.basis k, 0) =
    (B.basis k, 0) := by
  classical
  refine Prod.ext ?_ ?_
  · rw [HIso.block_f_fst]
    refine B.basis.ext_elem fun k' => ?_
    rw [repr_blockMap hjl]
    simp only [Basis.repr_self, Finsupp.single_apply]
    split_ifs <;> simp_all
  · simp [HIso.block, HIso.hmap]

omit [Finite B.ι] in
-- The coordinates after a swap of one coordinate.
theorem HIso.swap_f_repr [DecidableEq B.ι] (hε : ε * ε = 1) (j : B.ι) (x : N × N) (k : B.ι) :
    B.basis.repr ((HIso.swap hε {j}).f x).1 k =
    (if k = j then B.basis.repr x.2 k else B.basis.repr x.1 k) ∧
    B.basis.repr ((HIso.swap hε {j}).f x).2 k =
    (if k = j then -ε * B.basis.repr x.1 k else B.basis.repr x.2 k) := by
  simp only [HIso.swap, BHom.blocks_apply, BHom.sub_apply, BHom.id_apply, BHom.neg_apply,
    BHom.zsmul_apply, map_add, map_sub, map_neg, map_zsmul, Finsupp.add_apply, Finsupp.sub_apply,
    Finsupp.neg_apply, Finsupp.smul_apply,
    repr_proj, Set.mem_singleton_iff, smul_eq_mul]
  constructor <;> split_ifs <;> ring

omit [Finite B.ι] in
-- A partial exchange fixes the other basis vectors.
theorem HIso.swap_f_basis (hε : ε * ε = 1) {j k : B.ι} (hk : k ≠ j) :
    (HIso.swap hε {j}).f (B.basis k, 0) = (B.basis k, 0) := by
  classical
  refine Prod.ext (B.basis.ext_elem fun k' => ?_) (B.basis.ext_elem fun k' => ?_)
  · rw [(HIso.swap_f_repr hε j _ k').1]
    simp only [Basis.repr_self, map_zero, Finsupp.zero_apply, Finsupp.single_apply]
    split_ifs <;> simp_all
  · rw [(HIso.swap_f_repr hε j _ k').2]
    simp only [Basis.repr_self, map_zero, Finsupp.zero_apply, Finsupp.single_apply]
    split_ifs <;> simp_all

omit [Finite B.ι] in
-- The value of an elementary isometry.
theorem HIso.elem_f (μ : BHom B B) (x : N × N) : (HIso.elem (ε := ε) μ).f x =
    (x.1, lam ε μ x.1 + x.2) := by
  simp [HIso.elem]

-- The coefficients of the image under the symmetrisation of a multiple of a matrix unit.
theorem repr_lam_unit [DecidableEq B.ι] (c : ℤ) (i l : B.ι) (v : N) (k : B.ι) :
    B.basis.repr (lam ε (c • BHom.ofLin (A := B) (B := B) (B.unit i l)) v) k =
      c * (if k = l then B.basis.repr v i else 0) + ε * c *
        (if k = i then B.basis.repr v l else 0) := by
  simp only [lam_apply, BHom.zsmul_apply, BHom.star_zsmul, BHom.ofLin_apply, BHom.star_ofLin_unit,
    map_add, map_zsmul, Finsupp.add_apply, Finsupp.smul_apply, Geo.repr_unit, smul_eq_mul]
  ring

-- The elementary isometry of a multiple of a matrix unit fixes the other basis vectors.
theorem HIso.elem_unit_f_basis (c : ℤ) {i l k : B.ι} (hki : k ≠ i) (hkl : k ≠ l) :
    (HIso.elem (ε := ε) (c • BHom.ofLin (A := B) (B := B) (B.unit i l))).f (B.basis k, 0) =
    (B.basis k, 0) := by
  classical
  rw [HIso.elem_f]
  refine Prod.ext rfl (B.basis.ext_elem fun k' => ?_)
  simp only [add_zero, repr_lam_unit, Basis.repr_self, Finsupp.single_apply, map_zero,
    Finsupp.zero_apply]
  split_ifs <;> simp_all

end MathlibExt.Topology.Annulus.Internal
