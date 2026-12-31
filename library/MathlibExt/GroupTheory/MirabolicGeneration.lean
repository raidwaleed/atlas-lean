/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.Algebra.Group.Subgroup.Ker

/-! # Subgroups of the general linear group containing the special linear group -/

open Matrix

namespace MathlibExt

/-- **Determinant correspondence.** Over a commutative ring $R$ with identity, for any nonempty
finite index type $\iota$ (in particular $\mathrm{Fin}\ n$ for $n>0$), determinant preimage and
image are mutually inverse inclusion-preserving maps between subgroups of $R^\times$ and
subgroups of $\mathrm{GL}_\iota(R)$ containing the image of $\mathrm{SL}_\iota(R)$. Such a
subgroup is the whole general linear group exactly when every unit occurs as a determinant in it.

This specializes `Subgroup.map_comap_eq_self_of_surjective` and `Subgroup.comap_map_eq_self`
using `Matrix.GeneralLinearGroup.det_surjective` and
`Matrix.SpecialLinearGroup.range_toGL_eq_ker_det`. -/
public theorem determinant_subgroup_correspondence (ι R : Type*) [Fintype ι] [DecidableEq ι]
    [Nonempty ι] [CommRing R] :
    let S := (SpecialLinearGroup.toGL : SpecialLinearGroup ι R →* GL ι R).range
    let d := GeneralLinearGroup.det (n := ι) (R := R)
    (∃ e : Subgroup Rˣ ≃o Set.Ici S,
      (∀ D, (e D).val = D.comap d) ∧ (∀ H, e.symm H = H.val.map d)) ∧
    ∀ H : Subgroup (GL ι R), S ≤ H → (H = ⊤ ↔ ∀ u : Rˣ, ∃ g ∈ H, d g = u) := by
  dsimp only
  rw [SpecialLinearGroup.range_toGL_eq_ker_det]
  let d := GeneralLinearGroup.det (n := ι) (R := R)
  have hd : Function.Surjective d := GeneralLinearGroup.det_surjective
  let e : Subgroup Rˣ ≃o Set.Ici d.ker :=
    { toFun := fun D ↦ ⟨D.comap d, D.ker_le_comap d⟩
      invFun := fun H ↦ H.val.map d
      left_inv := Subgroup.map_comap_eq_self_of_surjective hd
      right_inv := fun H ↦ Subtype.ext (Subgroup.comap_map_eq_self H.property)
      map_rel_iff' := Subgroup.comap_le_comap_of_surjective hd }
  refine ⟨⟨e, fun _ ↦ rfl, fun _ ↦ rfl⟩, ?_⟩
  intro H hH
  change H = ⊤ ↔ ∀ u : Rˣ, u ∈ H.map d
  rw [← Subgroup.eq_top_iff', ← d.range_eq_top_of_surjective hd, Subgroup.map_eq_range_iff,
    codisjoint_iff, sup_eq_left.mpr hH]

end MathlibExt
