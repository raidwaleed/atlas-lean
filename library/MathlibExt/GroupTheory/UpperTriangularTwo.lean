/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.Solvable
public import MathlibExt.NumberTheory.AutomorphicForm.InducedSection
import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# The upper triangular subgroup of GL₂ over a field

For any field `k`, the invertible upper triangular matrices of size two form a solvable group.
Its subgroup of matrices with both diagonal entries equal to one is normal and isomorphic to
the additive group of `k`. The quotient is isomorphic to `kˣ × kˣ`.
-/

public section

namespace WantedExt.GroupTheory.FlagStabilizersWanted

open AutomorphicForm

/-- **The unipotent subgroup and quotient of the two-dimensional triangular group.** Let $k$ be a
field and let $B$ be the group of invertible upper triangular $2 \times 2$ matrices over $k$
(`AutomorphicForm.borelSubgroup k`). Let $U$ be the subgroup of the elements of $B$ whose two
diagonal entries are $1$ (the intersection of the kernels of the diagonal characters
`AutomorphicForm.borelDiagFst` and `AutomorphicForm.borelDiagSnd`), that is, the matrices
$\begin{pmatrix} 1 & t \\ 0 & 1 \end{pmatrix}$ with $t \in k$. Then $U$ is normal in $B$, $U$ is
isomorphic to the additive group of $k$, $B / U$ is isomorphic to $k^\times \times k^\times$, and
$B$ is solvable.

Source: J. S. Milne, *Group Theory*, v4.01 (2025), Chapter 6, Example 6.5, p. 90, states these
facts for the upper triangular subgroup of $\mathrm{GL}_2$ over any field. -/
theorem upperTriangularTwo_unipotent (k : Type*) [Field k] :
    ((AutomorphicForm.borelDiagFst (A := k)).ker ⊓
        (AutomorphicForm.borelDiagSnd (A := k)).ker).Normal ∧
      Nonempty (↥((AutomorphicForm.borelDiagFst (A := k)).ker ⊓
        (AutomorphicForm.borelDiagSnd (A := k)).ker) ≃* Multiplicative k) ∧
      Nonempty ((↥(AutomorphicForm.borelSubgroup k) ⧸
        ((AutomorphicForm.borelDiagFst (A := k)).ker ⊓
          (AutomorphicForm.borelDiagSnd (A := k)).ker)) ≃* kˣ × kˣ) ∧
      Group.IsSolvable ↥(AutomorphicForm.borelSubgroup k) := by
  let u : Multiplicative k →* ↥(borelSubgroup k) :=
    unipotentGL2Hom.codRestrict (borelSubgroup k) fun t => unipotentGL2_mem_borelSubgroup t.toAdd
  have hu : Function.Injective u := by
    intro x y h
    exact congrArg (fun b : ↥(borelSubgroup k) => Multiplicative.ofAdd (b.val.val 0 1)) h
  have hrange : (borelDiagFst (A := k)).ker ⊓ (borelDiagSnd (A := k)).ker = u.range := by
    ext b
    constructor
    · intro hb
      have h00 : b.val.val 0 0 = 1 := congrArg Units.val (MonoidHom.mem_ker.mp hb.1)
      have h11 : b.val.val 1 1 = 1 := congrArg Units.val (MonoidHom.mem_ker.mp hb.2)
      have h10 : b.val.val 1 0 = 0 := b.property
      refine ⟨Multiplicative.ofAdd (b.val.val 0 1), Subtype.ext (Units.ext ?_)⟩
      simpa only [h00, h10, h11] using! b.val.val.eta_fin_two.symm
    · rintro ⟨t, rfl⟩
      exact ⟨borelDiagFst_unipotentGL2 t.toAdd, borelDiagSnd_unipotentGL2 t.toAdd⟩
  let d : ↥(borelSubgroup k) →* kˣ × kˣ := borelDiagFst.prod borelDiagSnd
  have hker : d.ker = (borelDiagFst (A := k)).ker ⊓ (borelDiagSnd (A := k)).ker :=
    MonoidHom.ker_prod _ _
  have hd : Function.Surjective d := by
    rintro ⟨a, b⟩
    let g := Matrix.GeneralLinearGroup.mkOfDetNeZero !![(a : k), 0; 0, (b : k)]
      (by simp [Matrix.det_fin_two])
    exact ⟨⟨g, rfl⟩, Prod.ext (Units.ext rfl) (Units.ext rfl)⟩
  exact ⟨inferInstance, ⟨(MulEquiv.subgroupCongr hrange).trans (MonoidHom.ofInjective hu).symm⟩,
    ⟨(QuotientGroup.quotientMulEquivOfEq hker.symm).trans
      (QuotientGroup.quotientKerEquivOfSurjective d hd)⟩,
    Group.isSolvable_of_ker_le_range u d (hker.trans hrange).le⟩

end WantedExt.GroupTheory.FlagStabilizersWanted
