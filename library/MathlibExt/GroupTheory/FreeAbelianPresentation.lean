/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Group.Pi.Basic
public import Mathlib.GroupTheory.Commutator.Basic
public import Mathlib.GroupTheory.PresentedGroup
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Data.Int.Cast.Lemmas

/-!
# Presentation of a free abelian group of finite rank

For every natural number `n`, imposing the commutators `[aᵢ, aⱼ]` for `i < j` as relators on
`n` generators presents `ℤⁿ`, with the generators mapping to the standard basis. Every map
from `Fin n` to an additive abelian group extends uniquely along this basis to an additive
homomorphism from `ℤⁿ`. Applying this to the generators gives the inverse isomorphism.

## References

* J. S. Milne, [*Group Theory*](https://www.jmilne.org/math/CourseNotes/GT.pdf), v4.01
  (November 6, 2025), Chapter 2, Example 2.7(c), Proposition 2.8 and Exercise 2-2.
* Clara Löh, [*Geometric Group Theory*](https://loeh.app.uni-regensburg.de/teaching/ggt_ss22/lecture_notes.pdf),
  Universität Regensburg lecture notes, July 29, 2022, Example 1.2.19 (rank two).
-/

public section

open scoped commutatorElement

namespace MathlibExt.GroupTheory

private theorem existsUnique_pi_int_lift {n : ℕ} {A : Type*} [AddCommGroup A] (f : Fin n → A) :
    ∃! g : (Fin n → ℤ) →+ A, ∀ i : Fin n, g (Pi.single i 1) = f i := by
  refine ⟨∑ i, (zmultiplesHom A (f i)).comp (Pi.evalAddMonoidHom _ i), ?_, ?_⟩
  · simp [Pi.single_apply]
  · intro g hg
    refine AddMonoidHom.functions_ext' A g _ fun i => AddMonoidHom.ext_int ?_
    simp [hg, Pi.single_apply]

/-- **Presentation of a free abelian group of finite rank.** For each `n : ℕ`, including zero,
the group on generators indexed by `Fin n` with relators `[aᵢ, aⱼ] = aᵢ aⱼ aᵢ⁻¹ aⱼ⁻¹`
for `i < j` is isomorphic to the additive group of integer-valued functions on `Fin n`
(written multiplicatively). The isomorphism sends each generator `aᵢ` to the vector with
entry `1` at `i` and `0` elsewhere. With these basis vectors, every map from `Fin n` to
an additive abelian group extends uniquely to an additive homomorphism from `ℤⁿ`.
See J. S. Milne, *Group Theory*, v4.01, Example 2.7(c) and Exercise 2-2, and Clara Löh,
*Geometric Group Theory*, July 29, 2022, Example 1.2.19 for rank two. -/
theorem exists_mulEquiv_pi_int_of_commutator_relations (n : ℕ) :
    let rels : Set (FreeGroup (Fin n)) :=
      {w | ∃ i j : Fin n, i < j ∧ w = ⁅FreeGroup.of i, FreeGroup.of j⁆}
    (∃ e : PresentedGroup rels ≃* Multiplicative (Fin n → ℤ),
      ∀ i : Fin n, e (PresentedGroup.of i) = Multiplicative.ofAdd (Pi.single i 1)) ∧
    ∀ (A : Type*) [AddCommGroup A] (f : Fin n → A),
      ∃! g : (Fin n → ℤ) →+ A, ∀ i : Fin n, g (Pi.single i 1) = f i := by
  intro rels
  refine ⟨?_, fun A _ f => existsUnique_pi_int_lift f⟩
  let P := PresentedGroup rels
  let gen : Fin n → P := PresentedGroup.of
  have hcomm (i j : Fin n) (hij : i < j) : Commute (gen i) (gen j) := by
    apply commutatorElement_eq_one_iff_commute.mp
    change ⁅PresentedGroup.mk rels (FreeGroup.of i), PresentedGroup.mk rels (FreeGroup.of j)⁆ = 1
    rw [← map_commutatorElement]
    exact PresentedGroup.one_of_mem ⟨i, j, hij, rfl⟩
  have hpair : (Set.range gen).Pairwise Commute := by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ h
    rcases lt_or_gt_of_ne (fun hij => h (congrArg gen hij)) with hij | hji
    · exact hcomm i j hij
    · exact (hcomm j i hji).symm
  let _ : IsMulCommutative (⊤ : Subgroup P) :=
    PresentedGroup.closure_range_of rels ▸ Subgroup.isMulCommutative_closure hpair
  let _ : CommGroup P :=
    { (inferInstance : Group P) with
      mul_comm := fun x y => setLike_mul_comm (Subgroup.mem_top x) (Subgroup.mem_top y) }
  let toPi : P →* Multiplicative (Fin n → ℤ) := PresentedGroup.toGroup
    (f := fun i => Multiplicative.ofAdd (Pi.single i 1)) <| by
      rintro _ ⟨i, j, -, rfl⟩
      rw [map_commutatorElement]
      exact commutatorElement_eq_one_iff_mul_comm.mpr (mul_comm _ _)
  have hto (i : Fin n) : toPi (gen i) = Multiplicative.ofAdd (Pi.single i 1) :=
    PresentedGroup.toGroup.of _
  obtain ⟨ofPi, hof, -⟩ := existsUnique_pi_int_lift fun i => Additive.ofMul (gen i)
  refine ⟨MonoidHom.toMulEquiv toPi (AddMonoidHom.toMultiplicativeLeft ofPi) ?_ ?_, hto⟩
  · refine PresentedGroup.ext fun i => ?_
    change (ofPi (toPi (gen i)).toAdd).toMul = gen i
    rw [hto, toAdd_ofAdd, hof, toMul_ofMul]
  · have h : (MonoidHom.toAdditiveLeft toPi).comp ofPi = AddMonoidHom.id _ := by
      refine (existsUnique_pi_int_lift fun i => Pi.single i 1).unique (fun i => ?_) (fun _ => rfl)
      change (toPi (ofPi (Pi.single i 1)).toMul).toAdd = _
      rw [hof, toMul_ofMul, hto, toAdd_ofAdd]
    exact MonoidHom.ext fun v => congrArg Multiplicative.ofAdd (DFunLike.congr_fun h v.toAdd)

end MathlibExt.GroupTheory
