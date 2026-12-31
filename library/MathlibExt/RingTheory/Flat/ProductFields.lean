/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RingTheory.Flat.AbsolutelyFlat
public import Mathlib.Algebra.Field.Basic
public import Mathlib.Algebra.Ring.Pi
import Mathlib.RingTheory.Finiteness.Nakayama
import Mathlib.RingTheory.Flat.Tensor

/-! # Absolute flatness of arbitrary products of fields -/

@[expose] public section

namespace ProductFields

/-- For any family of fields `K`, every module over the ring of tuples with coordinatewise
operations is flat. The index type may be infinite or empty.

Source: [The Stacks Project Authors, *The Stacks Project*, More on Algebra
(Tag 092G, statement and proof)][stacks20261209] (not read; unverified) -/
theorem every_module_flat {I : Type*} (K : I → Type*) [∀ i, Field (K i)] :
    IsAbsolutelyFlat (∀ i, K i) := by
  constructor
  intro M _ _
  apply Module.Flat.iff_rTensor_injective.mpr
  intro J hJ
  -- Each x in J is fixed by an element of J, even at the coordinates where x vanishes.
  have hJJ : J ≤ J • J := by
    intro x hx
    have fix : (x * x⁻¹) • x = x := funext fun i => mul_inv_mul_cancel (x i)
    rw [← fix]
    exact Submodule.smul_mem_smul (J.mul_mem_right x⁻¹ hx) hx
  -- Finite generation of the test ideal gives one element fixing all of J.
  obtain ⟨e, he, hfix⟩ := Submodule.exists_mem_and_smul_eq_self_of_fg_of_le_smul J J hJ hJJ
  let p := LinearMap.toSpanSingleton (∀ i, K i) J ⟨e, he⟩
  have hp : p.comp J.subtype = LinearMap.id := by
    refine LinearMap.ext fun x => Subtype.ext ?_
    change (x : ∀ i, K i) * e = x
    rw [mul_comm]
    exact hfix x x.property
  apply Function.LeftInverse.injective (g := p.rTensor M)
  intro z
  rw [← LinearMap.rTensor_comp_apply, hp, LinearMap.rTensor_id_apply]

end ProductFields
