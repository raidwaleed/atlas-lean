/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.FieldTheory.PolynomialGaloisGroup

/-!
# Common zeros under the Galois action on roots

`Polynomial.Gal.smul_def` describes the action via the canonical splitting field and its
chosen embedding. Here the splitting field and embedding are both supplied by the caller.

## References

* [The Mathlib Community, *Mathlib* (Polynomial.Gal, Polynomial.Splits.image_rootSet,
  Polynomial.rootSet.coe_smul and Polynomial.aeval_algHom_apply)][mathlib-v4-36-0]
-/

open Polynomial

namespace MathlibExt.FieldTheory.RootSlice

variable {F S E : Type*} [Field F] [Field S] [Field E] [Algebra F S] [Algebra F E]

/-- For a polynomial `f` over `F` splitting in `S`, transport the action of the `F`-automorphisms
of `S` on its roots along the specified embedding `ι : S →ₐ[F] E`. This acts on the roots of `f`
in `E`, not on `E` itself. -/
@[expose] public noncomputable def embeddedRootAction (f : F[X])
    (hS : (f.map (algebraMap F S)).Splits) (ι : S →ₐ[F] E) :
    (S ≃ₐ[F] S) →* Equiv.Perm (f.rootSet E) :=
  let e := (Equiv.Set.image ι (f.rootSet S) ι.injective).trans
    (Set.equivOfEq (hS.image_rootSet ι))
  e.permCongrHom.toMonoidHom.comp (MulAction.toPermHom _ _)

private lemma action_on_lift {f : F[X]} (hS : (f.map (algebraMap F S)).Splits)
    (ι : S →ₐ[F] E) (x : f.rootSet E) :
    ∃ z : S, ι z = x.val ∧ ∀ σ : S ≃ₐ[F] S,
      let y := embeddedRootAction f hS ι σ x
      y.val = ι (σ z) ∧ ∀ p : F[X], aeval y.val p = 0 ↔ aeval x.val p = 0 := by
  let e := (Equiv.Set.image ι (f.rootSet S) ι.injective).trans
    (Set.equivOfEq (hS.image_rootSet ι))
  let z := (e.symm x).val
  have hz : ι z = x.val := congrArg Subtype.val (e.apply_symm_apply x)
  refine ⟨z, hz, fun σ => ⟨rfl, fun p => ?_⟩⟩
  change aeval (ι (σ z)) p = 0 ↔ aeval x.val p = 0
  rw [← hz, aeval_algHom_apply ι, aeval_algHom_apply ι, aeval_algHom_apply σ,
    map_eq_zero_iff ι ι.injective, map_eq_zero_iff ι ι.injective, map_eq_zero_iff σ σ.injective]

/-- **The Galois action preserves common zeros with every base-field polynomial.** Let `f` be a
nonzero polynomial over a field `F`, with splitting field `S`. Suppose `E` is an extension of
`F` in which `f` splits, and `ι` is an `F`-embedding of `S` into `E`.

Every zero of `f` in `E` has a unique preimage under `ι`. Each `F`-automorphism `σ` of `S`
sends a root `ι z` to `ι (σ z)`. For every polynomial `p` over `F`, this permutation maps the
subset of roots of `f` where `p` vanishes onto itself.

The hypothesis `_hE` records the splitting in `E`, which already follows by transporting the
splitting over `S` along `ι`. The action does not require an automorphism of `E`. -/
public theorem transport_common_zeros (F : Type*) [Field F] (f : F[X]) (hf : f ≠ 0)
    (S : Type*) [Field S] [Algebra F S] [IsSplittingField F S f]
    (E : Type*) [Field E] [Algebra F E] (_hE : (f.map (algebraMap F E)).Splits)
    (ι : S →ₐ[F] E) :
    (∀ α : E, aeval α f = 0 → ∃! z : S, ι z = α) ∧
      ∀ σ : S ≃ₐ[F] S,
        let τ := embeddedRootAction f (IsSplittingField.splits S f) ι σ
        (∀ x : f.rootSet E, ∀ z : S, ι z = x.val → (τ x).val = ι (σ z)) ∧
          ∀ p : F[X], (∀ x : f.rootSet E, aeval (τ x).val p = 0 ↔ aeval x.val p = 0) ∧
            τ '' {x : f.rootSet E | aeval x.val p = 0} = {x | aeval x.val p = 0} := by
  have h := action_on_lift (IsSplittingField.splits S f) ι
  constructor
  · intro α hα
    obtain ⟨z, hz, _⟩ := h ⟨α, (mem_rootSet_of_ne hf).mpr hα⟩
    exact ⟨z, hz, fun w hw => ι.injective (hw.trans hz.symm)⟩
  · intro σ
    let τ := embeddedRootAction f (IsSplittingField.splits S f) ι σ
    refine ⟨?_, fun p => ?_⟩
    · intro x z hz
      obtain ⟨w, hw, hσ⟩ := h x
      obtain rfl := ι.injective (hz.trans hw.symm)
      exact (hσ σ).1
    · have hp (x : f.rootSet E) : aeval (τ x).val p = 0 ↔ aeval x.val p = 0 := by
        obtain ⟨_, _, hσ⟩ := h x
        exact (hσ σ).2 p
      let Z := {x : f.rootSet E | aeval x.val p = 0}
      exact ⟨hp, ((τ.preimage_eq_iff_eq_image Z Z).mp (Set.ext hp)).symm⟩

end MathlibExt.FieldTheory.RootSlice
