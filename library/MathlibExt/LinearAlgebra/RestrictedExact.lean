/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Exact.Basic

/-!
# Restricting an exact pair to a submodule of the middle term

The inverse image on the left retains precisely the elements mapping into the chosen
submodule. On the right we take its image, not the original target.
-/

namespace RestrictedExact

/-- Let `i : L → M` and `p : M → N` be an exact pair of linear maps of semimodules
with `i` injective. For every submodule `S` of `M`, the canonical maps from `i⁻¹(S)`
to `S` and from `S` to `p(S)` are injective on the left, exact at `S`, and surjective
on the right. The kernel and range inside `S` are given by `LinearMap.ker_submoduleMap`
and `LinearMap.range_submoduleComap`. -/
public theorem restriction_short_exact_of_exact {R L M N : Type*} [Semiring R]
    [AddCommMonoid L] [Module R L] [AddCommMonoid M] [Module R M]
    [AddCommMonoid N] [Module R N] (i : L →ₗ[R] M) (p : M →ₗ[R] N)
    (hi : Function.Injective i) (h : Function.Exact i p) (S : Submodule R M) :
    Function.Injective (i.submoduleComap S) ∧
    Function.Exact (i.submoduleComap S) (p.submoduleMap S) ∧
    Function.Surjective (p.submoduleMap S) := by
  refine ⟨fun _ _ he => Subtype.ext (hi (congrArg Subtype.val he)), ?_,
    p.submoduleMap_surjective S⟩
  rw [LinearMap.exact_iff, LinearMap.ker_submoduleMap, LinearMap.range_submoduleComap,
    h.linearMap_ker_eq]

/-- **Restricted short exact sequence on a submodule of the middle term.** Given a short
exact sequence `0 → L → M → N → 0` of modules over a commutative ring, with maps `i` and
`p`, every submodule `S` of `M` gives a short exact sequence `0 → i⁻¹(S) → S → p(S) → 0`.
The two maps agree with `i` and `p` after coercion to the ambient modules. The hypothesis
`_hp` that `p` is surjective belongs to the original short exact sequence but is not needed
for the restriction: `LinearMap.submoduleMap_surjective` gives surjectivity onto `p(S)`.

Source: [The Stacks Project Authors, *The Stacks Project*, Algebra
(revision 58aa52616ac4dd2abbe09658e4f090f126371076, 9 December 2026,
Tag 05CW, proof of Lemma 10.90.3 (4))][stacks20261209] (not read; unverified). -/
public theorem restriction_short_exact {R L M N : Type*} [CommRing R]
    [AddCommGroup L] [Module R L] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (i : L →ₗ[R] M) (p : M →ₗ[R] N)
    (hi : Function.Injective i) (h : Function.Exact i p) (_hp : Function.Surjective p)
    (S : Submodule R M) :
    ∃ (f : S.comap i →ₗ[R] S) (g : S →ₗ[R] S.map p),
      (∀ x, (f x : M) = i x.val) ∧ (∀ x, (g x : N) = p x.val) ∧
      Function.Injective f ∧ Function.Exact f g ∧ Function.Surjective g :=
  ⟨_, _, fun _ => rfl, fun _ => rfl, restriction_short_exact_of_exact i p hi h S⟩

end RestrictedExact
