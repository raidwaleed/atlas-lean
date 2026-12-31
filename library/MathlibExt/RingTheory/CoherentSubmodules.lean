/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Module.FinitePresentation
public import Mathlib.RingTheory.Valuation.ValuationRing
import Mathlib.RingTheory.Ideal.IsPrincipal

/-!
# Coherent modules and rings

For a commutative ring `R`, `coherent R R` expresses coherence of the ring through its
regular module. Its submodules are precisely the ideals of `R`.
-/

@[expose] public section

namespace CoherentSubmodules

/-- **Coherent module.** An $R$-module $M$ over a commutative ring with identity is coherent
if $M$ is finitely generated and every finitely generated submodule of $M$ is finitely
presented as an $R$-module.

Source: The ATLAS definition credits [The Stacks Project authors, *The Stacks Project*
(revision `58aa52616ac4dd2abbe09658e4f090f126371076`, Tag 05CV)][stacks-project]
(not read; unverified). -/
def coherent (R M : Type*) [CommRing R] [AddCommGroup M] [Module R M] : Prop :=
  Module.Finite R M ∧ ∀ N : Submodule R M, N.FG → Module.FinitePresentation R N

/-- **Coherence via an embedding.** Let $R$ be a commutative ring with identity. Suppose every
finitely generated submodule of an $R$-module $M$ is finitely presented. Then any finitely
generated $R$-module $N$ admitting an injective linear map to $M$ is coherent. No finite
generation of $M$ is required. -/
theorem coherent_of_injective {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N]
    (hM : ∀ P : Submodule R M, P.FG → Module.FinitePresentation R P)
    (f : N →ₗ[R] M) (hf : Function.Injective f) (hN : Module.Finite R N) : coherent R N := by
  refine ⟨hN, fun L hL => ?_⟩
  exact (Submodule.equivMapOfInjective f hf L).finitePresentation_iff.mpr (hM _ (hL.map f))

/-- **Finitely generated submodules of a coherent module.** Over a commutative ring $R$ with
identity, every finitely generated submodule $N$ of a coherent $R$-module $M$ is coherent
as an $R$-module.

Source: The ATLAS page credits [The Stacks Project authors, *The Stacks Project*
(revision `58aa52616ac4dd2abbe09658e4f090f126371076`, Tag 05CW, part (1))][stacks-project]
(not read; unverified). -/
theorem coherent_fg {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (hM : coherent R M) (N : Submodule R M) (hN : N.FG) : coherent R N :=
  coherent_of_injective hM.2 N.subtype N.subtype_injective (Module.Finite.of_fg hN)

/-- **Coherence of finite modules over a Noetherian ring.** Every finitely generated module
over a commutative Noetherian ring with identity is coherent. -/
theorem coherent_of_finite (R M : Type*) [CommRing R] [IsNoetherianRing R]
    [AddCommGroup M] [Module R M] [Module.Finite R M] : coherent R M :=
  ⟨inferInstance, fun N hN => (Module.finitePresentation_iff_finite R N).mpr
    (Module.Finite.of_fg hN)⟩

/-- **Noetherian commutative rings are coherent.** The regular module of every commutative
Noetherian ring with identity is coherent.

Source: The ATLAS page credits [The Stacks Project authors, *The Stacks Project*
(revision `58aa52616ac4dd2abbe09658e4f090f126371076`, Tags 05CY and 00FP)][stacks-project]
(not read; unverified). -/
theorem noetherian_coherent (R : Type*) [CommRing R] [IsNoetherianRing R] : coherent R R :=
  coherent_of_finite R R

/-- **Coherence of Bézout domains.** A commutative integral domain in which every finitely
generated ideal is principal is coherent. -/
theorem bezout_coherent (R : Type*) [CommRing R] [IsDomain R] [IsBezout R] : coherent R R := by
  refine ⟨Module.Finite.self R, ?_⟩
  intro I hI
  by_cases h : I = ⊥
  · subst I
    infer_instance
  have : Submodule.IsPrincipal I := IsBezout.isPrincipal_of_FG I hI
  exact Module.FinitePresentation.of_equiv (Ideal.isoBaseOfIsPrincipal h)

/-- **Valuation domains are coherent.** Let $V$ be a commutative integral domain such that
for every nonzero element $x$ of its fraction field, either $x$ or $x^{-1}$ lies in the image
of $V$. This is the valuation ring condition (`ValuationRing.iff_isInteger_or_isInteger`).
Then $V$ is coherent as a module over itself.

Source: The ATLAS page credits [The Stacks Project authors, *The Stacks Project*
(revision `58aa52616ac4dd2abbe09658e4f090f126371076`, Tags 0EWV, 090Q and 052K)][stacks-project]
(not read; unverified). -/
theorem valuation_coherent (V : Type*) [CommRing V] [IsDomain V] [ValuationRing V] :
    coherent V V :=
  bezout_coherent V

end CoherentSubmodules
