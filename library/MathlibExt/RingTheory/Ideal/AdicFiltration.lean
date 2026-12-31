/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.Filtration

/-!
# The adic filtration starting at the whole module

Mathlib's `Ideal.Filtration` allows an arbitrary initial submodule. The subtype below records
the degree-zero condition while keeping the operations on `Ideal.Filtration` available through
the first projection.
-/

namespace Ideal

/-- **Ideal filtrations and the adic filtration.** For an ideal $I$ in a commutative ring $R$
with identity and an $R$-module $M$, the target type consists of sequences of submodules with
$F_0=M$ and $I F_n \subseteq F_{n+1} \subseteq F_n$ for every natural number $n$. Here $I F_n$
consists of finite sums of products of elements of $I$ with elements of $F_n$. The adic
filtration has $F_n=I^n M$, including $I^0 M=M$.

The page *Ideal filtrations and the adic filtration* credits A. Altman and S. Kleiman,
*A Term of Commutative Algebra*, 3 September 2012 version, §20.11, p. 103 (not read; unverified). -/
@[expose] public def adicFiltration {R : Type*} [CommRing R] (I : Ideal R) (M : Type*)
    [AddCommGroup M] [Module R M] : {F : I.Filtration M // F.N 0 = ⊤} :=
  ⟨I.stableFiltration (⊤ : Submodule R M), by
    change I ^ 0 • (⊤ : Submodule R M) = ⊤
    rw [pow_zero, one_smul]⟩

end Ideal
