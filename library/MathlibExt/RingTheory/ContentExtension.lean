/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.Ideal.Maps

/-!
# Prime ideals in a content algebra

The content of `x` is the intersection of the ideals whose extensions contain `x`.
The scalar action on ideals below is pointwise multiplication.
-/

open scoped Pointwise

namespace ContentExtension

/-- Let `B` be a commutative algebra over a commutative ring `R` with identity. For `x ∈ B`,
let `c x` be the intersection of all ideals `I` of `R` with `x ∈ IB`. Suppose each `x` lies
in `(c x)B`, `c (a • x) = a • c x` for every scalar `a`, and the contents generate the unit
ideal. Assume also that for each `x, y` some `n ≥ 1` satisfies
`(c x)^n * c y = (c x)^(n-1) * c (x*y)`. Then for every prime ideal `P` of `R`, the ideal
`PB` is prime in `B` and its preimage under the structure map is `P`.

Source: derived here using the ATLAS definition *Content of an element and the content-algebra
conditions*. -/
public theorem prime_ideal_transfer {R B : Type*} [CommRing R] [CommRing B] [Algebra R B]
    (P : Ideal R) (hp : P.IsPrime) :
    let c := fun x : B ↦ sInf {I : Ideal R | x ∈ I.map (algebraMap R B)}
    (∀ x : B, x ∈ (c x).map (algebraMap R B)) →
    (∀ (a : R) (x : B), c (a • x) = a • c x) →
    (⨆ x : B, c x) = ⊤ →
    (∀ x y : B, ∃ n : ℕ, 1 ≤ n ∧ c x ^ n * c y = c x ^ (n - 1) * c (x * y)) →
    (P.map (algebraMap R B)).IsPrime ∧ (P.map (algebraMap R B)).comap (algebraMap R B) = P := by
  intro c hc hsmul hgen hprod
  have mem (x : B) (I : Ideal R) : x ∈ I.map (algebraMap R B) ↔ c x ≤ I :=
    ⟨fun h ↦ sInf_le h, fun h ↦ Ideal.map_mono h (hc x)⟩
  have hone : c 1 = ⊤ := by
    refine top_unique (hgen.ge.trans (iSup_le fun x ↦ (mem x (c 1)).mp ?_))
    rw [(Ideal.eq_top_iff_one _).mpr (hc 1)]
    exact Submodule.mem_top
  have hcontract : (P.map (algebraMap R B)).comap (algebraMap R B) = P := by
    refine le_antisymm ?_ Ideal.le_comap_map
    intro a ha
    rw [Ideal.mem_comap, mem, Algebra.algebraMap_eq_smul_one, hsmul, hone] at ha
    exact ha ((Submodule.mem_smul_pointwise_iff_exists ..).mpr ⟨1, Submodule.mem_top, mul_one a⟩)
  refine ⟨Ideal.isPrime_iff.mpr ⟨?_, ?_⟩, hcontract⟩
  · intro htop
    apply hp.ne_top
    rw [← hcontract, htop, Ideal.comap_top]
  · intro x y hxy
    obtain ⟨n, hn, heq⟩ := hprod x y
    have hle : c x ^ n * c y ≤ P := heq.le.trans (Ideal.mul_le_right.trans ((mem _ P).mp hxy))
    rw [hp.mul_le, Ideal.IsPrime.pow_le_iff (Nat.ne_of_gt hn)] at hle
    rwa [mem, mem]

end ContentExtension
