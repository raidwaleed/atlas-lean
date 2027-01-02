/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.Ideal.Quotient.PowTransition
public import Mathlib.RingTheory.Kaehler.Basic
public import MathlibExt.RingTheory.TensorProduct.BaseChangeModule

/-!
# Principal parts and truncation along the diagonal

The first tensor factor acts on the output and the second acts on the input.
Open `TensorProduct.BaseChange` for the tensor module action and `PrincipalParts` for
its scalar tower over the base ring.
-/

@[expose] public noncomputable section

open scoped TensorProduct TensorProduct.BaseChange

variable (A B M : Type*) [CommRing A] [CommRing B] [Algebra A B]
  [AddCommGroup M] [Module B M] [Module A M] [IsScalarTower A B M]

/-- **The diagonal quotient defining principal parts.** For a commutative `A`-algebra `B`
and a `B`-module `M` with its restricted `A`-action, the principal parts of order `n` are
`B ⊗[A] M` modulo `J ^ (n + 1)` times that module. Here `J` is the kernel of multiplication
`B ⊗[A] B → B`, given by [The Mathlib Community, *Mathlib*
(KaehlerDifferential.ideal)][mathlib-v4-36-0]. By `TensorProduct.BaseChange.tmul_smul_tmul`,
`u ⊗ v` acts on `b ⊗ x` by `ub ⊗ (v • x)`. The `B`-module structure uses `b ⊗ 1`.
The canonical map `PrincipalParts.jet` takes `x` to the class of `1 ⊗ x`.

Source: [A. Grothendieck, *Éléments de géométrie algébrique IV, quatrième partie*
(§§16.7.2, 16.7.4–5 and 16.8.2, pp. 37–38 and 40)][grothendieck1967egaiv4] (not read; unverified)

Source: Y. Cid-Ruiz and B. Sturmfels,
[*Primary Decomposition with Differential Operators*](https://arxiv.org/pdf/2101.03643v1),
arXiv:2101.03643v1, Setup 2.1 and Definition 2.4 with the following paragraph,
p. 3 (not read; unverified), for algebras essentially of finite type over a field. -/
abbrev PrincipalParts (n : ℕ) :=
  (B ⊗[A] M) ⧸ (KaehlerDifferential.ideal A B ^ (n + 1) • ⊤ : Submodule (B ⊗[A] B) (B ⊗[A] M))

namespace PrincipalParts

/-- For a commutative `A`-algebra `B` and a `B`-module `M` with its restricted `A`-action,
the `A`-action on `B ⊗[A] M` factors through `B ⊗[A] B`, by
`TensorProduct.BaseChange.instIsScalarTower` and
[The Mathlib Community, *Mathlib* (IsScalarTower.to₁₃₄)][mathlib-v4-36-0]. -/
scoped instance instScalarTower : IsScalarTower A (B ⊗[A] B) (B ⊗[A] M) :=
  IsScalarTower.to₁₃₄ A B (B ⊗[A] B) (B ⊗[A] M)

/-- For a `B`-module `M` over a commutative `A`-algebra `B`, the canonical `A`-linear map
to principal parts of order `n` sends `x` to the class of `1 ⊗ x`. It need not be linear for
the left `B`-action.

Source: [A. Grothendieck, *Éléments de géométrie algébrique IV, quatrième partie*
(§§16.7.2, 16.7.4–5 and 16.8.2, pp. 37–38 and 40)][grothendieck1967egaiv4] (not read; unverified) -/
def jet (n : ℕ) : M →ₗ[A] PrincipalParts A B M n :=
  let N : Submodule (B ⊗[A] B) (B ⊗[A] M) := KaehlerDifferential.ideal A B ^ (n + 1) • ⊤
  (N.mkQ.restrictScalars A).comp (TensorProduct.mk A B M 1)

/-- The canonical truncation from order `n` to order `m ≤ n`, for a `B`-module `M` over a
commutative `A`-algebra `B`. It is [The Mathlib Community, *Mathlib*
(Submodule.factorPow)][mathlib-v4-36-0] for the diagonal ideal at powers `n + 1` and `m + 1`. -/
def truncate {m n : ℕ} (h : m ≤ n) :
    PrincipalParts A B M n →ₗ[B ⊗[A] B] PrincipalParts A B M m :=
  Submodule.factorPow (KaehlerDifferential.ideal A B) (B ⊗[A] M) (Nat.succ_le_succ h)

/-- **Truncating principal parts preserves universal values.** For a commutative `A`-algebra
`B` and a `B`-module `M` with its restricted `A`-action, truncation from order `n` to any
`m ≤ n` respects both `B`-actions, through `b ⊗ 1` and `1 ⊗ b`, and carries the order-`n` jet
of each `x` to its order-`m` jet. Truncation to the same order is the identity, and truncation
through an intermediate order agrees with direct truncation. These are the diagonal quotient
instances of [The Mathlib Community, *Mathlib* (Submodule.factor_mk, Submodule.mapQ_id and
Submodule.factor_comp)][mathlib-v4-36-0] and linearity over the tensor product.

Source: [A. Grothendieck, *Éléments de géométrie algébrique IV, quatrième partie*
(§16.7.7, p. 38, and §16.8.2, p. 40)][grothendieck1967egaiv4] (not read; unverified) -/
theorem jet_truncation_system :
    (∀ {m n : ℕ} (h : m ≤ n) (b : B) (z : PrincipalParts A B M n),
      truncate A B M h (b • z) = b • truncate A B M h z ∧
      truncate A B M h ((1 ⊗ₜ[A] b : B ⊗[A] B) • z) =
        (1 ⊗ₜ[A] b : B ⊗[A] B) • truncate A B M h z) ∧
    (∀ {m n : ℕ} (h : m ≤ n) (x : M), truncate A B M h (jet A B M n x) = jet A B M m x) ∧
    (∀ n : ℕ, truncate A B M (le_refl n) = LinearMap.id) ∧
    ∀ {k m n : ℕ} (h : m ≤ n) (g : k ≤ m),
      (truncate A B M g).comp (truncate A B M h) = truncate A B M (g.trans h) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro m n h b z
    exact ⟨(truncate A B M h).map_smul_of_tower b z, map_smul _ _ _⟩
  · intro m n h x
    exact Submodule.factor_mk (Submodule.pow_smul_top_le _ _ (Nat.succ_le_succ h))
      ((1 : B) ⊗ₜ[A] x)
  · intro n
    exact Submodule.mapQ_id _
  · intro k m n h g
    exact Submodule.factor_comp (Submodule.pow_smul_top_le _ _ (Nat.succ_le_succ h))
      (Submodule.pow_smul_top_le _ _ (Nat.succ_le_succ g))

end PrincipalParts
