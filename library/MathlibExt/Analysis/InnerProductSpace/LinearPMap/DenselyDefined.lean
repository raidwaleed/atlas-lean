/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.LinearPMap
public import Mathlib.Analysis.InnerProductSpace.l2Space

/-!
# Densely defined operators between Hilbert spaces

A densely defined operator between complex Hilbert spaces is a partial linear map whose domain is
dense. The structure `DenselyDefinedOperator` extends Mathlib's `LinearPMap`, so the graph, closed
operators, the adjoint, self-adjoint operators and the operations on partial linear maps are those
of Mathlib. Mathlib defines the domain of the adjoint by a continuity condition. The theorems of
this file show that the adjoint is the usual one, given by the identity `⟪T x, y⟫ = ⟪x, z⟫`.

## Main definitions

* `DenselyDefinedOperator H K`: the densely defined operators from `H` to `K`.

## Main results

* `DenselyDefinedOperator.mem_adjoint_domain_iff`: the domain of the adjoint.
* `DenselyDefinedOperator.adjoint_apply_eq_iff`: the values of the adjoint.
* `DenselyDefinedOperator.exists_adjoint_domain_eq_bot`: the domain of an adjoint can be zero.

## References

* G. Teschl, *Mathematical Methods in Quantum Mechanics: With Applications to Schrödinger
  Operators*, Graduate Studies in Mathematics 99, AMS, 2009
-/

@[expose] public section

open scoped InnerProductSpace

namespace MathlibExt.Analysis.InnerProductSpace

/-- **Densely defined Hilbert operators and their adjoints.** Let $H$ and $K$ be complex Hilbert
spaces, with inner products conjugate-linear in the first variable and linear in the second. A
*densely defined linear operator* $T : H \to K$ consists of a dense linear subspace
$D(T) \subseteq H$ and a linear map $T : D(T) \to K$. This definition does not use that $H$ and $K$
are complete.

The other notions are those of the partial linear map `T.toLinearPMap`:

* The graph of $T$ is $\{(x, Tx) : x \in D(T)\} \subseteq H \oplus K$ (`LinearPMap.graph`), and $T$
  is *closed* when its graph is closed in the product topology (`LinearPMap.IsClosed`).
* The domain of the *adjoint* $T^*$ (`LinearPMap.adjoint`) consists of those $y \in K$ for which
  there is $z \in H$ with $\langle Tx, y\rangle_K = \langle x, z\rangle_H$ for every $x \in D(T)$
  (`mem_adjoint_domain_iff`). Density makes $z$ unique, and $T^* y = z$ (`adjoint_apply_eq_iff`).
  The domain of $T^*$ need not be dense (`exists_adjoint_domain_eq_bot`).
* An operator $A$ on $H$ is *self-adjoint* (`IsSelfAdjoint`) when $D(A) = D(A^*)$ and the two
  operators have the same value on that domain.
* For composable operators, the domain of the composition $AB$ consists of the $x \in D(B)$ with
  $Bx \in D(A)$ (`LinearPMap.naturalComp`, in
  `MathlibExt.LinearAlgebra.LinearPMap.NaturalComposition`).

Source: G. Teschl, *Mathematical Methods in Quantum Mechanics: With Applications to Schrödinger
Operators*, Graduate Studies in Mathematics 99, AMS, 2009, §§2.2 and 3.1, Theorem 3.1 (operator and
spectral definitions). -/
structure DenselyDefinedOperator (H K : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] extends H →ₗ.[ℂ] K where
  /-- The domain is dense. -/
  dense_domain : Dense (toLinearPMap.domain : Set H)

namespace DenselyDefinedOperator

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] (T : DenselyDefinedOperator H K)

/-- **The domain of the adjoint.** Let $T : H \to K$ be a densely defined operator between complex
Hilbert spaces. A vector $y \in K$ is in the domain of $T^*$ if and only if there is $z \in H$ with
$\langle Tx, y\rangle = \langle x, z\rangle$ for every $x$ in the domain of $T$. Completeness of $K$
is not needed. -/
theorem mem_adjoint_domain_iff {y : K} :
    y ∈ T.adjoint.domain ↔ ∃ z : H, ∀ x : T.domain, ⟪T.toLinearPMap x, y⟫_ℂ = ⟪(x : H), z⟫_ℂ := by
  refine ⟨fun hy ↦ ⟨T.adjoint ⟨y, hy⟩, fun x ↦
    (LinearPMap.adjoint_isFormalAdjoint T.dense_domain).symm x ⟨y, hy⟩⟩, ?_⟩
  rintro ⟨z, hz⟩
  refine LinearPMap.mem_adjoint_domain_of_exists y ⟨z, fun x ↦ ?_⟩
  rw [← inner_conj_symm, ← hz x, inner_conj_symm]

/-- **The values of the adjoint.** Let $T : H \to K$ be a densely defined operator between complex
Hilbert spaces, let $y$ be in the domain of $T^*$, and let $z \in H$. Then $T^* y = z$ if and only
if $\langle Tx, y\rangle = \langle x, z\rangle$ for every $x$ in the domain of $T$. In particular
only one $z$ has this property. Completeness of $K$ is not needed. -/
theorem adjoint_apply_eq_iff {y : T.adjoint.domain} {z : H} :
    T.adjoint y = z ↔ ∀ x : T.domain, ⟪T.toLinearPMap x, (y : K)⟫_ℂ = ⟪(x : H), z⟫_ℂ := by
  refine ⟨?_, fun hz ↦ LinearPMap.adjoint_apply_eq T.dense_domain y fun x ↦ ?_⟩
  · rintro rfl x
    exact (LinearPMap.adjoint_isFormalAdjoint T.dense_domain).symm x y
  · rw [← inner_conj_symm, ← hz x, inner_conj_symm]

/-- **An adjoint with zero domain.** The adjoint of a densely defined operator need not have dense
domain: there is a densely defined operator $T : \ell^2(\mathbb{N}, \mathbb{C}) \to \mathbb{C}$
whose adjoint has domain $\{0\}$. The proof takes $Tx = \sum_n x_n$, for the $x \in \ell^2$ such
that this series converges absolutely. -/
theorem exists_adjoint_domain_eq_bot :
    ∃ T : DenselyDefinedOperator (lp (fun _ : ℕ ↦ ℂ) 2) ℂ, T.adjoint.domain = ⊥ := by
  let D : Submodule ℂ (lp (fun _ : ℕ ↦ ℂ) 2) :=
    { carrier := {x | Summable fun n ↦ x n}
      add_mem' := fun hx hy ↦ hx.add hy
      zero_mem' := summable_zero
      smul_mem' := fun c _ hx ↦ hx.const_smul c }
  let f : D →ₗ[ℂ] ℂ :=
    { toFun := fun x ↦ ∑' n, (x : lp (fun _ : ℕ ↦ ℂ) 2) n
      map_add' := fun x y ↦ x.2.tsum_add y.2
      map_smul' := fun c x ↦ x.2.tsum_const_smul c }
  have single (n : ℕ) (a : ℂ) : lp.single 2 n a ∈ D :=
    summable_of_ne_finset_zero (s := {n}) fun m hm ↦
      lp.single_apply_ne (E := fun _ ↦ ℂ) 2 n a (by simpa using hm)
  have dense : Dense (D : Set (lp (fun _ : ℕ ↦ ℂ) 2)) := fun x ↦
    mem_closure_of_tendsto (lp.hasSum_single ENNReal.ofNat_ne_top x)
      (Filter.Eventually.of_forall fun s ↦ D.sum_mem fun n _ ↦ single n _)
  let T : DenselyDefinedOperator (lp (fun _ : ℕ ↦ ℂ) 2) ℂ := ⟨⟨D, f⟩, dense⟩
  refine ⟨T, (Submodule.eq_bot_iff _).2 fun y hy ↦ ?_⟩
  obtain ⟨z, hz⟩ := T.mem_adjoint_domain_iff.1 hy
  -- The unit vectors show that every coordinate of `z` is `y`, so `y = 0` because `z` is in `ℓ²`.
  have hzy (n : ℕ) : z n = y := by
    have h1 : T.toLinearPMap ⟨lp.single 2 n 1, single n 1⟩ = 1 :=
      (tsum_eq_single n fun m hm ↦ lp.single_apply_ne 2 n 1 hm).trans (lp.single_apply_self 2 n 1)
    simpa [h1, lp.inner_single_left] using (hz ⟨lp.single 2 n 1, single n 1⟩).symm
  simpa [hzy, summable_const_iff] using (memℓp_gen_iff (by norm_num)).1 (lp.memℓp z)

end DenselyDefinedOperator

end MathlibExt.Analysis.InnerProductSpace
