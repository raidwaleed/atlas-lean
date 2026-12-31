/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.Topology.ContinuousMap.Ideals

/-!
# Stone–Weierstrass without a unitality hypothesis

Let `X` be a compact space, `K` a real- or complex-like field, and `A` a self-adjoint subalgebra of
`C(X, K)`, possibly without constants, that separates points. The functions multiplying `A` into
itself form a unital self-adjoint algebra containing `A`, which is dense by the unital
Stone–Weierstrass theorem. So the closure of `A` is a closed ideal, and it is all of `C(X, K)` when
the members of `A` have no common zero.
This gives the nonunital form from Lebl, *Basic Analysis II*, v6.3, §11.7.
-/

public section

open Set ContinuousMap

namespace ContinuousMap

variable {X K : Type*} [TopologicalSpace X] [RCLike K]

/-- **Stone–Weierstrass for a self-adjoint algebra without constants.** Let $X$ be a compact
topological space and $K$ a real- or complex-like normed field, such as $\mathbb R$ or
$\mathbb C$. Let $A$ be a $K$-linear subspace of
$C(X,K)$ closed under pointwise multiplication and conjugation. Suppose distinct points of $X$
are distinguished by some member of $A$, and for each $x\in X$ some $f\in A$ satisfies
$f(x)\ne 0$. Then $A$ is dense in $C(X,K)$ for uniform convergence. No constant functions are
required to belong to $A$ apart from zero.

Source: Jiří Lebl, [*Basic Analysis II*](https://www.jirka.org/ra/realanal2.pdf), v6.3, §11.7,
Theorems 11.7.12 (p. 185) and 11.7.16 (p. 188), for compact metric spaces; the compact
topological-space version is derived here. -/
theorem dense_nonUnitalStarSubalgebra_of_separates [CompactSpace X]
    (A : NonUnitalStarSubalgebra K C(X, K)) (hs : ∀ x y : X, x ≠ y → ∃ f ∈ A, f x ≠ f y)
    (hn : ∀ x : X, ∃ f ∈ A, f x ≠ 0) : Dense (A : Set C(X, K)) := by
  have : T2Space X := ⟨fun x y h =>
    let ⟨f, _, hf⟩ := hs x y h
    separated_by_continuous f.continuous hf⟩
  -- The functions multiplying `A` into itself form a dense unital star subalgebra.
  let B : StarSubalgebra K C(X, K) :=
    { carrier := {g | ∀ a ∈ A, g * a ∈ A}
      mul_mem' := fun hf hg a ha => mul_assoc _ _ a ▸ hf _ (hg a ha)
      add_mem' := fun hf hg a ha => add_mul _ _ a ▸ add_mem (hf a ha) (hg a ha)
      algebraMap_mem' := fun k a ha => Algebra.smul_def k a ▸ SMulMemClass.smul_mem k ha
      star_mem' := fun hg a ha => by simpa [mul_comm] using star_mem (hg _ (star_mem ha)) }
  have hB : Dense (B : Set C(X, K)) := fun g => by
    change g ∈ B.topologicalClosure
    rw [starSubalgebra_topologicalClosure_eq_top_of_separatesPoints B fun x y h => ?_]
    · trivial
    · obtain ⟨f, hf, hne⟩ := hs x y h
      exact ⟨f, ⟨f, fun a ha => mul_mem hf ha, rfl⟩, hne⟩
  -- Hence the closure of `A` is a closed ideal, and it has no common zero.
  let I : Ideal C(X, K) :=
    { A.topologicalClosure with
      smul_mem' := fun g f hf =>
        map_mem_closure₂ continuous_mul (hB g) hf fun b hb a ha => hb a ha }
  intro f
  change f ∈ I
  rw [← idealOfSet_ofIdeal_isClosed (I := I) isClosed_closure, mem_idealOfSet]
  intro x hx
  obtain ⟨g, hg, hne⟩ := hn x
  exact (hx (mem_setOfIdeal.mpr ⟨g, subset_closure hg, hne⟩)).elim

/-- **Stone–Weierstrass for a real algebra without constants.** Let $X$ be a compact topological
space. A real linear subspace $A$ of $C(X,\mathbb R)$ closed under pointwise multiplication is
dense for uniform convergence if it separates distinct points and, for every $x\in X$, some
member of $A$ is nonzero at $x$. It need not contain the constant function $1$.

Source: Jiří Lebl, [*Basic Analysis II*](https://www.jirka.org/ra/realanal2.pdf), v6.3, §11.7,
Theorem 11.7.12, p. 185, for compact metric spaces; the compact topological-space version is
derived here. -/
theorem dense_nonUnitalSubalgebra_real_of_separates [CompactSpace X]
    (A : NonUnitalSubalgebra ℝ C(X, ℝ)) (hs : ∀ x y : X, x ≠ y → ∃ f ∈ A, f x ≠ f y)
    (hn : ∀ x : X, ∃ f ∈ A, f x ≠ 0) : Dense (A : Set C(X, ℝ)) := by
  let B : NonUnitalStarSubalgebra ℝ C(X, ℝ) :=
    { A with star_mem' := fun {f} hf => by simpa only [star_trivial] using hf }
  exact dense_nonUnitalStarSubalgebra_of_separates B hs hn

/-- **Common zeros obstruct density.** Suppose every function in a family $A\subseteq C(X,K)$
vanishes at one point $x$ of a topological space $X$, where $K$ is a real- or complex-like normed
field. Then $A$ is not dense in the compact-open topology on $C(X,K)$.

Source: Jiří Lebl, [*Basic Analysis II*](https://www.jirka.org/ra/realanal2.pdf), v6.3, §11.7,
Example 11.7.10, p. 184, uses the common zero at $0$ of real polynomials with zero constant
coefficient on $[0,1]$; the statement for any family is derived here. -/
theorem not_dense_of_common_zero (A : Set C(X, K)) (x : X) (h : ∀ f ∈ A, f x = 0) :
    ¬ Dense A := by
  intro hd
  have hcl : closure A ⊆ {f : C(X, K) | f x = 0} :=
    closure_minimal (fun f hf => h f hf) (isClosed_eq (continuous_eval_const x) continuous_const)
  exact one_ne_zero (hcl (hd (1 : C(X, K))))

end ContinuousMap
