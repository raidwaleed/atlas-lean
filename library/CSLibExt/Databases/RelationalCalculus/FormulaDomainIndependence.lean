/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Databases.RelationalCalculus.DomainIndependence

/-!
# Domain independence of relational calculus formulas

A relational calculus query `{x₁, …, x_k | φ}` is given by a formula `φ : Formula S D k`, whose free
variables are among `x₁, …, x_k`. `Formula.DomainIndependent φ` says that on every instance the
answer of this query is the same for every underlying domain that contains the active domain of the
instance and the constants of `φ`.

A `Query` can also repeat variables and contain constants in its output. It satisfies
`Query.DomainIndependent` exactly when its body is domain independent, provided that the constants
of the output occur in the body (`Query.domainIndependent_iff_body`). This carries
`Query.domainIndependent_of_safeRange` over to formulas: a safe-range formula in which all of
`x₁, …, x_k` occur free is domain independent (`Formula.domainIndependent_of_safeRange`).

Reference: S. Abiteboul, R. Hull and V. Vianu, *Foundations of Databases*, §5.3, pp. 74–79.
-/

@[expose] public section

namespace Cslib.Databases.RelationalCalculus

variable {N A D : Type*} {S : N → Finset A} {n k : ℕ}

/-- **Domain independence.** Let $\varphi$ be a first-order formula over a finite database schema,
with constants and equality, whose free variables are among $x_1, \dots, x_k$. On an instance $I$,
the answer of the query $\{x_1, \dots, x_k \mid \varphi\}$ over an underlying domain $d$ is the set
of all $k$-tuples of elements of $d$ that satisfy $\varphi$ when its quantifiers range over $d$. The
formula $\varphi$ is domain independent if on every instance $I$ this answer is the same for every
set $d$ of values that contains the active domain of $I$, which consists of the values that occur in
$I$, and the constants of $\varphi$.

The smallest such $d$, the active domain of $I$ together with the constants of $\varphi$, is the
domain of the active-domain semantics. So the condition says that the natural semantics over every
such $d$ gives the same answer as the active-domain semantics. A variable $x_i$ that is not free in
$\varphi$ can take any value in $d$, and $d$ can be empty if $I$ has no values and $\varphi$ has no
constants.

Source: S. Abiteboul, R. Hull and V. Vianu, *Foundations of Databases*, §5.3, pp. 74–79. -/
def Formula.DomainIndependent [Fintype N] (φ : Formula S D k) : Prop :=
  ∀ (I : Instance S D) (d : Set D), (I.values ∪ φ.constants : Set D) ⊆ d →
    {x : Fin k → D | (∀ i, x i ∈ d) ∧ φ.Sat I d x} =
      {x | (∀ i, x i ∈ (I.values ∪ φ.constants : Set D)) ∧ φ.Sat I (I.values ∪ φ.constants) x}

-- Every free variable of a query occurs in its output, so the output determines the valuation.
private theorem Query.output_injective (q : Query S D n k) : Function.Injective q.output := by
  intro x y h
  funext i
  obtain ⟨j, -, hj⟩ := Finset.mem_biUnion.mp (q.head_vars ▸ Finset.mem_univ i)
  have hxy : (q.head j).eval x = (q.head j).eval y := Option.some.inj (congrFun h j)
  cases e : q.head j with
  | var l => simp_all [Term.vars, Term.eval]
  | const c => simp [e, Term.vars] at hj

-- The images of a query over two domains agree exactly when the answers of its body do.
private theorem Query.imageOn_eq_imageOn_iff (q : Query S D n k) (I : Instance S D) (d e : Set D) :
    q.imageOn I d = q.imageOn I e ↔
      {x | (∀ i, x i ∈ d) ∧ q.body.Sat I d x} = {x | (∀ i, x i ∈ e) ∧ q.body.Sat I e x} := by
  have h (d : Set D) : q.imageOn I d = q.output '' {x | (∀ i, x i ∈ d) ∧ q.body.Sat I d x} :=
    Set.ext fun _ => exists_congr fun _ => and_assoc.symm
  rw [h, h, q.output_injective.image_injective.eq_iff]

/-- A query is domain independent if and only if its body is domain independent, provided every
constant in its output occurs in its body. -/
theorem Query.domainIndependent_iff_body [Fintype N] (q : Query S D n k)
    (hq : ∀ j, (q.head j).constants ⊆ q.body.constants) :
    q.DomainIndependent ↔ q.body.DomainIndependent := by
  classical
  have hdom (I : Instance S D) :
      (q.activeDomain I : Set D) = (I.values ∪ q.body.constants : Set D) := by
    rw [activeDomain, Finset.coe_union, Finset.coe_union, Set.union_eq_left]
    exact (Finset.coe_subset.mpr (Finset.biUnion_subset.mpr fun j _ => hq j)).trans
      Set.subset_union_right
  simp only [q.domainIndependent_iff, hdom, q.imageOn_eq_imageOn_iff]
  exact ⟨fun h I d hd => h I d _ hd subset_rfl,
    fun h I d e hd he => (h I d hd).trans (h I e he).symm⟩

/-- A safe-range formula is domain independent when every variable in its context occurs free in
it. -/
theorem Formula.domainIndependent_of_safeRange [Fintype N] (φ : Formula S D k)
    (hφ : φ.vars = Finset.univ) (h : φ.SafeRange) : φ.DomainIndependent := by
  let q : Query S D k k := ⟨.var, φ, by ext; simp [Term.vars], hφ⟩
  exact (q.domainIndependent_iff_body fun j => by simp [q, Term.constants]).mp
    (q.domainIndependent_of_safeRange h)

end Cslib.Databases.RelationalCalculus
