/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Decidability.AnalyticalHierarchy
public import Mathlib.Computability.Reduce

/-!
# The first lightface analytical level and many-one completeness

The classes `Π¹₁` and `Σ¹₁` of sets of natural numbers (represented by their membership
predicates), `Π¹₁`-hardness under total computable many-one reductions, and `Π¹₁`-completeness,
bundled with their defining properties. A set is in `Σ¹₁` exactly when its complement is in
`Π¹₁`; the module also proves that `Σ¹₁` sets are exactly those whose membership has the form
`∃ f, θ(n, f)` for an oracle formula `θ` that binds only numbers, by negating such a formula
atom by atom and binder by binder.

## Main definitions

* `Cslib.Decidability.analyticalPi11ManyOne`: the four classes, with their defining properties.

## References

* D. Carral, L. Gerlach, L. Larroque and M. Thomazo, *Restricted Chase Termination: You Want
  More than Fairness*, §2, p. 4, and Appendix A.1, pp. 17–19 (not read; unverified).
-/

public section

namespace Cslib.Decidability

/-- **The first lightface analytical level and many-one completeness.** Specify four predicates
on sets of natural numbers, represented by their membership predicates. For effectively coded
objects the set is the set of codes.

* A set is in $\Pi^1_1$ exactly when membership of $n$ has the form $\forall f,\,\theta(n,f)$.
  The oracle formula $\theta$ has just the two indicated arguments and binds only numbers.
  The function $f$ ranges over all maps $\mathbb N \to \mathbb N$, computable or not.
* A set is in $\Sigma^1_1$ exactly when its complement is in $\Pi^1_1$, or equivalently when
  membership has the existential form $\exists f,\,\theta(n,f)$ with the same restrictions.
* A set is $\Pi^1_1$-hard exactly when every $\Pi^1_1$ set reduces to it by a total computable
  many-one map, not necessarily injective. Completeness requires both hardness and membership
  in $\Pi^1_1$.

Source: [D. Carral, L. Gerlach, L. Larroque and M. Thomazo, *Restricted Chase Termination:
You Want More than Fairness* (§2, p. 4, and Appendix A.1,
pp. 17–19)][carral2025restricted] (not read; unverified). -/
def analyticalPi11ManyOne :
    { classes : ((ℕ → Prop) → Prop) × ((ℕ → Prop) → Prop) ×
        ((ℕ → Prop) → Prop) × ((ℕ → Prop) → Prop) //
      let pi := classes.1
      let sigma := classes.2.1
      let hard := classes.2.2.1
      let complete := classes.2.2.2
      (∀ A, pi A ↔ ∃ θ : AnalyticalFormula 1 1, θ.functionPrefix = [] ∧
        ∀ n, A n ↔ ∀ f : ℕ → ℕ, θ.Realize (fun _ => f) (fun _ => n)) ∧
      (∀ A, sigma A ↔ pi (fun n => ¬ A n)) ∧
      (∀ A, sigma A ↔ ∃ θ : AnalyticalFormula 1 1, θ.functionPrefix = [] ∧
        ∀ n, A n ↔ ∃ f : ℕ → ℕ, θ.Realize (fun _ => f) (fun _ => n)) ∧
      (∀ B, hard B ↔ ∀ A, pi A → ManyOneReducible A B) ∧
      (∀ B, complete B ↔ hard B ∧ pi B) } :=
  let pi : (ℕ → Prop) → Prop := fun A => ∃ θ : AnalyticalFormula 1 1, θ.functionPrefix = [] ∧
    ∀ n, A n ↔ ∀ f : ℕ → ℕ, θ.Realize (fun _ => f) (fun _ => n)
  let hard : (ℕ → Prop) → Prop := fun B => ∀ A, pi A → ManyOneReducible A B
  ⟨(pi, fun A => pi (fun n => ¬ A n), hard, fun B => hard B ∧ pi B), by
    -- Every number-only formula has a number-only negation: flip the accepted output of each
    -- atom (the matrix is total, and its output is unique) and swap the number binders.
    have neg : ∀ {m k : ℕ} (θ : AnalyticalFormula m k), θ.functionPrefix = [] →
        ∃ θ' : AnalyticalFormula m k, θ'.functionPrefix = [] ∧
          ∀ f a, θ'.Realize f a ↔ ¬ θ.Realize f a := by
      intro m k θ
      induction θ with
      | atom c b =>
        intro _
        refine ⟨.atom c (!b), rfl, fun f a => ?_⟩
        simp only [AnalyticalFormula.Realize]
        constructor
        · intro h₁ h₂
          have := Part.mem_unique h₁ h₂
          cases b <;> simp at this
        · intro h
          obtain ⟨b₀, hb₀⟩ := c.total f a
          cases b <;> cases b₀ <;> first | exact hb₀ | exact absurd hb₀ h
      | existsNat φ ih =>
        intro hφ
        obtain ⟨φ', hp, hφ'⟩ := ih hφ
        exact ⟨.forallNat φ', hp, fun f a => by
          simp only [AnalyticalFormula.Realize, hφ', not_exists]⟩
      | forallNat φ ih =>
        intro hφ
        obtain ⟨φ', hp, hφ'⟩ := ih hφ
        exact ⟨.existsNat φ', hp, fun f a => by
          simp only [AnalyticalFormula.Realize, hφ', not_forall]⟩
      | existsFun φ _ =>
        intro h
        simp [AnalyticalFormula.functionPrefix] at h
      | forallFun φ _ =>
        intro h
        simp [AnalyticalFormula.functionPrefix] at h
    refine ⟨fun _ => Iff.rfl, fun _ => Iff.rfl, fun A => ⟨?_, ?_⟩, fun _ => Iff.rfl,
      fun _ => Iff.rfl⟩
    · rintro ⟨θ, hθ, hA⟩
      obtain ⟨θ', hθ', hneg⟩ := neg θ hθ
      refine ⟨θ', hθ', fun n => ?_⟩
      have h : ¬ A n ↔ ∀ f : ℕ → ℕ, θ.Realize (fun _ => f) (fun _ => n) := hA n
      simp only [hneg]
      rw [← not_forall, ← h, not_not]
    · rintro ⟨θ, hθ, hA⟩
      obtain ⟨θ', hθ', hneg⟩ := neg θ hθ
      refine ⟨θ', hθ', fun n => ?_⟩
      exact (not_congr (hA n)).trans (by simp only [hneg, not_exists])⟩

end Cslib.Decidability

end
