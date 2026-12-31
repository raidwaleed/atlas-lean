/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Decidability.AnalyticalPi11ManyOne

/-!
# Tests for the first lightface analytical level

* A set is in `Σ¹₁` exactly when its complement is in `Π¹₁`.
* `Π¹₁`-completeness is `Π¹₁`-hardness together with membership in `Π¹₁`.
* The complement of a `Π¹₁` set has the existential form `∃ f, θ(n, f)`.
-/

open Cslib.Decidability

namespace CSLibExtTest.Computability.Decidability.AnalyticalPi11ManyOne

example (A : ℕ → Prop) :
    analyticalPi11ManyOne.val.2.1 A ↔ analyticalPi11ManyOne.val.1 (fun n => ¬ A n) :=
  analyticalPi11ManyOne.property.2.1 A

example (B : ℕ → Prop) :
    analyticalPi11ManyOne.val.2.2.2 B ↔
      analyticalPi11ManyOne.val.2.2.1 B ∧ analyticalPi11ManyOne.val.1 B :=
  analyticalPi11ManyOne.property.2.2.2.2 B

example (A : ℕ → Prop) (hA : analyticalPi11ManyOne.val.1 A) :
    ∃ θ : AnalyticalFormula 1 1, θ.functionPrefix = [] ∧
      ∀ n, ¬ A n ↔ ∃ f : ℕ → ℕ, θ.Realize (fun _ => f) (fun _ => n) := by
  refine (analyticalPi11ManyOne.property.2.2.1 (fun n => ¬ A n)).1 ?_
  refine (analyticalPi11ManyOne.property.2.1 _).2 ?_
  simpa only [not_not] using hA

end CSLibExtTest.Computability.Decidability.AnalyticalPi11ManyOne
