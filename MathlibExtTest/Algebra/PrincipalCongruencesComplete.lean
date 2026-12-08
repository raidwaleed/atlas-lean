/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Algebra.PrincipalCongruencesComplete

open FirstOrder FirstOrder.Language MathlibExt.Algebra.PrincipalCongruencesWanted

namespace MathlibExtTest.Algebra.PrincipalCongruencesComplete

/-- Single unary operation language. -/
private def unaryLang : Language.{0, 0} where
  Functions
    | 1 => Unit
    | _ => PEmpty
  Relations _ := PEmpty

private lemma unaryLang_finite_functions : Finite (Σ n, unaryLang.Functions n) := by
  refine Finite.of_injective (fun _ : Σ n, unaryLang.Functions n => ()) ?_
  rintro ⟨n₁, f₁⟩ ⟨n₂, f₂⟩ _
  cases n₁ with
  | zero => cases f₁
  | succ m₁ =>
    cases m₁ with
    | zero =>
      cases n₂ with
      | zero => cases f₂
      | succ m₂ =>
        cases m₂ with
        | zero => rfl
        | succ _ => cases f₂
    | succ _ => cases f₁

/-- Cyclic successor algebra on `Fin 3` (`0 ↦ 1 ↦ 2 ↦ 0`). -/
local instance fin3Struct : unaryLang.Structure (Fin 3) where
  funMap {n} f v :=
    match n, f with
    | 1, () => v 0 + 1
  RelMap r := PEmpty.elim r

local instance fin3_finiteType : unaryLang.IsFiniteTypeAlgebra (Fin 3) where
  isAlgebraic _ := ⟨PEmpty.elim⟩
  finite_functions := unaryLang_finite_functions
  nonempty := ⟨0⟩

/-- Shift-by-2 algebra on `Fin 4` (`0 ↔ 2`, `1 ↔ 3`). -/
local instance fin4Struct : unaryLang.Structure (Fin 4) where
  funMap {n} f v :=
    match n, f with
    | 1, () => v 0 + 2
  RelMap r := PEmpty.elim r

local instance fin4_finiteType : unaryLang.IsFiniteTypeAlgebra (Fin 4) where
  isAlgebraic _ := ⟨PEmpty.elim⟩
  finite_functions := unaryLang_finite_functions
  nonempty := ⟨0⟩

/-- Positive nonzero test: on `(Fin 3, x ↦ x + 1)`, `principalCongruence unaryLang 0 1`
propagates `(0, 1)` to `(1, 2)` and `(0, 2)`; on `(Fin 4, x ↦ x + 2)`,
`principalCongruence unaryLang 0 2` relates `(0, 2)` while properly separating `0` and `1`
(witnessed by the parity congruence `x.val % 2 = y.val % 2`). -/
theorem test_principalCongruence_positive :
    (principalCongruence unaryLang (0 : Fin 3) 1 1 2 ∧
      principalCongruence unaryLang (0 : Fin 3) 1 0 2) ∧
    (principalCongruence unaryLang (0 : Fin 4) 2 0 2 ∧
      ¬ principalCongruence unaryLang (0 : Fin 4) 2 0 1) := by
  constructor
  · obtain ⟨hcong, h01, _, _⟩ := principalCongruence_spec unaryLang (Fin 3) 0 1
    have h12 : principalCongruence unaryLang (0 : Fin 3) 1 1 2 :=
      hcong.compatible (n := 1) () (fun _ => (0 : Fin 3)) (fun _ => (1 : Fin 3)) (fun _ => h01)
    exact ⟨h12, hcong.isEquiv.trans 0 1 2 h01 h12⟩
  · obtain ⟨_, h02, hmin, _⟩ := principalCongruence_spec unaryLang (Fin 4) 0 2
    refine ⟨h02, fun h01 => ?_⟩
    let par : Fin 4 → Fin 4 → Prop := fun x y => x.val % 2 = y.val % 2
    have hpar_cong : IsAlgebraCongruence unaryLang (Fin 4) par := by
      refine ⟨IsEquiv.of_equivalence ⟨fun _ => rfl, Eq.symm, Eq.trans⟩, ?_⟩
      intro n f x y hxy
      cases n with
      | zero => cases f
      | succ m =>
        cases m with
        | zero =>
          have h0 : (x 0).val % 2 = (y 0).val % 2 := hxy 0
          change ((x 0 + 2 : Fin 4).val % 2 = (y 0 + 2 : Fin 4).val % 2)
          omega
        | succ _ => cases f
    have hpar02 : par 0 2 := by decide
    have hpar01 : par 0 1 := hmin par hpar_cong hpar02 0 1 h01
    exact absurd hpar01 (by decide)

/-- Genuine negative boundary test: dropping ONLY operation-compatibility (`IsAlgebraCongruence`
weakened to `IsEquiv`) breaks the minimality property of `principalCongruence` on
`(Fin 3, x ↦ x + 1)`: the equivalence relation identifying only `{0, 1}` contains `(0, 1)`
yet fails to contain `(1, 2) ∈ principalCongruence unaryLang 0 1`. -/
theorem test_principalCongruence_negative_noncongruence :
    ¬ (∀ r : Fin 3 → Fin 3 → Prop, IsEquiv (Fin 3) r → r 0 1 →
        ∀ x y : Fin 3, principalCongruence unaryLang (0 : Fin 3) 1 x y → r x y) := by
  intro hbad
  let r : Fin 3 → Fin 3 → Prop := fun x y => x = y ∨ (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 0)
  have hr_eq : IsEquiv (Fin 3) r :=
    IsEquiv.of_equivalence
      ⟨fun _ => Or.inl rfl,
       by intro x y h; rcases h with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [r],
       by intro x y z h1 h2; rcases h1 with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          rcases h2 with rfl | ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> simp_all [r]⟩
  have hr01 : r 0 1 := Or.inr (Or.inl ⟨rfl, rfl⟩)
  obtain ⟨hcong, h01, _, _⟩ := principalCongruence_spec unaryLang (Fin 3) 0 1
  have h12 : principalCongruence unaryLang (0 : Fin 3) 1 1 2 :=
    hcong.compatible (n := 1) () (fun _ => (0 : Fin 3)) (fun _ => (1 : Fin 3)) (fun _ => h01)
  have hr12 : r 1 2 := hbad r hr_eq hr01 1 2 h12
  simp [r] at hr12

end MathlibExtTest.Algebra.PrincipalCongruencesComplete
