/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.CodeGenerationWithAddressExpressionsFixedBoundsDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier

/-!
# CODE GENERATION WITH ADDRESS EXPRESSIONS with B = 128 and C = 127 belongs to NP

The certificate lists one binary address per instruction, in instruction order. For each
instruction the verifier checks the form of its expression, the bounds on its address, and that all
later addresses are larger. It then looks up the referenced address in the certificate and compares
the address with the value of the expression; a long instruction must have an unused successor
address within memory. The verifier never enumerates memory.

For a subtractive expression the verifier moves the offset to the other side of the comparison, so
negative expression values need only unsigned arithmetic.
-/

namespace MetaMathlibExt.Complexity.NPComplete.CodeGenerationWithAddressExpressionsFixedBounds

open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop
open CodeGenerationWithAddressExpressions (IsAddressExpr addressValue)

private abbrev Input := CodeGenerationWithAddressExpressionsFixedBoundsInstance

/-! ### The verifier on decoded data -/

-- For an address expression `e` whose referenced instruction, if any, has address `b`: the address
-- `a` is less than 127 below and less than 128 above the value of `e`.
private def Short (e : ℕ × ℕ × ℕ) (a b : ℕ) : Prop :=
  let l := if e.1 = 2 then a + e.2.2 else a
  let r := if e.1 = 1 then b + e.2.2 else if e.1 = 3 then e.2.2 else b
  r < l + 127 ∧ l < r + 128

-- The memory bound is positive, every expression is valid, and `A` lists one address per
-- instruction, in instruction order. The addresses are increasing and within the bounds. Each is
-- close to the value of its expression, or its successor is unused and within memory.
private def Check (i : Input) (A : List ℕ) : Prop :=
  0 < i.2 ∧ A.length = i.1.length ∧ ∀ x ∈ List.range i.1.length,
    let e := i.1.getD x (0, 0, 0)
    let a := A.getD x 0
    IsAddressExpr i.1.length e ∧ (1 ≤ a ∧ a ≤ i.2) ∧
      (∀ y ∈ List.range i.1.length, y ≤ x ∨ a < A.getD y 0) ∧
      (Short e a (A.getD e.2.1 0) ∨
        a + 1 ≤ i.2 ∧ ∀ y ∈ List.range i.1.length, A.getD y 0 ≠ a + 1)

private instance instDecidableCheck (i : Input) (A : List ℕ) : Decidable (Check i A) := by
  unfold Check IsAddressExpr Short
  infer_instance

-- The check accepts `A` exactly when the instance is well formed and `A` lists the values of a
-- feasible assignment `f` in instruction order.
private theorem check_iff (g : List (ℕ × ℕ × ℕ)) (M : ℕ) (A : List ℕ) :
    let f : Fin g.length → ℕ := fun x => A.getD x 0
    Check (g, M) A ↔ A.length = g.length ∧ WellFormed (g, M) ∧ (∀ x, 1 ≤ f x ∧ f x ≤ M) ∧
      StrictMono f ∧
      ∀ x, (-127 < (f x : ℤ) - addressValue g f x ∧ (f x : ℤ) - addressValue g f x < 128) ∨
        (f x + 1 ≤ M ∧ f x + 1 ∉ Set.range f) := by
  intro f
  have short (x : Fin g.length) (h : IsAddressExpr g.length g[x]) :
      Short g[x] (f x) (A.getD g[x].2.1 0) ↔
        -127 < (f x : ℤ) - addressValue g f x ∧ (f x : ℤ) - addressValue g f x < 128 := by
    unfold IsAddressExpr at h
    simp only [Short, addressValue, f]
    split_ifs <;> omega
  have hr {P : ℕ → Prop} : (∀ x ∈ List.range g.length, P x) ↔ ∀ x : Fin g.length, P x := by
    simp [Fin.forall_iff]
  have hg (x : Fin g.length) : g.getD x (0, 0, 0) = g[x] := by simp
  simp only [Check, hr, hg]
  constructor
  · rintro ⟨hM, hl, h⟩
    refine ⟨hl, ⟨fun e he => ?_, Nat.succ_pos _, Nat.succ_pos _, hM⟩, fun x => (h x).2.1,
      fun x y hy => ((h x).2.2.1 y).resolve_left (not_le.mpr hy),
      fun x => (h x).2.2.2.imp (short x (h x).1).mp ?_⟩
    · obtain ⟨x, rfl⟩ := List.mem_iff_get.mp he
      exact (h x).1
    · simp [f]
  · rintro ⟨hl, ⟨hw, -, -, hM⟩, hb, hs, h⟩
    have hw (x : Fin g.length) : IsAddressExpr g.length g[x] := hw _ (List.get_mem g x)
    refine ⟨hM, hl, fun x => ⟨hw x, hb x, fun y => (le_or_gt y x).imp id (@hs x y),
      (h x).imp (short x (hw x)).mpr ?_⟩⟩
    simp [f]

/-! ### Membership in NP -/

attribute [local fun_prop] PolyRaw.le in
private theorem polyCheck : PolyRaw fun q : Input × List ℕ => decide (Check q.1 q.2) := by
  simp only [Check, IsAddressExpr, Short, Bool.decide_and, Bool.decide_or, decide_not,
    List.decide_forall_mem]
  fun_prop

/-- **CODE GENERATION WITH ADDRESS EXPRESSIONS with `B = 128` and `C = 127` belongs to NP.** A
yes-instance has a polynomially bounded certificate checkable in polynomial time. -/
public theorem codeGenerationWithAddressExpressionsFixedBounds_mem_NP :
    codeGenerationWithAddressExpressionsFixedBoundsDec ∈ Cslib.Complexity.NP := by
  have cn := polyCanonical_nat
  have dn := polyDecodable_nat
  refine mem_NP_of_polyRaw (α := Input) (β := List ℕ)
    (polyCanonical_prod (polyCanonical_list (polyCanonical_prod cn (polyCanonical_prod cn cn))) cn)
    (polyDecodable_prod (polyDecodable_list (polyDecodable_prod dn (polyDecodable_prod dn dn))) dn)
    (polyCanonical_list cn) (polyDecodable_list dn)
    (P := fun i => WellFormed i ∧ CodeGenerationWithAddressExpressionsFixedBoundsFeasible i)
    (fun x => ?_) polyCheck (fun ⟨g, M⟩ A h => ?_)
    (Polynomial.X * (2 * Polynomial.X + 1)) fun ⟨g, M⟩ ⟨hw, f, hb, _, hs, hr⟩ => ?_
  · cases h : bitDecode (α := Input) x <;>
      simp [codeGenerationWithAddressExpressionsFixedBoundsDec, h]
  · obtain ⟨-, hw, hb, hs, hr⟩ := (check_iff g M A).mp (of_decide_eq_true h)
    exact ⟨hw, _, hb, hs.injective, fun _ _ h => hs h, hr⟩
  · obtain ⟨A, hl, rfl⟩ : ∃ A : List ℕ, A.length = g.length ∧ f = fun x : Fin _ => A.getD x 0 :=
      ⟨List.ofFn f, List.length_ofFn, by ext; simp⟩
    refine ⟨A, decide_eq_true ((check_iff g M A).mpr ⟨hl, hw, hb, fun _ _ => hs _ _, hr⟩),
      (PolyRaw.length_encode_list_le _ (bitEncode M).length fun a ha => ?_).trans ?_⟩
    · obtain ⟨x, hx, rfl⟩ := List.mem_iff_getElem.mp ha
      exact PolyRaw.length_encode_nat_mono (by simpa [hx, withBounds] using (hb ⟨x, hl ▸ hx⟩).2)
    · have := PolyRaw.length_le_encode_list g
      simp only [PolyRaw.length_encode_prod, hl, Polynomial.eval_mul, Polynomial.eval_add,
        Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_ofNat]
      exact Nat.mul_le_mul (by omega) (by omega)

end MetaMathlibExt.Complexity.NPComplete.CodeGenerationWithAddressExpressionsFixedBounds
