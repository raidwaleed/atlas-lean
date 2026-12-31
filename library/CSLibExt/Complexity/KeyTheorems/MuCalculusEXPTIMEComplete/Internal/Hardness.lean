/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.KeyTheorems.MuCalculusEXPTIMECompleteDefs
public import CSLibExt.Computability.Complexity.Classes
import CSLibExt.Complexity.KeyTheorems.MuCalculusEXPTIMEComplete.Internal.Reduction
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.KeyTheorems.SuccinctCircuitValue
import CSLibExt.Complexity.KeyTheorems.SuccinctCircuitValue.Internal.Evaluation
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import MathlibExt.Computability.TuringMachine.Composition

/-!
# Satisfiability of the modal μ-calculus is EXP-hard

The formula of a succinctly described circuit is computed in polynomial time, so Succinct Circuit
Value, and with it every problem in `EXP`, has a polynomial-time many-one reduction to
satisfiability of the modal μ-calculus (`polyManyOneRed_muCalculusSatDec`).
-/

public section

namespace MetaMathlibExt.Complexity.KeyTheorems.MuCalculusEXPTIMEComplete.Internal

open Cslib.Complexity.Classes Cslib.Complexity.PolynomialEncoding Cslib.Modal.MuCalculus
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open MetaMathlibExt.BitstringEncoding MetaMathlibExt.ComplexityTheory
open SuccinctCircuitValueEXPComplete SuccinctCircuitValueEXPComplete.Internal

/-! ### Writing formulas in polynomial time -/

section Tokens

variable {α κ : Type} [BitstringEncoding α] [BitstringEncoding κ]

/-- The tokens of the formula `F a` are computed in polynomial time from `a`. -/
private def PolyFm (F : α → Fm) : Prop := PolyRaw fun a => muTokens (F a)

private theorem PolyFm.and {F G : α → Fm} (hF : PolyFm F) (hG : PolyFm G) :
    PolyFm fun a => .and (F a) (G a) :=
  .cons (.const _) (.append hF hG)

private theorem PolyFm.or {F G : α → Fm} (hF : PolyFm F) (hG : PolyFm G) :
    PolyFm fun a => .or (F a) (G a) :=
  .cons (.const _) (.append hF hG)

private theorem PolyFm.box {F : α → Fm} (hF : PolyFm F) : PolyFm fun a => .box (F a) :=
  .cons (.const _) hF

private theorem PolyFm.dia {F : α → Fm} (hF : PolyFm F) : PolyFm fun a => .dia (F a) :=
  .cons (.const _) hF

private theorem PolyFm.always {F : α → Fm} (hF : PolyFm F) : PolyFm fun a => always (F a) :=
  .cons (.const _) (PolyFm.and hF (PolyFm.box (.const _)))

private theorem PolyFm.ite {F G : α → Fm} {p : α → Prop} [DecidablePred p]
    (hp : PolyRaw fun a => decide (p a)) (hF : PolyFm F) (hG : PolyFm G) :
    PolyFm fun a => if p a then F a else G a :=
  (PolyRaw.ite_comp hp hF hG).congr fun _ => (apply_ite muTokens _ _ _).symm

private theorem PolyFm.lit {b : α → ℕ} {s : α → Bool} (hb : PolyRaw b) (hs : PolyRaw s) :
    PolyFm fun a => lit (b a) (s a) :=
  (PolyRaw.ite hs (.singleton (.natPair (.const 0) hb))
    (.singleton (.natPair (.const 1) hb))).congr fun a => by
      cases h : s a <;> simp [Internal.lit, muTokens, h]

private theorem PolyFm.allOf {l : α → List κ} {H : α → κ → Fm} (hl : PolyRaw l)
    (hH : PolyFm fun p : α × κ => H p.1 p.2) : PolyFm fun a => allOf (l a) (H a) := by
  refine (PolyRaw.append (.listFlatMap (f := fun a k => Nat.pair 5 0 :: muTokens (H a k)) hl
    (.cons (.const _) hH)) (.const [Nat.pair 4 0])).congr fun a => ?_
  change _ = muTokens (Internal.allOf (l a) (H a))
  induction l a with
  | nil => rfl
  | cons k l ih =>
    rw [List.flatMap_cons, List.append_assoc, ih]
    simp [Internal.allOf, muTokens]

private theorem PolyFm.anyOf {l : α → List κ} {H : α → κ → Fm} (hl : PolyRaw l)
    (hH : PolyFm fun p : α × κ => H p.1 p.2) : PolyFm fun a => anyOf (l a) (H a) := by
  refine (PolyRaw.append (.listFlatMap (f := fun a k => Nat.pair 6 0 :: muTokens (H a k)) hl
    (.cons (.const _) hH)) (.const [Nat.pair 3 0])).congr fun a => ?_
  change _ = muTokens (Internal.anyOf (l a) (H a))
  induction l a with
  | nil => rfl
  | cons k l ih =>
    rw [List.flatMap_cons, List.append_assoc, ih]
    simp [Internal.anyOf, muTokens]

private theorem PolyFm.defines {F G : α → Fm} {b : α → ℕ} (hb : PolyRaw b) (hF : PolyFm F)
    (hG : PolyFm G) : PolyFm fun a => defines (b a) (F a) (G a) :=
  PolyFm.or (PolyFm.and (PolyFm.lit hb (.const _)) hF) (PolyFm.and (PolyFm.lit hb (.const _)) hG)

private theorem PolyFm.iffOf {b c : α → ℕ} (hb : PolyRaw b) (hc : PolyRaw c) :
    PolyFm fun a => iffOf (b a) (c a) :=
  PolyFm.defines hb (PolyFm.lit hc (.const _)) (PolyFm.lit hc (.const _))

private theorem polyRaw_testBit {f g : α → ℕ} (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw fun a => (f a).testBit (g a) :=
  PolyRaw.comp (g := fun p : ℕ × ℕ => p.1.testBit p.2) (.pair hf hg) .testBit

attribute [local fun_prop] polyRaw_testBit

private theorem PolyFm.isNum {n : α → ℕ} {b : α → ℕ → ℕ} {k : α → ℕ}
    (hn : PolyRaw fun a => List.range (n a)) (hb : PolyRaw fun p : α × ℕ => b p.1 p.2)
    (hk : PolyRaw k) : PolyFm fun a => isNum (n a) (b a) (k a) :=
  PolyFm.allOf hn (PolyFm.lit hb (by fun_prop))

private theorem PolyFm.isNotNum {n : α → ℕ} {b : α → ℕ → ℕ} {k : α → ℕ}
    (hn : PolyRaw fun a => List.range (n a)) (hb : PolyRaw fun p : α × ℕ => b p.1 p.2)
    (hk : PolyRaw k) : PolyFm fun a => isNotNum (n a) (b a) (k a) :=
  PolyFm.anyOf hn (PolyFm.lit hb (by fun_prop))

private theorem PolyFm.ltNum {n : α → ℕ} {b c : α → ℕ → ℕ} (hn : PolyRaw fun a => List.range (n a))
    (hb : PolyRaw fun p : α × ℕ => b p.1 p.2) (hc : PolyRaw fun p : α × ℕ => c p.1 p.2) :
    PolyFm fun a => ltNum (n a) (b a) (c a) := by
  have h {d : α → ℕ → ℕ} (hd : PolyRaw fun p : α × ℕ => d p.1 p.2) :
      PolyRaw fun p : (α × ℕ) × ℕ => d p.1.1 p.2 := .comp (.pair (by fun_prop) .snd) hd
  exact PolyFm.anyOf hn (PolyFm.and (PolyFm.lit hb (.const _)) (PolyFm.and
    (PolyFm.lit hc (.const _)) (PolyFm.allOf (.comp (g := fun a => List.range (n a)) .fst hn)
      (PolyFm.ite (by fun_prop) (PolyFm.iffOf (h hb) (h hc)) (.const _)))))

private theorem PolyFm.atMarked {m b : α → ℕ} {s : α → Bool} (hm : PolyRaw m) (hb : PolyRaw b)
    (hs : PolyRaw s) : PolyFm fun a => atMarked (m a) (b a) (s a) :=
  PolyFm.box (PolyFm.or (PolyFm.lit hm (.const _)) (PolyFm.lit hb hs))

private theorem PolyFm.moveFm {n m : α → ℕ} {b : α → ℕ → ℕ} {s : α → ℕ → Bool}
    (hn : PolyRaw fun a => List.range (n a)) (hm : PolyRaw m)
    (hb : PolyRaw fun p : α × ℕ => b p.1 p.2) (hs : PolyRaw fun p : α × ℕ => s p.1 p.2) :
    PolyFm fun a => moveFm (n a) (m a) (b a) (s a) := by
  have h (c : Bool) : PolyFm fun p : α × ℕ => Internal.atMarked (m p.1) (4 * p.2) c :=
    PolyFm.atMarked (by fun_prop) (by fun_prop) (.const c)
  exact PolyFm.and (PolyFm.dia (PolyFm.lit hm (.const _))) (PolyFm.allOf hn (PolyFm.or
    (PolyFm.and (PolyFm.lit hb hs) (h _)) (PolyFm.and (PolyFm.lit hb (.not_comp hs)) (h _))))

private theorem PolyFm.gateFm {g : α → SCVGate} {n j : α → ℕ} (hn : PolyRaw n) (hg : PolyRaw g)
    (hj : PolyRaw j) : PolyFm fun a => gateFm (n a) (g a) (j a) := by
  have h₁ (s : Bool) : PolyFm fun a =>
      Internal.allOf (g a).2 fun b => Internal.lit (4 * b + 1) s :=
    PolyFm.allOf (by fun_prop) (PolyFm.lit (by fun_prop) (.const s))
  have h₂ (s : Bool) : PolyFm fun a =>
      Internal.anyOf (g a).2 fun b => Internal.lit (4 * b + 1) s :=
    PolyFm.anyOf (by fun_prop) (PolyFm.lit (by fun_prop) (.const s))
  have h₃ : PolyRaw fun a => 4 * j a + 1 := by fun_prop
  have h₄ : PolyRaw fun a => 4 * (g a).2.headD 0 + 1 := by fun_prop
  have h₅ : PolyFm fun a => Internal.lit (4 * j a + 1) false := PolyFm.lit h₃ (.const _)
  exact PolyFm.ite (by fun_prop) (PolyFm.ite (by fun_prop) (PolyFm.iffOf h₃ (by fun_prop)) h₅)
    (PolyFm.ite (by fun_prop) (PolyFm.lit h₃ (by fun_prop)) (PolyFm.ite (by fun_prop)
      (PolyFm.ite (by fun_prop) (PolyFm.defines h₃ (PolyFm.lit h₄ (.const _))
        (PolyFm.lit h₄ (.const _))) h₅) (PolyFm.ite (by fun_prop)
          (PolyFm.defines h₃ (h₁ _) (h₂ _)) (PolyFm.ite (by fun_prop)
            (PolyFm.defines h₃ (h₂ _) (h₁ _)) h₅))))

private theorem polyRaw_outAtom {e k : α → ℕ} (he : PolyRaw e) (hk : PolyRaw k) :
    PolyRaw fun a => outAtom (e a) (k a) := by
  unfold outAtom
  fun_prop

attribute [local fun_prop] polyRaw_outAtom

private theorem PolyFm.kindFm {t : α → ℕ} (ht : PolyRaw t) : PolyFm fun a => kindFm (t a) := by
  have h (m : ℕ) (s : Bool) : PolyFm fun _ : α => Internal.atMarked m 3 s := .const _
  exact PolyFm.ite (by fun_prop) (.const _) (PolyFm.ite (by fun_prop) (.const _)
    (PolyFm.ite (by fun_prop) (.const _) (PolyFm.lit (.const _) (by fun_prop))))

private theorem PolyFm.ruleFm {n e t : α → ℕ} (hn : PolyRaw fun a => List.range (n a))
    (hn' : PolyRaw n) (he : PolyRaw e) (ht : PolyRaw t) :
    PolyFm fun a => ruleFm (n a) (e a) (t a) :=
  PolyFm.ite (.or_comp (by fun_prop) (by fun_prop)) (PolyFm.lit (.const _) (by fun_prop))
    (PolyFm.and (PolyFm.and (PolyFm.ltNum hn (by fun_prop) (by fun_prop))
      (PolyFm.ltNum hn (by fun_prop) (by fun_prop))) (PolyFm.kindFm ht))

private theorem PolyFm.localFm {n e : α → ℕ} {C : α → List SCVGate} {x : α → List Bool}
    (hn : PolyRaw fun a => List.range (n a)) (hn' : PolyRaw n) (he : PolyRaw e) (hC : PolyRaw C)
    (hx : PolyRaw x) : PolyFm fun a => localFm (n a) (e a) (C a) (x a) := by
  have hr {δ : Type} [BitstringEncoding δ] : PolyRaw fun p : α × δ => List.range (n p.1) :=
    .comp (g := fun a => List.range (n a)) .fst hn
  have h₃ {δ : Type} [BitstringEncoding δ] : PolyRaw fun _ : δ => List.range 3 := .const _
  exact PolyFm.and (PolyFm.allOf (by fun_prop) (PolyFm.gateFm (by fun_prop) (by fun_prop)
    (by fun_prop))) (PolyFm.and (PolyFm.moveFm hn (.const _) (by fun_prop) (.const _))
      (PolyFm.and (PolyFm.moveFm hn (.const _) (by fun_prop) (.const _))
        (PolyFm.and (PolyFm.allOf hn (PolyFm.moveFm hr (by fun_prop) (by fun_prop) (by fun_prop)))
          (PolyFm.and (PolyFm.allOf hn (PolyFm.or (PolyFm.isNotNum hr (by fun_prop) .snd)
            (PolyFm.and (PolyFm.isNum h₃ (by fun_prop) (.const _))
              (PolyFm.lit (.const _) (by fun_prop)))))
                (PolyFm.or (PolyFm.anyOf hn (PolyFm.isNum hr (by fun_prop) .snd))
                  (PolyFm.allOf (.const _) (PolyFm.or (PolyFm.isNotNum h₃ (by fun_prop) .snd)
                    (PolyFm.ruleFm hr (by fun_prop) (by fun_prop) .snd))))))))

private theorem PolyFm.circuitFm :
    PolyFm fun p : List SCVGate × List Bool => circuitFm p.2.length p.1 p.2 :=
  PolyFm.and (PolyFm.allOf (by fun_prop) (PolyFm.lit (by fun_prop) (.const _)))
    (PolyFm.and (.const _) (PolyFm.always
      (PolyFm.localFm (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop))))

end Tokens

/-! ### The reduction -/

/-- The test whether `C` is a well-formed circuit with at least `2 * n + 3` gates, and the input has
length `n`. -/
private def valid (p : ℕ × List SCVGate × List Bool) : Bool :=
  decide (p.2.2.length = p.1) && (decide (2 * p.2.2.length + 2 < p.2.1.length) &&
    (p.2.1.zipIdx.all fun g => (refs g.1).all fun a => decide (a < g.2)))

private theorem valid_iff {n : ℕ} {C : List SCVGate} {x : List Bool} :
    valid (n, C, x) = true ↔ x.length = n ∧ succDescWellFormed C n := by
  simp only [valid, Bool.and_eq_true, decide_eq_true_eq, succDescWellFormed, wellFormedCircuit_iff]
  refine and_congr_right fun hn => ?_
  subst hn
  refine and_congr Iff.rfl ?_
  simp only [List.all_eq_true, decide_eq_true_eq]
  exact ⟨fun h j g hg => h (g, j) (List.mem_zipIdx_iff_getElem?.mpr hg),
    fun h g hg => h g.2 g.1 (List.mem_zipIdx_iff_getElem?.mp hg)⟩

/-- The tokens of the formula of an instance, or those of `⊥` for an instance that is not valid. -/
private def tokensOf (p : ℕ × List SCVGate × List Bool) : List ℕ :=
  if valid p then muTokens (circuitFm p.2.2.length p.2.1 p.2.2) else muTokens .bot

private theorem polyRaw_tokensOf : PolyRaw tokensOf := by
  have h₁ : PolyRaw valid := by
    unfold valid refs
    fun_prop
  exact .ite h₁ (.comp (g := fun p : List SCVGate × List Bool =>
    muTokens (circuitFm p.2.length p.1 p.2)) .snd PolyFm.circuitFm) (.const _)

private theorem muCalculusSatDec_encode {φ : Fm} :
    muCalculusSatDec (bitEncode (muTokens φ)) = true ↔ φ.Closed ∧ muSat φ := by
  simp [muCalculusSatDec, muDecodeList_muTokens]

private theorem not_muSat_bot : ¬ muSat .bot := fun ⟨_, _, _, h⟩ => h

/-- Succinct Circuit Value has a polynomial-time many-one reduction to satisfiability of the modal
μ-calculus. -/
private theorem polyManyOneRed_succinctCircuitValueDec :
    Cslib.CookLevin.PolyManyOneRed succinctCircuitValueDec muCalculusSatDec := by
  have hc : PolyCanonical (ℕ × List SCVGate × List Bool) := polyCanonical_prod polyCanonical_nat
    (polyCanonical_prod (polyCanonical_list (polyCanonical_prod polyCanonical_nat
      (polyCanonical_list polyCanonical_nat))) (polyCanonical_list polyCanonical_bool))
  have hd : PolyDecodable (ℕ × List SCVGate × List Bool) := polyDecodable_prod polyDecodable_nat
    (polyDecodable_prod (polyDecodable_list (polyDecodable_prod polyDecodable_nat
      (polyDecodable_list polyDecodable_nat))) (polyDecodable_list polyDecodable_bool))
  refine ⟨_, (polyRaw_tokensOf.decodeElim hc hd (muTokens .bot)).comp PHCollapse.polyEncode,
    fun w => Bool.eq_iff_iff.mpr ?_⟩
  rw [succinctCircuitValueDec, Function.comp_apply]
  cases hw : bitDecode (α := ℕ × List SCVGate × List Bool) w with
  | none =>
    rw [Option.elim_none, muCalculusSatDec_encode]
    simp [not_muSat_bot]
  | some i =>
    obtain ⟨n, C, x⟩ := i
    rw [Option.elim_some, tokensOf]
    simp only [decide_eq_true_eq]
    by_cases hv : valid (n, C, x) = true
    · obtain ⟨rfl, hC⟩ := valid_iff.mp hv
      rw [ite_eq_left hv, muCalculusSatDec_encode, muSat, satisfiable_circuitFm_iff hC]
      exact ⟨fun h => ⟨closed_circuitFm, h.2.2⟩, fun h => ⟨rfl, hC, h.2⟩⟩
    · rw [ite_eq_right hv, muCalculusSatDec_encode]
      exact iff_of_false (fun h => hv (valid_iff.mpr ⟨h.1, h.2.1⟩)) fun h => not_muSat_bot h.2

-- Satisfiability of the modal μ-calculus is `EXP`-hard. Every problem in `EXP` has a
-- polynomial-time many-one reduction to it.
theorem polyManyOneRed_muCalculusSatDec {L : DecisionProblem} (hL : L ∈ EXP) :
    Cslib.CookLevin.PolyManyOneRed L muCalculusSatDec :=
  .trans (succinct_circuit_value_exp_complete.2 L hL) polyManyOneRed_succinctCircuitValueDec

end MetaMathlibExt.Complexity.KeyTheorems.MuCalculusEXPTIMEComplete.Internal
