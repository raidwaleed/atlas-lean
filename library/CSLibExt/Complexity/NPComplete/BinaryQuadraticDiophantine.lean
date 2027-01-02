/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.BinaryQuadraticDiophantineDefs
public import CSLibExt.Computability.CookLevin
import CSLibExt.Complexity.NPComplete.QuadraticDiophantineEquationsHardness
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.PolynomialEncoding.LogTwoCeil
import MathlibExt.Computability.TuringMachine.Composition

/-!
# SAT reduces to binary quadratic Diophantine equations

In the positive-witness equation `a x² + b y = c`, substitute `x = u + 1` and `y = v + 1`.
The expanded polynomial has six signed coefficients and ranges over nonnegative `u` and `v`.
-/

namespace MetaMathlibExt.Complexity.NPComplete.BinaryQuadraticDiophantine

open QuadraticDiophantineEquations
open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyEncode)
open Cslib.Complexity.PolynomialEncoding
open FrameLoop (polyDecodable_nat polyDecodable_prod)

private def shifted (i : QuadraticDiophantineEquationsInstance) :
    BinaryQuadraticDiophantineInstance :=
  let (a, b, c) := i
  ((a, 0), (0, 0), (0, 0), (a + a, 0), (b, 0), (a + b, c))

private theorem shifted_iff (i : QuadraticDiophantineEquationsInstance) :
    QuadraticDiophantineEquationsFeasible i ↔ BinaryQuadraticDiophantineFeasible (shifted i) := by
  have equation (u v : ℕ) : eval (shifted i) u v = 0 ↔
      i.1 * (u + 1) ^ 2 + i.2.1 * (v + 1) = i.2.2 := by
    have expand : eval (shifted i) u v =
        ((i.1 * (u + 1) ^ 2 + i.2.1 * (v + 1) : ℕ) : ℤ) - i.2.2 := by
      simp [eval, shifted, intOf]
      ring
    rw [expand, sub_eq_zero, Nat.cast_inj]
  constructor
  · rintro ⟨x, y, hx, hy, h⟩
    refine ⟨x - 1, y - 1, (equation _ _).2 ?_⟩
    rwa [show x - 1 + 1 = x by omega, show y - 1 + 1 = y by omega]
  · rintro ⟨u, v, h⟩
    exact ⟨u + 1, v + 1, Nat.succ_pos _, Nat.succ_pos _, (equation u v).1 h⟩

private def reject : BinaryQuadraticDiophantineInstance :=
  ((0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0))

private theorem reject_infeasible : ¬ BinaryQuadraticDiophantineFeasible reject := by
  simp [BinaryQuadraticDiophantineFeasible, reject, eval, intOf]

private def translate (i : QuadraticDiophantineEquationsInstance) :
    BinaryQuadraticDiophantineInstance :=
  if 0 < i.1 ∧ 0 < i.2.1 ∧ 0 < i.2.2 then shifted i else reject

private theorem translate_iff (i : QuadraticDiophantineEquationsInstance) :
    WellFormed i ∧ QuadraticDiophantineEquationsFeasible i ↔
      BinaryQuadraticDiophantineFeasible (translate i) := by
  by_cases h : 0 < i.1 ∧ 0 < i.2.1 ∧ 0 < i.2.2
  · simpa [WellFormed, translate, h] using shifted_iff i
  · simp [WellFormed, translate, h, reject_infeasible]

private theorem polyRaw_translate : PolyRaw translate := by
  have a : PolyRaw (fun i : QuadraticDiophantineEquationsInstance => i.1) := PolyRaw.fst
  have b : PolyRaw (fun i : QuadraticDiophantineEquationsInstance => i.2.1) := PolyRaw.snd_fst
  have c : PolyRaw (fun i : QuadraticDiophantineEquationsInstance => i.2.2) := PolyRaw.snd_snd
  have z : PolyRaw (fun _ : QuadraticDiophantineEquationsInstance => (0 : ℕ)) := PolyRaw.const 0
  have zz := z.pair z
  have hs : PolyRaw shifted :=
    (a.pair z).pair (zz.pair (zz.pair (((a.natAdd a).pair z).pair
      ((b.pair z).pair ((a.natAdd b).pair c)))))
  have pos := PolyRaw.boolOp Bool.and ((z.pair a).comp PolyRaw.natLt)
    (PolyRaw.boolOp Bool.and ((z.pair b).comp PolyRaw.natLt) ((z.pair c).comp PolyRaw.natLt))
  exact (pos.ite hs (PolyRaw.const reject)).congr fun i => by simp [translate]

/-- **SAT reduces to BINARY QUADRATIC DIOPHANTINE EQUATIONS.** The reduction is polynomial-time
and preserves the decision on every bit string.

For the underlying NP-hardness result: Lagarias (1979), Theorem 1.2(ii); Manders and Adleman
(1978); Garey and Johnson (1979), [AN8] (the special form). -/
public theorem satDec_polyManyOneRed_binaryQuadraticDiophantine :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec binaryQuadraticDiophantineDec := by
  refine Cslib.Complexity.PolyManyOneRed.trans
    satDec_polyManyOneRed_quadraticDiophantineEquations ?_
  refine ⟨fun w => bitEncode ((bitDecode w).elim reject translate), ?_, fun w => ?_⟩
  · have hc := polyCanonical_prod polyCanonical_nat
      (polyCanonical_prod polyCanonical_nat polyCanonical_nat)
    have hd := polyDecodable_prod polyDecodable_nat
      (polyDecodable_prod polyDecodable_nat polyDecodable_nat)
    exact (PolyRaw.decodeElim hc hd polyRaw_translate reject).comp polyEncode
  · cases hw : bitDecode (α := QuadraticDiophantineEquationsInstance) w with
    | none => simp [quadraticDiophantineEquationsDec, binaryQuadraticDiophantineDec, hw,
        bitDecode_bitEncode, reject_infeasible]
    | some i =>
      simp only [quadraticDiophantineEquationsDec, binaryQuadraticDiophantineDec, hw,
        Option.elim_some, bitDecode_bitEncode]
      exact decide_eq_decide.mpr (translate_iff i)

end MetaMathlibExt.Complexity.NPComplete.BinaryQuadraticDiophantine
