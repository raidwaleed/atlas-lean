/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.TantrixRotationPuzzleThreeTwoColorsDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryNatGcd
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier

/-!
# Two-color Tantrix rotation puzzles belong to NP

The verifier checks that the decoded board has distinct positions, that each color sequence
is a rotation of a tile in the two-color set, and that the witness lists one rotation per tile.
For each of the six directions it checks that every pair of neighbors in that direction
agrees on the shared edge. Given a well-formed board and a solution, reducing its rotations
modulo six gives an accepted witness whose encoding uses at most seven bits per tile.
-/

namespace MetaMathlibExt.Complexity.NPComplete.TantrixRotationPuzzleThreeTwoColors

open MetaMathlibExt BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.TantrixRotationPuzzle
open Cslib.Complexity.PolynomialEncoding FrameLoop

private def distinct (i : TantrixRotationPuzzleInstance) : Bool :=
  decide (i.map Prod.fst).Nodup

private def legal (colors : List ℕ) : Bool :=
  decide (colors ∈ tileSetTwo.flatMap fun s => (List.range 6).map s.rotate)

-- Interpret an out-of-range rotation code as the identity.
private def turn (r : ℕ) : ℕ := if r < 6 then r else 0

private abbrev agree (i : TantrixRotationPuzzleInstance) (rs : List ℕ) (e j k : ℕ) : Prop :=
  let a := i.getD j ((0, 0), [])
  let b := i.getD k ((0, 0), [])
  (b.1.1 : ℤ) = a.1.1 + (edgeDir e).1 → (b.1.2 : ℤ) = a.1.2 + (edgeDir e).2 →
    colorAt a.2 (turn (rs.getD j 0)) e = colorAt b.2 (turn (rs.getD k 0)) ((e + 3) % 6)

private def verify (z : TantrixRotationPuzzleInstance × List ℕ) : Bool :=
  distinct z.1 && z.1.all (fun t => legal t.2) && decide (z.1.length = z.2.length) &&
  (List.range 6).all fun e => (List.range z.1.length).all fun j =>
    (List.range z.1.length).all fun k => decide (agree z.1 z.2 e j k)

private theorem verify_iff (i : TantrixRotationPuzzleInstance) (rs : List ℕ) :
    verify (i, rs) = true ↔ WellFormedTwo i ∧ i.length = rs.length ∧
      ∀ e < 6, ∀ j < i.length, ∀ k < i.length, agree i rs e j k := by
  simp only [verify, distinct, legal, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq,
    List.mem_flatMap, List.mem_map, List.mem_range, WellFormedTwo, and_assoc]
  simp only [eq_comm]

attribute [local fun_prop] BinaryNatGcd.mod2

private theorem polyVerify : PolyRaw verify := by
  unfold verify distinct legal
  simp only [← List.dedup_eq_self]
  refine PolyRaw.and_comp (by fun_prop) ?_
  -- For a fixed direction the two parts of each signed offset are constants.
  have offset (x y : ℕ) (d : ℤ) : ((y : ℤ) = x + d) ↔ y + (-d).toNat = x + d.toNat := by
    omega
  generalize List.range 6 = dirs
  induction dirs with
  | nil => exact PolyRaw.const true
  | cons e dirs ih =>
    simp only [List.all_cons]
    refine PolyRaw.and_comp ?_ ih
    simp only [agree, offset, decide_implies, dite_eq_ite, colorAt, turn]
    fun_prop

/-- **The two-color Tantrix rotation puzzle (2-TRP) belongs to NP.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem twoColor_mem_NP :
    twoColorDec ∈ Cslib.Complexity.NP := by
  have hc := polyCanonical_list polyCanonical_nat
  have hd := polyDecodable_list polyDecodable_nat
  refine mem_NP_of_polyRaw (P := fun i => WellFormedTwo i ∧ TantrixRotationPuzzleFeasible i)
    (polyCanonical_list (polyCanonical_prod
      (polyCanonical_prod polyCanonical_nat polyCanonical_nat) hc))
    (polyDecodable_list (polyDecodable_prod
      (polyDecodable_prod polyDecodable_nat polyDecodable_nat) hd))
    hc hd ?_ polyVerify ?_ (Polynomial.X * Polynomial.C 7) ?_
  · intro x
    cases hx : bitDecode (α := TantrixRotationPuzzleInstance) x <;> simp [twoColorDec, hx]
  · intro i rs hv
    obtain ⟨h, -, good⟩ := (verify_iff i rs).mp hv
    exact ⟨h, fun j => turn (rs.getD j 0), fun j hj k hk e he => good e he j hj k hk⟩
  · rintro i ⟨h, rot, good⟩
    let rs := List.ofFn fun j : Fin i.length => rot j.val % 6
    have hl : rs.length = i.length := List.length_ofFn
    refine ⟨rs, (verify_iff i rs).mpr ⟨h, hl.symm, ?_⟩, ?_⟩
    · have hr (j : ℕ) (hj : j < i.length) : turn (rs.getD j 0) = rot j % 6 := by
        rw [List.getD_eq_getElem _ _ (by omega)]
        simp only [rs, List.getElem_ofFn, turn, Nat.mod_lt _ (by decide : 0 < 6), ↓reduceIte]
      intro e he j hj k hk h₁ h₂
      rw [hr j hj, hr k hk]
      simpa only [colorAt, Nat.add_mod_mod] using good j hj k hk e he h₁ h₂
    · refine (PolyRaw.length_encode_list_le rs 3 ?_).trans ?_
      · intro r hr
        obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hr
        rw [BinaryNatEncoding.length_bitEncode, Nat.size_le]
        exact (Nat.mod_lt _ (by decide : 0 < 6)).trans_le (by decide)
      · rw [hl, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C]
        exact Nat.mul_le_mul_right 7 (PolyRaw.length_le_encode_list i)

end MetaMathlibExt.Complexity.NPComplete.TantrixRotationPuzzleThreeTwoColors
