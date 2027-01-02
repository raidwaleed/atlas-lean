/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.HPFoldingDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases

/-!
# Protein folding in the square lattice belongs to NP

The certificate lists the coordinates of the residues as pairs of natural numbers. Translation
makes the coordinates of a folding nonnegative and at most twice the string length. The verifier
places a residue without an entry at the origin and ignores additional entries. It compares every
two residues to check that the sites form a self-avoiding walk, and counts its H-H contacts.
-/

namespace MetaMathlibExt.Complexity.NPComplete.HPFolding

open MetaMathlibExt BitstringEncoding StatMech.Lattice
open Cslib.Complexity.PolynomialEncoding FrameLoop Cslib.Complexity.PolyTimeKit

private abbrev Pair := ℕ × ℕ

/-! ### The verifier -/

-- In each coordinate one of the two truncated differences is zero, so the sum is the `ℓ¹` distance.
private def near (p q : Pair) : Bool :=
  decide (p.1 - q.1 + (q.1 - p.1) + (p.2 - q.2) + (q.2 - p.2) = 1)

-- The contacts of the walk with sites `a`, each listed once.
private def pairs (s : List Bool) (a : List Pair) : List Pair :=
  (List.range s.length ×ˢ List.range s.length).filter fun e =>
    decide (e.1 + 1 < e.2) && s.getD e.1 false && s.getD e.2 false &&
      near (a.getD e.1 0) (a.getD e.2 0)

private def check (q : HPFoldingInstance × List Pair) : Bool :=
  ((List.range q.1.1.length).all fun i => (List.range q.1.1.length).all fun j =>
    (!decide (q.2.getD i 0 = q.2.getD j 0) || decide (i = j)) &&
      (!decide (j = i + 1) || near (q.2.getD i 0) (q.2.getD j 0))) &&
    !decide ((pairs q.1.1 q.2).length < q.1.2)

private theorem polyCheck : PolyRaw check := by
  unfold check pairs near
  simp only [SProd.sprod, List.product]
  fun_prop

/-! ### Correctness -/

private def walk (s : List Bool) (a : List Pair) : Fin s.length → Site 2 :=
  fun i => ![((a.getD i 0).1 : ℤ), ((a.getD i 0).2 : ℤ)]

private theorem near_iff {s : List Bool} {a : List Pair} (i j : Fin s.length) :
    near (a.getD i 0) (a.getD j 0) = true ↔
      (hypercubicLattice 2).Adj (walk s a i) (walk s a j) := by
  simp only [near, decide_eq_true_eq, hypercubicLattice_adj, Fin.sum_univ_two, walk,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  omega

private theorem card_contacts (s : List Bool) (a : List Pair) :
    (contacts 2 s (walk s a)).card = (pairs s a).length := by
  classical
  rw [← Finset.card_map (Fin.valEmbedding.prodMap Fin.valEmbedding), pairs,
    ← List.toFinset_card_of_nodup ((List.nodup_range.product List.nodup_range).filter _)]
  congr 1
  ext ⟨i, j⟩
  constructor <;> intro h
  · obtain ⟨⟨i, j⟩, he, hij⟩ := Finset.mem_map.mp h
    cases hij
    simpa [contacts, ← near_iff, -hypercubicLattice_adj, and_assoc] using he
  · simp only [List.mem_toFinset, List.mem_filter, List.mem_product, List.mem_range] at h
    obtain ⟨⟨hi, hj⟩, he⟩ := h
    refine Finset.mem_map.mpr ⟨(⟨i, hi⟩, ⟨j, hj⟩), ?_, rfl⟩
    simpa [contacts, ← near_iff, -hypercubicLattice_adj, hi, hj, and_assoc] using he

private theorem check_iff {s : List Bool} {k : ℕ} {a : List Pair} : check ((s, k), a) = true ↔
    IsFolding 2 s (walk s a) ∧ k ≤ (contacts 2 s (walk s a)).card := by
  have inj (i j : Fin s.length) : walk s a i = walk s a j ↔ a.getD i 0 = a.getD j 0 := by
    simp [walk, Prod.ext_iff]
  simp [check, card_contacts, IsFolding, Function.Injective, Fin.forall_iff, inj, ← near_iff,
    ← imp_iff_not_or, forall_and, -hypercubicLattice_adj]

-- Translation preserves the contacts. For the empty string the origin is immaterial.
private theorem complete {s : List Bool} {k n : ℕ} (hn : s.length ≤ n)
    {f : Fin s.length → Site 2} (hf : IsFolding 2 s f) (hk : k ≤ (contacts 2 s f).card) :
    ∃ a, check ((s, k), a) = true ∧ (bitEncode a).length ≤ n * (12 * n + 3) := by
  let o : Site 2 := if h : 0 < s.length then f ⟨0, h⟩ else 0
  have dist (i : Fin s.length) (j : Fin 2) : (f i j - o j).natAbs ≤ i.val := by
    obtain ⟨i, hi⟩ := i
    induction i with
    | zero => simp [o, hi]
    | succ i ih =>
      have h := ih (by omega)
      have ha := hf.2 ⟨i, by omega⟩ ⟨i + 1, hi⟩ rfl
      rw [hypercubicLattice_adj, Fin.sum_univ_two] at ha
      fin_cases j <;> simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one] at * <;> omega
  let u (i : Fin s.length) (j : Fin 2) := (f i j - o j + s.length).toNat
  have hu (i : Fin s.length) (j : Fin 2) : (u i j).size ≤ 2 * n := by
    have := dist i j
    exact (size_le_self _).trans (by dsimp only [u]; omega)
  let a := List.ofFn fun i => (u i 0, u i 1)
  have he (i : Fin s.length) (j : Fin 2) : walk s a i j = f i j - o j + s.length := by
    have h := dist i j
    fin_cases j <;> simp [walk, a, u] at h ⊢ <;> omega
  have ha (i j : Fin s.length) : (hypercubicLattice 2).Adj (walk s a i) (walk s a j) ↔
      (hypercubicLattice 2).Adj (f i) (f j) := by
    simp only [hypercubicLattice_adj, he, add_sub_add_right_eq_sub, sub_sub_sub_cancel_right]
  refine ⟨a, check_iff.mpr ⟨⟨fun i j h => hf.1 (funext fun l => ?_), fun i j h =>
    (ha i j).mpr (hf.2 i j h)⟩, hk.trans (Finset.card_le_card fun e h => ?_)⟩, ?_⟩
  · have := congrFun h l
    simp only [he] at this
    omega
  · simpa only [contacts, Finset.mem_filter, ha] using h
  · refine (length_bitEncode_list_le (m := 6 * n + 1) fun p hp => ?_).trans
      (Nat.mul_le_mul (by simpa [a] using hn) (by omega))
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hp
    rw [BinaryNatEncoding.bitEncode_pair_nat_length]
    linarith [hu i 0, hu i 1]

/-- **PROTEIN FOLDING IN THE 2D HP MODEL belongs to NP.** A yes-instance has a polynomially
bounded certificate checkable in polynomial time. -/
public theorem hpFolding2D_mem_NP :
    hpFoldingDec 2 ∈ Cslib.Complexity.NP := by
  have cn := polyCanonical_nat
  have dn := polyDecodable_nat
  refine mem_NP_of_polyRaw (P := HPFoldingFeasible 2)
    (polyCanonical_prod (polyCanonical_list polyCanonical_bool) cn)
    (polyDecodable_prod (polyDecodable_list polyDecodable_bool) dn)
    (polyCanonical_list (polyCanonical_prod cn cn)) (polyDecodable_list (polyDecodable_prod dn dn))
    (fun x => ?_) polyCheck (fun _ _ h => ⟨_, check_iff.mp h⟩)
    (Polynomial.X * (12 * Polynomial.X + 3)) fun i ⟨f, hf, hk⟩ => ?_
  · cases h : bitDecode (α := HPFoldingInstance) x <;> simp [hpFoldingDec, h]
  · simpa using complete (decoded_fst_list_length_le (bitDecode_bitEncode i)) hf hk

end MetaMathlibExt.Complexity.NPComplete.HPFolding
