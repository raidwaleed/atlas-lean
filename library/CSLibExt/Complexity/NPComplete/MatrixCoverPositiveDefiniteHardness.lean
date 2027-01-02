/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MatrixCoverPositiveDefiniteDefs
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.MatrixCoverHardness
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Tactic.Ring
import MathlibExt.Computability.TuringMachine.Composition

/-!
# SAT reduces to MATRIX COVER with a positive definite matrix

The reduction composes the reduction from SAT to MATRIX COVER, for matrices that need not be
symmetric, with a map from MATRIX COVER.

For an instance whose matrix `A` is a list of `n` rows of length `n`, with bound `K`, let `S` be
the sum of all entries of `A`. The map sends it to the matrix `A + Aᵀ + (2 S + 1) I` and the bound
`2 K + (2 S + 1) n`. The new matrix has natural number entries and is symmetric. It is positive
definite, because `2 xᵀ A x` is at least `-2 S (xᵀ x)` for every real vector `x`.
For signs `f 0, …, f (n - 1)`, each `1` or `-1`, the new sum is twice the old one plus
`(2 S + 1) n`, since every square `f j * f j` is `1`. So for each choice of signs the old sum is at
most `K` exactly when the new sum is at most the new bound.

Every other decoded instance, and every bit string that does not decode, is sent to the instance
`rejected`, which is malformed: it has `n = 0` and a matrix with one row. The map is computed in
polynomial time by nested loops over the row numbers of `A`.

Source: M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of
NP-Completeness*, W. H. Freeman (1979), p. 282, problem [MS13] MATRIX COVER, comment (not read;
unverified), for the NP-hardness; the map is derived here.
-/

namespace MetaMathlibExt.Complexity.NPComplete.MatrixCoverPositiveDefinite

open BitstringEncoding Finset
open Cslib.Complexity.PolynomialEncoding FrameLoop
open MatrixCover (MatrixCoverInstance MatrixCoverFeasible)

/-- The entry of `A` in row `r` and column `c`, and `0` outside the lists. -/
private def entry (A : List (List ℕ)) (r c : ℕ) : ℕ := (A.getD r []).getD c 0

/-- The number `2 S + 1` for the sum `S` of all entries of `A`. -/
private def shift (A : List (List ℕ)) : ℕ := 2 * A.flatten.sum + 1

/-- The rows of `A + Aᵀ + (2 S + 1) I`, with one row and one column for each row of `A`. -/
private def table (A : List (List ℕ)) : List (List ℕ) :=
  (List.range A.length).map fun r => (List.range A.length).map fun c =>
    entry A r c + entry A c r + if r = c then shift A else 0

/-- The test that the matrix of the instance has `n` rows of length `n`. -/
private def ready (i : MatrixCoverInstance) : Bool :=
  decide (i.2.1.length = i.1) && i.2.1.all fun row => decide (row.length = i.1)

/-- A malformed instance: `n = 0`, but the matrix has one row. -/
private def rejected : MatrixCoverInstance := (0, [[]], (0, 0))

/-- The image of an instance: the matrix `A + Aᵀ + (2 S + 1) I` with the bound
`2 K + (2 S + 1) n` if the test `ready` holds, and `rejected` if it fails. -/
private def convert (i : MatrixCoverInstance) : MatrixCoverInstance :=
  if ready i then (i.1, table i.2.1, (2 * i.2.2.1 + shift i.2.1 * i.1, 2 * i.2.2.2)) else rejected

private theorem ready_iff (i : MatrixCoverInstance) :
    ready i = true ↔ MatrixCover.WellFormed i := by
  simp [ready, MatrixCover.WellFormed]

private theorem polyShift : PolyRaw shift := by
  have h : PolyRaw (fun A : List (List ℕ) => A.flatten.sum) := PolyRaw.flatten.comp PolyRaw.sum
  unfold shift
  fun_prop

private theorem polyTable : PolyRaw table := by
  have hr : PolyRaw (fun A : List (List ℕ) => List.range A.length) := PolyRaw.rangeLength
  have he {α : Type} [BitstringEncoding α] {f g : α → ℕ} {A : α → List (List ℕ)}
      (hA : PolyRaw A) (hf : PolyRaw f) (hg : PolyRaw g) :
      PolyRaw fun a => entry (A a) (f a) (g a) :=
    (hA.getD_comp hf []).getD_comp hg 0
  refine PolyRaw.listMap hr ?_
  refine PolyRaw.listMap (PolyRaw.fst.comp hr) ?_
  have hA : PolyRaw fun p : (List (List ℕ) × ℕ) × ℕ => p.1.1 := PolyRaw.fst.comp PolyRaw.fst
  have h1 : PolyRaw fun p : (List (List ℕ) × ℕ) × ℕ => p.1.2 := PolyRaw.fst.comp PolyRaw.snd
  have h2 : PolyRaw fun p : (List (List ℕ) × ℕ) × ℕ => p.2 := PolyRaw.snd
  exact ((he hA h1 h2).natAdd (he hA h2 h1)).natAdd
    (PolyRaw.ite_comp (PolyRaw.decide_eq h1 h2) (hA.comp polyShift) (PolyRaw.const 0))

private theorem polyConvert : PolyRaw convert := by
  have hn : PolyRaw (fun i : MatrixCoverInstance => i.1) := PolyRaw.fst
  have hA : PolyRaw (fun i : MatrixCoverInstance => i.2.1) := PolyRaw.snd.comp PolyRaw.fst
  have hK : PolyRaw (fun i : MatrixCoverInstance => i.2.2) := PolyRaw.snd.comp PolyRaw.snd
  have hready : PolyRaw ready := by
    refine PolyRaw.and_comp (PolyRaw.decide_eq hA.length_comp hn) ?_
    exact PolyRaw.all_comp hA (PolyRaw.decide_eq PolyRaw.snd.length_comp (PolyRaw.fst.comp hn))
  have hs := hA.comp polyShift
  have ht := hA.comp polyTable
  refine PolyRaw.ite hready ?_ (PolyRaw.const rejected)
  have h1 : PolyRaw (fun i : MatrixCoverInstance => i.2.2.1) := hK.fst_comp
  have h2 : PolyRaw (fun i : MatrixCoverInstance => i.2.2.2) := hK.snd_comp
  exact hn.pair (ht.pair ((((PolyRaw.const 2).natMul h1).natAdd (hs.natMul hn)).pair
    ((PolyRaw.const 2).natMul h2)))

private theorem entry_table {A : List (List ℕ)} {r c : ℕ} (hr : r < A.length) (hc : c < A.length) :
    entry (table A) r c = entry A r c + entry A c r + if r = c then shift A else 0 := by
  simp [entry, table, hr, hc]

private theorem entry_le_sum (A : List (List ℕ)) (n : ℕ) :
    ∑ r ∈ range n, ∑ c ∈ range n, entry A r c ≤ A.flatten.sum := by
  have key (l : List ℕ) (n : ℕ) : ∑ c ∈ range n, l.getD c 0 ≤ l.sum := by
    induction l generalizing n with
    | nil => simp
    | cons a l ih =>
      cases n with
      | zero => simp
      | succ n => simpa [sum_range_succ', add_comm] using ih n
  have rows (B : List (List ℕ)) (m : ℕ) :
      ∑ r ∈ range m, ((B.getD r []).sum) ≤ B.flatten.sum := by
    induction B generalizing m with
    | nil => simp
    | cons b B ih =>
      cases m with
      | zero => simp
      | succ m => simpa [sum_range_succ', add_comm] using ih m
  exact (sum_le_sum fun r _ => key _ n).trans (rows A n)

/-- For signs `f`, the sum for the new matrix is twice the sum for `A` plus `(2 S + 1) n`, where `n`
is the number of rows of `A`. -/
private theorem energy (A : List (List ℕ)) (f : ℕ → ℤ)
    (hf : ∀ j < A.length, f j = 1 ∨ f j = -1) :
    ∑ r ∈ range A.length, ∑ c ∈ range A.length, (entry (table A) r c : ℤ) * f r * f c =
      2 * (∑ r ∈ range A.length, ∑ c ∈ range A.length, (entry A r c : ℤ) * f r * f c) +
        shift A * A.length := by
  have hsq : ∀ j ∈ range A.length, f j * f j = 1 := fun j hj => by
    rcases hf j (mem_range.1 hj) with h | h <;> simp [h]
  have hsplit : ∀ r ∈ range A.length, ∀ c ∈ range A.length,
      (entry (table A) r c : ℤ) * f r * f c = (entry A r c : ℤ) * f r * f c +
        (entry A c r : ℤ) * f c * f r + if r = c then (shift A : ℤ) else 0 := fun r hr c hc => by
    rw [entry_table (mem_range.1 hr) (mem_range.1 hc)]
    split_ifs with h
    · subst h
      push_cast
      linear_combination (shift A : ℤ) * hsq r hr
    · push_cast
      ring
  rw [sum_congr rfl fun r hr => sum_congr rfl fun c hc => hsplit r hr c hc]
  simp only [sum_add_distrib]
  have hdiag : ∑ r ∈ range A.length, ∑ c ∈ range A.length, (if r = c then (shift A : ℤ) else 0) =
      shift A * A.length := by
    rw [sum_congr rfl fun r hr => by rw [sum_ite_eq, ite_eq_left hr]]
    simp [mul_comm]
  rw [sum_comm (f := fun r c => (entry A c r : ℤ) * f c * f r), hdiag]
  ring

/-- The new matrix is positive definite. -/
private theorem posDef_table (n : ℕ) (A : List (List ℕ)) (K : ℕ × ℕ) (hn : A.length = n) :
    (realMatrix (n, table A, K)).PosDef := by
  subst hn
  have hM : ∀ r c : Fin A.length, realMatrix (A.length, table A, K) r c =
      (entry A r c : ℝ) + entry A c r + if r = c then (shift A : ℝ) else 0 := fun r c => by
    change ((entry (table A) r c : ℕ) : ℝ) = _
    rw [entry_table r.2 c.2]
    split_ifs with h h' h' <;> simp_all [Fin.ext_iff]
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun x hx => ?_
  · ext r c
    rw [Matrix.conjTranspose_apply, hM, hM]
    simp [add_comm, eq_comm]
  · have hS : 0 < ∑ j, x j * x j := by
      obtain ⟨j, hj⟩ := Function.ne_iff.1 hx
      exact sum_pos' (fun i _ => mul_self_nonneg _) ⟨j, mem_univ _, mul_self_pos.2 hj⟩
    set S := ∑ j, x j * x j with hSdef
    have hle : ∀ r c, -S ≤ x r * x c := fun r c => by
      have h1 : ∀ j, x j * x j ≤ S := fun j =>
        single_le_sum (f := fun j => x j * x j) (fun i _ => mul_self_nonneg _) (mem_univ j)
      nlinarith [h1 r, h1 c, mul_self_nonneg (x r + x c)]
    have hent : (∑ r : Fin A.length, ∑ c : Fin A.length, (entry A r c : ℝ)) ≤ A.flatten.sum := by
      have := entry_le_sum A A.length
      rw [sum_range] at this
      simp only [sum_range] at this
      exact_mod_cast this
    have hform : star x ⬝ᵥ (realMatrix (A.length, table A, K)).mulVec x =
        2 * (∑ r : Fin A.length, ∑ c : Fin A.length, (entry A r c : ℝ) * (x r * x c)) +
          shift A * S := by
      simp only [dotProduct, Matrix.mulVec, hM, mul_sum, star_trivial]
      have : ∀ r c : Fin A.length, x r * (((entry A r c : ℝ) + entry A c r +
          if r = c then (shift A : ℝ) else 0) * x c) = (entry A r c : ℝ) * (x r * x c) +
          (entry A c r : ℝ) * (x c * x r) + if r = c then (shift A : ℝ) * (x r * x r) else 0 :=
        fun r c => by split_ifs with h <;> [subst h; skip] <;> ring
      simp only [this, sum_add_distrib]
      rw [sum_comm (f := fun r c : Fin A.length => (entry A c r : ℝ) * (x c * x r))]
      simp [hSdef, mul_sum, two_mul, sum_add_distrib]
    rw [hform]
    have hlow : -(A.flatten.sum : ℝ) * S ≤
        ∑ r : Fin A.length, ∑ c : Fin A.length, (entry A r c : ℝ) * (x r * x c) := by
      calc -(A.flatten.sum : ℝ) * S ≤ -(∑ r : Fin A.length, ∑ c : Fin A.length,
              (entry A r c : ℝ)) * S := by nlinarith
        _ = ∑ r : Fin A.length, ∑ c : Fin A.length, (entry A r c : ℝ) * (-S) := by
          simp only [← sum_mul]; ring
        _ ≤ _ := sum_le_sum fun r _ => sum_le_sum fun c _ =>
          mul_le_mul_of_nonneg_left (hle r c) (Nat.cast_nonneg _)
    have : (shift A : ℝ) = 2 * A.flatten.sum + 1 := by simp [shift]
    rw [this]
    linarith

private theorem not_wellFormed_rejected : ¬ WellFormed rejected := by
  simp [WellFormed, MatrixCover.WellFormed, rejected]

private theorem convert_correct (i : MatrixCoverInstance) :
    WellFormed (convert i) ∧ MatrixCoverFeasible (convert i) ↔
      MatrixCover.WellFormed i ∧ MatrixCoverFeasible i := by
  by_cases h : MatrixCover.WellFormed i
  · obtain ⟨n, A, K⟩ := i
    have hn : A.length = n := h.1
    have hw : WellFormed (convert (n, A, K)) := by
      rw [convert, ite_eq_left ((ready_iff _).2 h)]
      exact ⟨⟨by simp [table, hn], by simp [table, hn]⟩, posDef_table n A _ hn⟩
    simp only [hw, h, true_and]
    rw [convert, ite_eq_left ((ready_iff _).2 h)]
    subst hn
    refine exists_congr fun f => and_congr_right fun hf => ?_
    have he := energy A f hf
    simp only [entry] at he
    simp only
    rw [he]
    push_cast
    constructor <;> intro h <;> linarith
  · have hr : ready i = false := by simpa [← ready_iff] using h
    simp [convert, hr, h, not_wellFormed_rejected]

private theorem matrixCoverReduction :
    Cslib.Complexity.PolyManyOneRed MatrixCover.matrixCoverDec matrixCoverPositiveDefiniteDec := by
  have hc := polyCanonical_prod polyCanonical_nat (polyCanonical_prod
    (polyCanonical_list (polyCanonical_list polyCanonical_nat))
    (polyCanonical_prod polyCanonical_nat polyCanonical_nat))
  have hd := polyDecodable_prod polyDecodable_nat (polyDecodable_prod
    (polyDecodable_list (polyDecodable_list polyDecodable_nat))
    (polyDecodable_prod polyDecodable_nat polyDecodable_nat))
  have h := PolyRaw.decodeElim hc hd polyConvert rejected
  refine ⟨_, h.comp KeyTheorems.PHCollapse.polyEncode, fun x => ?_⟩
  rw [Bool.eq_iff_iff, Function.comp_apply]
  unfold MatrixCover.matrixCoverDec matrixCoverPositiveDefiniteDec
  rw [bitDecode_bitEncode]
  cases hx : bitDecode (α := MatrixCoverInstance) x with
  | none => simp [not_wellFormed_rejected]
  | some i =>
    simp only [Option.elim_some, decide_eq_true_eq]
    exact (convert_correct i).symm.trans (@decide_eq_true_iff _ (_)).symm

/-- **SAT reduces to MATRIX COVER with a positive definite matrix.** The reduction is
polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Garey and Johnson (1979), [MS13], comment, which prints
$\ge K$ for the bound $K$ of an instance; the declaration uses $\le K$. -/
public theorem satDec_polyManyOneRed_matrixCoverPositiveDefinite :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec matrixCoverPositiveDefiniteDec :=
  MatrixCover.satDec_polyManyOneRed_matrixCover.trans matrixCoverReduction

end MetaMathlibExt.Complexity.NPComplete.MatrixCoverPositiveDefinite
