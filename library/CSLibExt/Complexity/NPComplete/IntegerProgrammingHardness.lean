/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.IntegerProgrammingDefs
import CSLibExt.Complexity.NPComplete.UnboundedKnapsackHardness
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.Karp.SubsetSumComplete
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.SatVerifierTM
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import MathlibExt.Computability.TuringMachine.Composition

/-!
# SAT reduces to INTEGER PROGRAMMING

`MetaMathlibExt.Complexity.NPComplete.IntegerProgramming.satDec_polyManyOneRed_integerProgramming`
composes reductions from SAT to SUBSET SUM and from SUBSET SUM to UNBOUNDED KNAPSACK with the
following map. Let $(s_1, v_1), \dots, (s_n, v_n)$ be the items (weight, value), $C$ the capacity
and $K$ the target value. The integer program has the unknowns $y_1, \dots, y_n \in \mathbb{Z}$, the
constraints $\sum_j s_j y_j \le C$ and $-y_i \le 0$ for $1 \le i \le n$, and the objective bound
$\sum_j v_j y_j \ge K$. Its solutions are the multiplicities that the knapsack problem asks for.

A bit string that decodes to no knapsack instance is sent to the program that has no unknown and no
constraint and whose objective bound is $0 \ge 1$.

Source: M. R. Garey and D. S. Johnson, *Computers and Intractability* (1979), problem [MP1]
INTEGER PROGRAMMING (not read; unverified), for the hardness result. The map from UNBOUNDED KNAPSACK
is derived here.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.IntegerProgramming

open BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop
open UnboundedKnapsack (UnboundedKnapsackInstance UnboundedKnapsackFeasible unboundedKnapsackDec)

/-- The program that has no unknown and no constraint and whose objective bound is `0 ≥ 1`. -/
private def rejected : IntegerProgrammingInstance := (0, [], [], (1, 0))

/-- The integer program of a knapsack instance: the capacity constraint, the constraints `-yₖ ≤ 0`
for all unknowns, and the total value as the objective, bounded below by the target value. -/
private def program (i : UnboundedKnapsackInstance) : IntegerProgrammingInstance :=
  (i.1.length,
    ((List.range i.1.length).map fun j => ((i.1.getD j (0, 0)).1, 0), (i.2.1, 0)) ::
      (List.range i.1.length).map fun k =>
        ((List.range i.1.length).map fun j => if j = k then (0, 1) else (0, 0), (0, 0)),
    (List.range i.1.length).map fun j => ((i.1.getD j (0, 0)).2, 0), (i.2.2, 0))

private theorem poly_program : PolyRaw program := by
  unfold program
  fun_prop

private theorem dot_range (g : ℕ → ℕ × ℕ) (y : List ℤ) :
    dot ((List.range y.length).map g) y =
      ∑ j ∈ Finset.range y.length, y.getD j 0 * toInt (g j) := by
  induction y generalizing g with
  | nil => simp [dot]
  | cons a y ih =>
    have h := ih fun j => g (j + 1)
    simp only [dot] at h ⊢
    rw [List.length_cons, List.range_succ_eq_map, Finset.sum_range_succ']
    simp only [List.map_cons, List.map_map, List.zipWith_cons_cons, List.sum_cons,
      Function.comp_def, Nat.succ_eq_add_one, List.getD_cons_succ, List.getD_cons_zero, h]
    ring

private theorem dot_unit (y : List ℤ) {k : ℕ} (hk : k < y.length) :
    dot ((List.range y.length).map fun j => if j = k then (0, 1) else (0, 0)) y = -y.getD k 0 := by
  rw [dot_range, Finset.sum_eq_single_of_mem k (Finset.mem_range.mpr hk)]
  · simp [toInt]
  · intro j _ hj
    simp [toInt, hj]

/-- The dot product of the tuple with the entries `f j`, for `j` below the length of `m`, with the
tuple `m` of natural numbers. -/
private theorem dot_cast (f : ℕ → ℕ) (m : List ℕ) :
    dot ((List.range m.length).map fun j => (f j, 0)) (m.map fun k : ℕ => (k : ℤ)) =
      ((∑ j ∈ Finset.range m.length, m.getD j 0 * f j : ℕ) : ℤ) := by
  have h := dot_range (fun j => (f j, 0)) (m.map fun k : ℕ => (k : ℤ))
  rw [List.length_map] at h
  rw [h, Nat.cast_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj := Finset.mem_range.mp hj
  simp [toInt, hj]

private theorem program_correct (i : UnboundedKnapsackInstance) :
    WellFormed (program i) ∧ IntegerProgrammingFeasible (program i) ↔
      UnboundedKnapsackFeasible i := by
  have wf : WellFormed (program i) := by simp [WellFormed, program]
  rw [and_iff_right wf]
  constructor
  · rintro ⟨y, hy, hX, hB⟩
    simp only [program, List.mem_cons, List.mem_map, List.mem_range, forall_eq_or_imp,
      forall_exists_index, and_imp, forall_apply_eq_imp_iff₂] at hy hX hB
    have nonneg : ∀ z ∈ y, 0 ≤ z := by
      intro z hz
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hz
      have h := hX.2 k (hy ▸ hk)
      rw [← hy, dot_unit y hk, List.getD_eq_getElem _ _ hk] at h
      simpa [toInt] using h
    obtain ⟨m, rfl⟩ : ∃ m : List ℕ, y = m.map fun k : ℕ => (k : ℤ) :=
      ⟨y.map Int.toNat, by
        rw [List.map_map]
        exact (List.map_id y).symm.trans (List.map_congr_left fun z hz =>
          (Int.toNat_of_nonneg (nonneg z hz)).symm)⟩
    rw [List.length_map] at hy
    rw [← hy, dot_cast] at hB
    have hC := hX.1
    rw [← hy, dot_cast] at hC
    refine ⟨m, hy, ?_, ?_⟩
    · rw [← hy]; simpa [toInt, ← Nat.cast_sum, ← Nat.cast_mul] using hC
    · rw [← hy]; simpa [toInt, ← Nat.cast_sum, ← Nat.cast_mul] using hB
  · rintro ⟨m, hm, hC, hK⟩
    refine ⟨m.map fun k : ℕ => (k : ℤ), by simpa [program] using hm, ?_, ?_⟩
    · simp only [program, List.mem_cons, List.mem_map, List.mem_range, forall_eq_or_imp,
        forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
      constructor
      · rw [← hm, dot_cast, hm]
        simpa [toInt] using (Nat.cast_le (α := ℤ)).mpr hC
      · intro k hk
        have hk' : k < (m.map fun k : ℕ => (k : ℤ)).length := by simpa [hm] using hk
        have h := dot_unit _ hk'
        rw [List.length_map, hm] at h
        rw [h, List.getD_eq_getElem _ _ hk']
        simp [toInt]
    · simp only [program]
      rw [← hm, dot_cast, hm]
      simpa [toInt] using (Nat.cast_le (α := ℤ)).mpr hK

private theorem unboundedKnapsack_reduction :
    Cslib.Complexity.PolyManyOneRed unboundedKnapsackDec integerProgrammingDec := by
  have hc := polyCanonical_prod
    (polyCanonical_list (polyCanonical_prod polyCanonical_nat polyCanonical_nat))
    (polyCanonical_prod polyCanonical_nat polyCanonical_nat)
  have hd := polyDecodable_prod
    (polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat))
    (polyDecodable_prod polyDecodable_nat polyDecodable_nat)
  have h := PolyRaw.decodeElim hc hd poly_program rejected
  refine ⟨_, h.comp KeyTheorems.PHCollapse.polyEncode, fun x => ?_⟩
  have hr : ¬ IntegerProgrammingFeasible rejected := by
    rintro ⟨y, -, -, h⟩
    simp [rejected, dot, toInt] at h
  rw [Bool.eq_iff_iff, Function.comp_apply]
  unfold unboundedKnapsackDec integerProgrammingDec
  cases bitDecode (α := UnboundedKnapsackInstance) x with
  | none => simp [hr]
  | some i => simp [← program_correct i]

/-- **SAT reduces to INTEGER PROGRAMMING.** The reduction is polynomial-time and preserves the
decision on every bit string.

For the underlying NP-hardness result: Garey and Johnson (1979), [MP1]; Karp (1972); Borosh and
Treybig (1976); Papadimitriou (1981). -/
public theorem satDec_polyManyOneRed_integerProgramming :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec integerProgrammingDec :=
  ((Cslib.Complexity.Karp.subsetSumDec_npHard _
    Cslib.Complexity.SatVerifier.Machine.satDec_mem_NP).trans
      UnboundedKnapsack.subsetSumDec_polyManyOneRed_unboundedKnapsack).trans
        unboundedKnapsack_reduction

end MetaMathlibExt.Complexity.NPComplete.IntegerProgramming
