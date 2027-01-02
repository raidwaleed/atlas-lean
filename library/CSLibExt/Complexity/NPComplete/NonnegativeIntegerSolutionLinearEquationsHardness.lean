/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.NonnegativeIntegerSolutionLinearEquationsDefs
import CSLibExt.Complexity.NPComplete.UnboundedKnapsackHardness
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.Karp.SubsetSumComplete
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.SatVerifierTM
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import MathlibExt.Computability.TuringMachine.Composition

/-!
# SAT reduces to NON-NEGATIVE INTEGER SOLUTION OF LINEAR EQUATIONS

`satDec_polyManyOneRed_nonnegativeIntegerSolutionLinearEquations`, in the namespace of the problem,
composes reductions from SAT to SUBSET SUM and from SUBSET SUM to UNBOUNDED KNAPSACK with the
following map. Let $(s_1, v_1), \dots, (s_n, v_n)$ be the items (weight, value), $C$ the capacity
and $K$ the target value. The system has the unknowns $y_1, \dots, y_n, u, w \in \mathbb{N}$ and the
two equations $\sum_j s_j y_j + u = C$ and $\sum_j v_j y_j - w = K$. In a solution, $u$ is the
unused capacity and $w$ the excess over the target value, so the possible $y_1, \dots, y_n$ are the
multiplicities that the knapsack problem asks for.

A bit string that decodes to no knapsack instance is sent to the system without unknowns whose only
equation is $0 = 1$.

Source: M. R. Garey and D. S. Johnson, *Computers and Intractability* (1979), problem [MP1]
INTEGER PROGRAMMING, comment (not read; unverified), for the hardness result. The map from
UNBOUNDED KNAPSACK is derived here.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.NonnegativeIntegerSolutionLinearEquations

open BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop
open IntegerProgramming (toInt dot)
open UnboundedKnapsack (UnboundedKnapsackInstance UnboundedKnapsackFeasible unboundedKnapsackDec)

/-- The system without unknowns whose only equation is `0 = 1`. -/
private def rejected : NonnegativeIntegerSolutionLinearEquationsInstance := (0, [([], (1, 0))])

/-- The two equations of a knapsack instance. The last two unknowns are the unused capacity and the
excess over the target value. -/
private def system (i : UnboundedKnapsackInstance) :
    NonnegativeIntegerSolutionLinearEquationsInstance :=
  (i.1.length + 2,
    [(i.1.map (fun p => (p.1, 0)) ++ [(1, 0), (0, 0)], (i.2.1, 0)),
      (i.1.map (fun p => (p.2, 0)) ++ [(0, 0), (0, 1)], (i.2.2, 0))])

private theorem poly_system : PolyRaw system := by
  unfold system
  fun_prop

/-- The dot product of the tuple of the values of `f` on the items `l`, followed by the tuple `c`,
with the tuple `m` of natural numbers, as long as `l`, followed by the tuple `t`. -/
private theorem dot_append (f : ℕ × ℕ → ℕ) (c : List (ℕ × ℕ)) (t : List ℕ) :
    ∀ (l : List (ℕ × ℕ)) (m : List ℕ), m.length = l.length →
      dot (l.map (fun p => (f p, 0)) ++ c) ((m ++ t).map fun k : ℕ => (k : ℤ)) =
        ((∑ j ∈ Finset.range l.length, m.getD j 0 * f (l.getD j (0, 0)) : ℕ) : ℤ) +
          dot c (t.map fun k : ℕ => (k : ℤ))
  | [], [], _ => by simp
  | p :: l, a :: m, h => by
    have ih := dot_append f c t l m (by simpa using h)
    simp only [dot] at ih ⊢
    rw [List.length_cons, Finset.sum_range_succ']
    simp only [List.map_cons, List.cons_append, List.zipWith_cons_cons, List.sum_cons, ih,
      List.getD_cons_succ, List.getD_cons_zero]
    push_cast [toInt]
    ring

private theorem system_correct (i : UnboundedKnapsackInstance) :
    WellFormed (system i) ∧ NonnegativeIntegerSolutionLinearEquationsFeasible (system i) ↔
      UnboundedKnapsackFeasible i := by
  have wf : WellFormed (system i) := by simp [WellFormed, system]
  rw [and_iff_right wf]
  have key (m : List ℕ) (hm : m.length = i.1.length) (u w : ℕ) :
      (∀ p ∈ (system i).2, dot p.1 ((m ++ [u, w]).map fun k : ℕ => (k : ℤ)) = toInt p.2) ↔
        (∑ j ∈ Finset.range i.1.length, m.getD j 0 * (i.1.getD j (0, 0)).1) + u = i.2.1 ∧
          ∑ j ∈ Finset.range i.1.length, m.getD j 0 * (i.1.getD j (0, 0)).2 = i.2.2 + w := by
    simp only [system, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
      dot_append (fun p => p.1) _ _ _ _ hm, dot_append (fun p => p.2) _ _ _ _ hm]
    generalize ∑ j ∈ Finset.range i.1.length, m.getD j 0 * (i.1.getD j (0, 0)).1 = a
    generalize ∑ j ∈ Finset.range i.1.length, m.getD j 0 * (i.1.getD j (0, 0)).2 = b
    simp [dot, toInt]
    omega
  constructor
  · rintro ⟨y, hy, hX⟩
    have hy : y.length = i.1.length + 2 := hy
    obtain ⟨u, w, ht⟩ : ∃ u w, y.drop i.1.length = [u, w] :=
      List.length_eq_two.mp (by rw [List.length_drop]; omega)
    have hm : (y.take i.1.length).length = i.1.length := by rw [List.length_take]; omega
    rw [← List.take_append_drop i.1.length y, ht, key _ hm] at hX
    exact ⟨_, hm, by omega, by omega⟩
  · rintro ⟨m, hm, hC, hK⟩
    obtain ⟨u, hu⟩ := Nat.exists_eq_add_of_le hC
    obtain ⟨w, hw⟩ := Nat.exists_eq_add_of_le hK
    exact ⟨m ++ [u, w], by simp [system, hm], (key m hm u w).mpr ⟨hu.symm, hw⟩⟩

private theorem unboundedKnapsack_reduction : Cslib.Complexity.PolyManyOneRed
    unboundedKnapsackDec nonnegativeIntegerSolutionLinearEquationsDec := by
  have hc := polyCanonical_prod
    (polyCanonical_list (polyCanonical_prod polyCanonical_nat polyCanonical_nat))
    (polyCanonical_prod polyCanonical_nat polyCanonical_nat)
  have hd := polyDecodable_prod
    (polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat))
    (polyDecodable_prod polyDecodable_nat polyDecodable_nat)
  have h := PolyRaw.decodeElim hc hd poly_system rejected
  refine ⟨_, h.comp KeyTheorems.PHCollapse.polyEncode, fun x => ?_⟩
  have hr : ¬ NonnegativeIntegerSolutionLinearEquationsFeasible rejected := by
    rintro ⟨y, -, h⟩
    simp [rejected, dot, toInt] at h
  rw [Bool.eq_iff_iff, Function.comp_apply]
  unfold unboundedKnapsackDec nonnegativeIntegerSolutionLinearEquationsDec
  cases bitDecode (α := UnboundedKnapsackInstance) x with
  | none => simp [hr]
  | some i => simp [← system_correct i]

/-- **SAT reduces to NON-NEGATIVE INTEGER SOLUTION OF LINEAR EQUATIONS.** The reduction is
polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Garey and Johnson (1979), [MP1], comment; Sahni (1974);
Borosh and Treybig (1976). -/
public theorem satDec_polyManyOneRed_nonnegativeIntegerSolutionLinearEquations :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec nonnegativeIntegerSolutionLinearEquationsDec :=
  ((Cslib.Complexity.Karp.subsetSumDec_npHard _
    Cslib.Complexity.SatVerifier.Machine.satDec_mem_NP).trans
      UnboundedKnapsack.subsetSumDec_polyManyOneRed_unboundedKnapsack).trans
        unboundedKnapsack_reduction

end MetaMathlibExt.Complexity.NPComplete.NonnegativeIntegerSolutionLinearEquations
