/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.QuadraticProgrammingDefs
import CSLibExt.Complexity.NPComplete.ZeroOneILPHardness
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import MathlibExt.Computability.TuringMachine.Composition

/-!
# SAT reduces to QUADRATIC PROGRAMMING

`satDec_polyManyOneRed_quadraticProgramming`, in the namespace of the problem, composes the
reduction from SAT to 0-1 INTEGER PROGRAMMING with the following map.

Let a well-formed 0-1 program with at least one row ask for $x \in \{0, 1\}^n$ with
$\sum_j a_{rj} x_j \le b_r$ for every row $r$. The quadratic program has $n$ rational unknowns
$y_j$, the same rows as constraints, the constraints $y_j \le 1$ and $-y_j \le 0$ for every $j$, and
asks for $\sum_j (y_j^2 - y_j) \ge 0$. No term of this sum is positive for $0 \le y_j \le 1$, so in
a solution every term is $0$ and every $y_j$ is $0$ or $1$.

A well-formed 0-1 program without rows is feasible and is sent to the quadratic program with no
unknown, no constraint and the bound $0$, which is feasible too. A malformed 0-1 program, and a bit
string that decodes to no 0-1 program, are sent to the program with no unknown and no constraint
that asks for $0 \ge 1$.

Source: M. R. Garey and D. S. Johnson, *Computers and Intractability* (1979), problem [MP2]
QUADRATIC PROGRAMMING (not read; unverified), for the hardness result. The map from 0-1 INTEGER
PROGRAMMING is derived here.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.QuadraticProgramming

open BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop
open ZeroOneILP (ZeroOneILPInstance ZeroOneILPFeasible zeroOneILPDec)

/-- The program with no unknown and no constraint that asks for `0 ≥ 1`. -/
private def rejected : QuadraticProgrammingInstance := (0, [], [], [], ((1, 0), 1))

/-- The code of the tuple of length `m` whose entry at position `j` is the integer coded by `q`
if `j = k`, and `0` otherwise. -/
private def unitRow (m k : ℕ) (q : ℕ × ℕ) : List RatCode :=
  (List.range m).map fun j => if j = k then (q, 1) else ((0, 0), 1)

/-- The quadratic program with `m` unknowns `yⱼ`, the constraints `x · y ≤ b` for the pairs `(x, b)`
of `R`, the constraints `yₖ ≤ 1` and `-yₖ ≤ 0`, and the bound `∑ⱼ (yⱼ² - yⱼ) ≥ 0`.
The rows of `R` are kept as they are; the description is meant for rows with `m` coefficients. -/
private def box (m : ℕ) (R : List (List (ℕ × ℕ) × (ℕ × ℕ))) : QuadraticProgrammingInstance :=
  (m, R.map (fun p => (p.1.map fun q => (q, 1), (p.2, 1))) ++
      ((List.range m).map (fun k => (unitRow m k (1, 0), ((1, 0), 1))) ++
        (List.range m).map fun k => (unitRow m k (0, 1), ((0, 0), 1))),
    (List.range m).map fun _ => ((1, 0), 1), (List.range m).map fun _ => ((0, 1), 1), ((0, 0), 1))

open Classical in
/-- The map on 0-1 programs. For a well-formed program, the image has as many unknowns as the
first row has entries, or none if there is no row; a malformed program goes to `rejected`. -/
private noncomputable def program (i : ZeroOneILPInstance) : QuadraticProgrammingInstance :=
  if ZeroOneILP.WellFormed i then box (i.2.1.headD []).length (i.2.1.zip i.2.2) else rejected

private theorem poly_program : PolyRaw program := by
  classical
  have test : PolyRaw fun i : ZeroOneILPInstance => decide (ZeroOneILP.WellFormed i) := by
    refine PolyRaw.congr (f := fun i : ZeroOneILPInstance =>
      decide (i.2.1.length = i.2.2.length ∧ i.2.1.all fun r => r.length = i.1)) (by fun_prop)
        fun i => decide_eq_decide.mpr ?_
    simp [ZeroOneILP.WellFormed]
  have hzip : PolyRaw fun i : ZeroOneILPInstance => i.2.1.zip i.2.2 :=
    (by fun_prop : PolyRaw fun i : ZeroOneILPInstance => (i.2.1, i.2.2)).comp PolyRaw.zip
  unfold program box unitRow rejected
  fun_prop

private theorem ratVal_unitRow {m : ℕ} (k : Fin m) (q : ℕ × ℕ) (y : Fin m → ℚ) :
    ∑ j : Fin m, ratVal ((unitRow m k q).getD j ((0, 0), 1)) * y j = ((q.1 : ℚ) - q.2) * y k := by
  rw [Finset.sum_eq_single k]
  · simp [unitRow, ratVal]
  · intro j _ hj
    simp [unitRow, ratVal, Fin.val_ne_of_ne hj]
  · simp

private theorem wellFormed_box {m : ℕ} {R : List (List (ℕ × ℕ) × (ℕ × ℕ))}
    (h : ∀ p ∈ R, p.1.length = m) : WellFormed (box m R) := by
  refine ⟨?_, by simp [box], by simp [box], by simp [box], by simp [box], by simp [box]⟩
  intro xb hxb
  simp only [box, List.mem_append, List.mem_map, List.mem_range] at hxb
  have unit (k : ℕ) (q : ℕ × ℕ) : (unitRow m k q).length = m ∧ ∀ r ∈ unitRow m k q, 0 < r.2 := by
    refine ⟨by simp [unitRow], fun r hr => ?_⟩
    obtain ⟨j, -, rfl⟩ := List.mem_map.mp hr
    split_ifs <;> simp
  rcases hxb with ⟨p, hp, rfl⟩ | ⟨k, -, rfl⟩ | ⟨k, -, rfl⟩
  · refine ⟨(List.length_map _).trans (h p hp), fun r hr => ?_, by simp⟩
    obtain ⟨q, -, rfl⟩ := List.mem_map.mp hr
    simp
  · exact ⟨(unit k _).1, (unit k _).2, by simp⟩
  · exact ⟨(unit k _).1, (unit k _).2, by simp⟩

/-- The program `box m R` is feasible if and only if some `y` with entries `0` and `1` satisfies the
constraints of `R`, where a missing coefficient counts as `0` and coefficients after the first `m`
are ignored. -/
private theorem feasible_box {m : ℕ} {R : List (List (ℕ × ℕ) × (ℕ × ℕ))} :
    QuadraticProgrammingFeasible (box m R) ↔
      ∃ y : Fin m → ℚ, (∀ j, y j = 0 ∨ y j = 1) ∧ ∀ p ∈ R,
        ∑ j : Fin m, (((p.1.getD j (0, 0)).1 : ℚ) - (p.1.getD j (0, 0)).2) * y j ≤
          (p.2.1 : ℚ) - p.2.2 := by
  have row (p : List (ℕ × ℕ) × (ℕ × ℕ)) (y : Fin m → ℚ) :
      ∑ j : Fin m, ratVal ((p.1.map fun q => (q, 1)).getD j ((0, 0), 1)) * y j =
        ∑ j : Fin m, (((p.1.getD j (0, 0)).1 : ℚ) - (p.1.getD j (0, 0)).2) * y j := by
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [List.getD_map (d := (0, 0)) (f := fun q : ℕ × ℕ => (q, 1))]
    simp [ratVal]
  have objective (y : Fin m → ℚ) :
      ∑ j : Fin m,
        (ratVal (((List.range m).map fun _ => ((1, 0), 1)).getD j ((0, 0), 1)) * y j ^ 2 +
          ratVal (((List.range m).map fun _ => ((0, 1), 1)).getD j ((0, 0), 1)) * y j) =
          ∑ j : Fin m, (y j ^ 2 - y j) := by
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [ratVal, sub_eq_add_neg]
  have unfolded : QuadraticProgrammingFeasible (box m R) ↔
      ∃ y : Fin m → ℚ, (∀ xb ∈ R.map (fun p => (p.1.map fun q => (q, 1), (p.2, 1))) ++
        ((List.range m).map (fun k => (unitRow m k (1, 0), ((1, 0), 1))) ++
          (List.range m).map fun k => (unitRow m k (0, 1), ((0, 0), 1))),
        ∑ j : Fin m, ratVal (xb.1.getD j ((0, 0), 1)) * y j ≤ ratVal xb.2) ∧
        ratVal ((0, 0), 1) ≤ ∑ j : Fin m,
          (ratVal (((List.range m).map fun _ => ((1, 0), 1)).getD j ((0, 0), 1)) * y j ^ 2 +
            ratVal (((List.range m).map fun _ => ((0, 1), 1)).getD j ((0, 0), 1)) * y j) :=
    Iff.rfl
  rw [unfolded]
  simp only [List.forall_mem_append, List.forall_mem_map, List.mem_range, row, objective]
  refine exists_congr fun y => ⟨?_, ?_⟩
  · rintro ⟨⟨hR, hu, hl⟩, hB⟩
    have upper (k : Fin m) : y k ≤ 1 := by
      have h := hu k k.2
      rw [ratVal_unitRow] at h
      simpa [ratVal] using h
    have lower (k : Fin m) : 0 ≤ y k := by
      have h := hl k k.2
      rw [ratVal_unitRow] at h
      simpa [ratVal] using h
    have nonpos : ∀ j ∈ Finset.univ, y j ^ 2 - y j ≤ 0 := fun j _ => by
      nlinarith [upper j, lower j]
    have zero := (Finset.sum_eq_zero_iff_of_nonpos nonpos).mp
      (le_antisymm (Finset.sum_nonpos nonpos) (by simpa [ratVal] using hB))
    refine ⟨fun j => ?_, fun p hp => by simpa [ratVal] using hR p hp⟩
    have h : y j * (y j - 1) = 0 := by linarith [zero j (Finset.mem_univ j)]
    exact (mul_eq_zero.mp h).imp_right sub_eq_zero.mp
  · rintro ⟨h01, hR⟩
    refine ⟨⟨fun p hp => by simpa [ratVal] using hR p hp, fun k hk => ?_, fun k hk => ?_⟩, ?_⟩
    · rw [ratVal_unitRow ⟨k, hk⟩]
      rcases h01 ⟨k, hk⟩ with h | h <;> simp [h, ratVal]
    · rw [ratVal_unitRow ⟨k, hk⟩]
      rcases h01 ⟨k, hk⟩ with h | h <;> simp [h, ratVal]
    · rw [Finset.sum_eq_zero fun j _ => by rcases h01 j with h | h <;> simp [h]]
      simp [ratVal]

private theorem not_feasible_rejected : ¬ QuadraticProgrammingFeasible rejected := by
  rintro ⟨y, -, h⟩
  norm_num [rejected, ratVal] at h

private theorem program_correct (i : ZeroOneILPInstance) :
    WellFormed (program i) ∧ QuadraticProgrammingFeasible (program i) ↔
      ZeroOneILP.WellFormed i ∧ ZeroOneILPFeasible i := by
  unfold program
  split_ifs with hw
  swap
  · exact iff_of_false (fun h => not_feasible_rejected h.2) fun h => hw h.1
  rw [and_iff_right hw]
  obtain ⟨n, A, b⟩ := i
  obtain ⟨hl, hn⟩ := hw
  simp only at hl hn ⊢
  rcases A with _ | ⟨a, A⟩
  · obtain rfl : b = [] := List.length_eq_zero_iff.mp hl.symm
    refine iff_of_true ⟨wellFormed_box (by simp), feasible_box.mpr ⟨fun _ => 0, by simp, by simp⟩⟩
      ⟨List.replicate n false, by simp, by simp⟩
  have ha : ((a :: A).headD []).length = n := hn a List.mem_cons_self
  simp only [ha]
  generalize a :: A = A at hl hn
  rw [and_iff_right (wellFormed_box fun p hp => hn _ (List.of_mem_zip hp).1), feasible_box]
  have row (x : List Bool) (r : ℕ) (hr : r < A.length) :
      (∑ j ∈ Finset.range n, ((((A.getD r []).getD j (0, 0)).1 : ℤ) -
        (((A.getD r []).getD j (0, 0)).2 : ℤ)) * (if x.getD j false then (1 : ℤ) else 0)) ≤
          ((b.getD r (0, 0)).1 : ℤ) - ((b.getD r (0, 0)).2 : ℤ) ↔
      ∑ j : Fin n, (((A[r].getD j (0, 0)).1 : ℚ) - (A[r].getD j (0, 0)).2) *
        (if x.getD j false then (1 : ℚ) else 0) ≤
          ((b[r]'(hl ▸ hr)).1 : ℚ) - (b[r]'(hl ▸ hr)).2 := by
    rw [List.getD_eq_getElem _ _ hr, List.getD_eq_getElem _ _ (hl ▸ hr), Finset.sum_range,
      ← Int.cast_le (R := ℚ)]
    push_cast
    rfl
  constructor
  · rintro ⟨y, h01, hR⟩
    have hy (j : Fin n) :
        y j =
          if (List.ofFn fun j : Fin n => decide (y j = 1)).getD j false then (1 : ℚ) else 0 := by
      rcases h01 j with h | h <;> simp [h]
    refine ⟨List.ofFn fun j : Fin n => decide (y j = 1), by simp, fun r hr => ?_⟩
    refine (row _ r hr).mpr ?_
    simp only [← hy]
    have hz : r < (A.zip b).length := by simpa [← hl] using hr
    simpa using hR _ (List.getElem_mem hz)
  · rintro ⟨x, -, hx⟩
    refine ⟨fun j => if x.getD j false then 1 else 0,
      fun j => by dsimp only; split_ifs <;> simp, fun p hp => ?_⟩
    obtain ⟨r, hr, rfl⟩ := List.mem_iff_getElem.mp hp
    have hr' : r < A.length := by simpa [← hl] using hr
    simpa using (row x r hr').mp (hx r hr')

private theorem zeroOneILP_reduction :
    Cslib.Complexity.PolyManyOneRed zeroOneILPDec quadraticProgrammingDec := by
  have hq := polyCanonical_prod polyCanonical_nat polyCanonical_nat
  have hq' := polyDecodable_prod polyDecodable_nat polyDecodable_nat
  have hc := polyCanonical_prod polyCanonical_nat
    (polyCanonical_prod (polyCanonical_list (polyCanonical_list hq)) (polyCanonical_list hq))
  have hd := polyDecodable_prod polyDecodable_nat
    (polyDecodable_prod (polyDecodable_list (polyDecodable_list hq')) (polyDecodable_list hq'))
  have h := PolyRaw.decodeElim hc hd poly_program rejected
  refine ⟨_, h.comp KeyTheorems.PHCollapse.polyEncode, fun x => ?_⟩
  rw [Bool.eq_iff_iff, Function.comp_apply]
  unfold zeroOneILPDec quadraticProgrammingDec
  cases bitDecode (α := ZeroOneILPInstance) x with
  | none => simp [not_feasible_rejected]
  | some i => simp [← program_correct i]

/-- **SAT reduces to QUADRATIC PROGRAMMING.** The reduction is polynomial-time and preserves the
decision on every bit string.

For the underlying NP-hardness result: Garey and Johnson (1979), [MP2]; Sahni (1974); Vavasis
(1990). -/
public theorem satDec_polyManyOneRed_quadraticProgramming :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec quadraticProgrammingDec :=
  ZeroOneILP.satDec_polyManyOneRed_zeroOneILP.trans zeroOneILP_reduction

end MetaMathlibExt.Complexity.NPComplete.QuadraticProgramming
