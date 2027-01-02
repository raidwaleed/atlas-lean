/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.DeadlockPotentialDefs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.DensestKSubgraph.Internal.Hardness.Reduction
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith

/-!
# SAT reduces to DEADLOCK POTENTIAL

This module proves `satDec_polyManyOneRed_deadlockPotential` through INDEPENDENT-SET, rather than
by the transformation from 3SAT in the cited source.

For a graph with vertices `0, …, n - 1` and edge list `E`, and a target size `k`, there are
`n + 2` processes, one per vertex and two more that meet no edge. There is one counting resource
with bound `n + k + 2` and one resource with bound `1` per edge. Every process has three steps:

1. acquire one unit of the counting resource and the resource of every edge at its vertex;
2. acquire `n + 1` further units of the counting resource;
3. release everything.

The partial schedule is empty. In a deadlocked schedule no process waits at its third step, so the
resources in use are those held by the set `A` of processes waiting at their second step. The edge
resources make `A` independent, and the counting resource blocks the second step exactly when
`A` has at least `k + 2` elements. Conversely, a largest set of processes that contains a given
independent set and whose first steps fit together is a deadlocked schedule.

Source:
D. S. Johnson, "The NP-completeness column: an ongoing guide", Journal of Algorithms 4(3)
(1983), 286-300, doi:10.1016/0196-6774(83)90028-7, problem DEADLOCK POTENTIAL;
T. Minoura, "Deadlock avoidance revisited", Journal of the ACM 29(4) (1982), 1023-1048,
doi:10.1145/322344.322351.
-/

namespace MetaMathlibExt.Complexity.NPComplete.DeadlockPotential

open BitstringEncoding ComplexityTheory
open Cslib.Complexity Cslib.Complexity.Karp Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.PolynomialEncoding.StreamScan
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.DensestKSubgraph.Internal.CliqueCorrect
open Cslib.Complexity.DensestKSubgraph.Internal.CliqueReduction (isPolyTime_cliqueToDensest)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyEncode)

/-! ### Resource usage by process -/

/-- The amount of resource `j` that process `p` holds after its first `c` steps. -/
private def held (i : DeadlockPotentialInstance) (p c j : ℕ) : ℤ :=
  ∑ k ∈ Finset.range c, alloc i p k j

private theorem usage_append (i : DeadlockPotentialInstance) (σ τ : List ℕ) {t : ℕ}
    (ht : t ≤ σ.length) (j : ℕ) : usage i (σ ++ τ) t j = usage i σ t j := by
  refine Finset.sum_congr rfl fun s hs => ?_
  have hs' : s < σ.length := (Finset.mem_range.mp hs).trans_le ht
  rw [List.getD_append _ _ _ _ hs', List.take_append_of_le_length hs'.le]

private theorem usage_length (i : DeadlockPotentialInstance) {N : ℕ} (σ : List ℕ)
    (hσ : ∀ p ∈ σ, p < N) (j : ℕ) :
    usage i σ σ.length j = ∑ p ∈ Finset.range N, held i p (σ.count p) j := by
  induction σ using List.reverseRecOn with
  | nil => simp [usage, held]
  | append_singleton σ q ih =>
    have hq : q < N := hσ q (by simp)
    have hstep : usage i (σ ++ [q]) (σ ++ [q]).length j =
        usage i σ σ.length j + alloc i q (σ.count q) j := by
      rw [List.length_append, List.length_singleton, usage, Finset.sum_range_succ, ← usage,
        usage_append i σ [q] le_rfl]
      simp
    have hterm (p : ℕ) : held i p ((σ ++ [q]).count p) j =
        held i p (σ.count p) j + if p = q then alloc i q (σ.count q) j else 0 := by
      by_cases h : p = q
      · subst h
        simp [held, Finset.sum_range_succ]
      · simp [h, Ne.symm h]
    rw [hstep, ih fun p hp => hσ p (by simp [hp])]
    simp only [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_range, hq, ite_true]

private theorem usage_eq (i : DeadlockPotentialInstance) {N : ℕ} {σ : List ℕ}
    (hσ : ∀ p ∈ σ, p < N) {t : ℕ} (ht : t ≤ σ.length) (j : ℕ) :
    usage i σ t j = ∑ p ∈ Finset.range N, held i p ((σ.take t).count p) j := by
  have h := usage_append i (σ.take t) (σ.drop t) (t := t) (by simp [ht]) j
  have h' := usage_length i (σ.take t) (fun p hp => hσ p (List.mem_of_mem_take hp)) j
  rw [List.length_take_of_le ht] at h'
  rw [List.take_append_drop] at h
  rw [h, h']

/-! ### Processes that acquire twice and then release -/

/-- Every process `p` acquires `H p`, then the same amounts `W` as every other process, and then
releases both; alone, it stays within the bounds. -/
private structure ThreeStep (i : DeadlockPotentialInstance) (H : ℕ → ℕ → ℤ) (W : ℕ → ℤ) :
    Prop where
  len : ∀ p < numProcesses i, procLength i p = 3
  first : ∀ p < numProcesses i, ∀ j < numResources i, alloc i p 0 j = H p j
  second : ∀ p < numProcesses i, ∀ j < numResources i, alloc i p 1 j = W j
  third : ∀ p < numProcesses i, ∀ j < numResources i, alloc i p 2 j = -(H p j + W j)
  nonneg : ∀ p j, 0 ≤ H p j
  nonneg' : ∀ j, 0 ≤ W j
  fits : ∀ p < numProcesses i, ∀ j < numResources i, H p j + W j ≤ bound i j

namespace ThreeStep

variable {i : DeadlockPotentialInstance} {H : ℕ → ℕ → ℤ} {W : ℕ → ℤ}

private theorem held_eq (h : ThreeStep i H W) {p j : ℕ} (hp : p < numProcesses i)
    (hj : j < numResources i) :
    held i p 0 j = 0 ∧ held i p 1 j = H p j ∧ held i p 2 j = H p j + W j ∧ held i p 3 j = 0 := by
  simp [held, Finset.sum_range_succ, h.first p hp j hj, h.second p hp j hj, h.third p hp j hj]

private theorem legal_alone (h : ThreeStep i H W) {p : ℕ} (hp : p < numProcesses i) :
    IsLegal i (List.replicate (procLength i p) p) := by
  have hmem : ∀ q ∈ List.replicate (procLength i p) p, q < numProcesses i := fun q hq =>
    (List.eq_of_mem_replicate hq) ▸ hp
  refine ⟨hmem, fun q hq => ?_, fun t ht j hj => ?_⟩
  · rw [List.count_replicate]
    split_ifs with he
    · rw [beq_iff_eq] at he
      rw [he]
    · exact Nat.zero_le _
  · rw [List.length_replicate, h.len p hp] at ht
    obtain ⟨ht1, ht3⟩ := Finset.mem_Icc.mp ht
    obtain ⟨-, h1, h2, h3⟩ := h.held_eq hp hj
    have hu : usage i (List.replicate (procLength i p) p) t j = held i p t j := by
      rw [usage_eq i hmem (by rw [List.length_replicate, h.len p hp]; exact ht3), h.len p hp,
        List.take_replicate, min_eq_left ht3,
        Finset.sum_eq_single p (fun q hq hne => ?_) (fun hn => (hn (Finset.mem_range.mpr hp)).elim),
        List.count_replicate_self]
      rw [List.count_replicate, ite_eq_right (by simpa using Ne.symm hne)]
      exact (h.held_eq (Finset.mem_range.mp hq) hj).1
    have hH := h.nonneg p j
    have hW := h.nonneg' j
    have hf := h.fits p hp j hj
    rw [hu]
    interval_cases t
    · rw [h1]; constructor <;> linarith
    · rw [h2]; constructor <;> linarith
    · rw [h3]; constructor <;> linarith

private theorem feasible_iff (h : ThreeStep i H W) (hS : i.2.2 = []) :
    DeadlockPotentialFeasible i ↔ ∃ A ⊆ Finset.range (numProcesses i), A.Nonempty ∧
      (∀ j < numResources i, ∑ p ∈ A, H p j ≤ bound i j) ∧
      ∃ j < numResources i, bound i j < W j + ∑ p ∈ A, H p j := by
  classical
  constructor
  · rintro ⟨T, hd⟩
    rw [hS, List.nil_append] at hd
    obtain ⟨⟨hmem, hcnt, hleg⟩, ⟨p₀, hp₀, hlt⟩, hblk⟩ := hd
    have hbd : ∀ j < numResources i, usage i T T.length j ≤ bound i j := fun j hj => by
      rcases Nat.eq_zero_or_pos T.length with h0 | h0
      · simp [h0, usage, bound]
      · exact (hleg _ (Finset.mem_Icc.mpr ⟨h0, le_rfl⟩) j hj).2
    have hno : ∀ p < numProcesses i, T.count p ≠ 2 := fun p hp hc => by
      obtain ⟨j, hj, hb⟩ := hblk p hp (by rw [h.len p hp, hc]; norm_num)
      rw [hc, h.third p hp j hj] at hb
      linarith [hbd j hj, h.nonneg p j, h.nonneg' j]
    have huse : ∀ j < numResources i, usage i T T.length j =
        ∑ p ∈ (Finset.range (numProcesses i)).filter (T.count · = 1), H p j := fun j hj => by
      rw [usage_length i T hmem j, Finset.sum_filter]
      refine Finset.sum_congr rfl fun p hp => ?_
      have hp := Finset.mem_range.mp hp
      obtain ⟨h0, h1, -, h3⟩ := h.held_eq hp hj
      have hc := hcnt p hp
      rw [h.len p hp] at hc
      have hc2 := hno p hp
      generalize T.count p = c at *
      interval_cases c <;> simp_all
    have hne : ((Finset.range (numProcesses i)).filter (T.count · = 1)).Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty] at hemp
      have h1 : T.count p₀ ≠ 1 := fun hc => by
        have : p₀ ∈ (Finset.range (numProcesses i)).filter (T.count · = 1) := by simp [hp₀, hc]
        simp [hemp] at this
      have h2 := hno p₀ hp₀
      have h0 : T.count p₀ = 0 := by
        rw [h.len p₀ hp₀] at hlt
        omega
      obtain ⟨j, hj, hb⟩ := hblk p₀ hp₀ hlt
      rw [h0, h.first p₀ hp₀ j hj, huse j hj, hemp, Finset.sum_empty] at hb
      linarith [h.fits p₀ hp₀ j hj, h.nonneg' j]
    refine ⟨_, Finset.filter_subset _ _, hne, fun j hj => huse j hj ▸ hbd j hj, ?_⟩
    obtain ⟨p, hp⟩ := hne
    obtain ⟨hp, hc⟩ := Finset.mem_filter.mp hp
    have hp := Finset.mem_range.mp hp
    obtain ⟨j, hj, hb⟩ := hblk p hp (by rw [h.len p hp, hc]; norm_num)
    rw [hc, h.second p hp j hj, huse j hj] at hb
    exact ⟨j, hj, hb⟩
  · rintro ⟨A₀, hsub₀, hne₀, hfit₀, j₀, hj₀, hblk₀⟩
    obtain ⟨A, hA, hmax⟩ := Finset.exists_max_image
      ((Finset.range (numProcesses i)).powerset.filter fun A => A₀ ⊆ A ∧
        ∀ j < numResources i, ∑ p ∈ A, H p j ≤ bound i j) Finset.card
      ⟨A₀, by simp only [Finset.mem_filter, Finset.mem_powerset]; exact ⟨hsub₀, le_rfl, hfit₀⟩⟩
    simp only [Finset.mem_filter, Finset.mem_powerset] at hA hmax
    obtain ⟨hsub, hA₀, hfit⟩ := hA
    have hmem : ∀ p ∈ A.toList, p < numProcesses i := fun p hp =>
      Finset.mem_range.mp (hsub (Finset.mem_toList.mp hp))
    have hcount (p : ℕ) : A.toList.count p = if p ∈ A then 1 else 0 := by
      simp [A.nodup_toList.count]
    have huse : ∀ j < numResources i,
        ∑ p ∈ Finset.range (numProcesses i), held i p (A.toList.count p) j = ∑ p ∈ A, H p j :=
      fun j hj => by
        rw [← Finset.sum_subset hsub fun p hp hn => by
          rw [hcount, ite_eq_right hn, (h.held_eq (Finset.mem_range.mp hp) hj).1]]
        refine Finset.sum_congr rfl fun p hp => ?_
        rw [hcount, ite_eq_left hp, (h.held_eq (Finset.mem_range.mp (hsub hp)) hj).2.1]
    refine ⟨A.toList, ?_⟩
    rw [hS, List.nil_append]
    refine ⟨⟨hmem, fun p hp => ?_, fun t ht j hj => ?_⟩, ?_, fun p hp _ => ?_⟩
    · rw [h.len p hp, hcount]
      split_ifs <;> norm_num
    · rw [usage_eq i hmem (Finset.mem_Icc.mp ht).2]
      have hterm : ∀ p ∈ Finset.range (numProcesses i),
          0 ≤ held i p ((A.toList.take t).count p) j ∧
            held i p ((A.toList.take t).count p) j ≤ held i p (A.toList.count p) j :=
        fun p hp => by
          obtain ⟨h0, h1, -⟩ := h.held_eq (Finset.mem_range.mp hp) hj
          have hle := (List.take_sublist t A.toList).count_le p
          have hle' : A.toList.count p ≤ 1 := by rw [hcount]; split_ifs <;> norm_num
          have hH := h.nonneg p j
          generalize (A.toList.take t).count p = c at *
          generalize A.toList.count p = d at *
          interval_cases d <;> interval_cases c <;> simp_all
      exact ⟨Finset.sum_nonneg fun p hp => (hterm p hp).1,
        (Finset.sum_le_sum fun p hp => (hterm p hp).2).trans
          ((huse j hj).trans_le (hfit j hj))⟩
    · obtain ⟨p, hp⟩ := hne₀
      have hp' := Finset.mem_range.mp (hsub₀ hp)
      refine ⟨p, hp', ?_⟩
      rw [h.len p hp', hcount, ite_eq_left (hA₀ hp)]
      norm_num
    · simp only [usage_length i _ hmem]
      by_cases hpA : p ∈ A
      · refine ⟨j₀, hj₀, ?_⟩
        rw [huse j₀ hj₀, hcount, ite_eq_left hpA, h.second p hp j₀ hj₀]
        exact hblk₀.trans_le (add_le_add_right
          (Finset.sum_le_sum_of_subset_of_nonneg hA₀ fun q _ _ => h.nonneg q j₀) _)
      · by_contra hcon
        push Not at hcon
        have hle := hmax (insert p A) ⟨Finset.insert_subset (Finset.mem_range.mpr hp) hsub,
          hA₀.trans (Finset.subset_insert p A), fun j hj => by
            have := hcon j hj
            rwa [huse j hj, hcount, ite_eq_right hpA, h.first p hp j hj,
              ← Finset.sum_insert (f := fun q => H q j) hpA] at this⟩
        rw [Finset.card_insert_of_notMem hpA] at hle
        omega

end ThreeStep

/-! ### The instance of a graph -/

private abbrev Edges := List (ℕ × ℕ)

/-- Whether `v` is an endpoint of `e`. -/
private def touches (v : ℕ) (e : ℕ × ℕ) : Bool := decide (v = e.1) || decide (v = e.2)

/-- The process of vertex `v`: acquire, acquire more of the counting resource, release. -/
private def process (n : ℕ) (E : Edges) (v : ℕ) : List (List (ℕ × ℕ)) :=
  [(1, 0) :: E.map fun e => if touches v e = true then (1, 0) else (0, 0),
    (n + 1, 0) :: E.map fun _ => (0, 0),
    (0, n + 2) :: E.map fun e => if touches v e = true then (0, 1) else (0, 0)]

/-- The instance for a graph on `n` vertices with edge list `E` and target size `k`. -/
private def graphInstance (n : ℕ) (E : Edges) (k : ℕ) : DeadlockPotentialInstance :=
  ((n + k + 2) :: E.map fun _ => 1, (List.range (n + 2)).map (process n E), [])

/-- What the first step of process `v` acquires. -/
private def firstNeed (E : Edges) (v : ℕ) : ℕ → ℤ
  | 0 => 1
  | q + 1 => if touches v (E.getD q (0, 0)) = true then 1 else 0

/-- What the second step of every process acquires. -/
private def secondNeed (n : ℕ) : ℕ → ℤ
  | 0 => n + 1
  | _ + 1 => 0

section Instance

variable {n k : ℕ} {E : Edges}

private theorem resources_eq : numResources (graphInstance n E k) = E.length + 1 := by
  simp [numResources, graphInstance]

private theorem processes_eq : numProcesses (graphInstance n E k) = n + 2 := by
  simp [numProcesses, graphInstance]

private theorem bound_zero : bound (graphInstance n E k) 0 = n + k + 2 := by
  simp [bound, graphInstance]

private theorem bound_succ {q : ℕ} (hq : q < E.length) :
    bound (graphInstance n E k) (q + 1) = 1 := by
  simp [bound, graphInstance, hq]

private theorem process_eq {p : ℕ} (hp : p < n + 2) :
    (graphInstance n E k).2.1.getD p [] = process n E p := by
  simp [graphInstance, hp]

private theorem threeStep : ThreeStep (graphInstance n E k) (firstNeed E) (secondNeed n) where
  len p hp := by
    rw [processes_eq] at hp
    rw [procLength, process_eq hp]
    rfl
  first p hp j hj := by
    rw [processes_eq] at hp
    rw [resources_eq] at hj
    rw [alloc, process_eq hp]
    cases j with
    | zero => simp [process, firstNeed]
    | succ q =>
      have hq : q < E.length := by omega
      cases ht : touches p E[q] <;> simp [process, firstNeed, hq, ht]
  second p hp j hj := by
    rw [processes_eq] at hp
    rw [resources_eq] at hj
    rw [alloc, process_eq hp]
    cases j with
    | zero => simp [process, secondNeed]
    | succ q => simp [process, secondNeed, show q < E.length by omega]
  third p hp j hj := by
    rw [processes_eq] at hp
    rw [resources_eq] at hj
    rw [alloc, process_eq hp]
    cases j with
    | zero => simp [process, firstNeed, secondNeed]; ring
    | succ q =>
      have hq : q < E.length := by omega
      cases ht : touches p E[q] <;> simp [process, firstNeed, secondNeed, hq, ht]
  nonneg p j := by
    cases j with
    | zero => simp [firstNeed]
    | succ q => simp only [firstNeed]; split_ifs <;> simp
  nonneg' j := by
    cases j with
    | zero => simp only [secondNeed]; positivity
    | succ q => simp [secondNeed]
  fits p hp j hj := by
    rw [resources_eq] at hj
    cases j with
    | zero => rw [bound_zero, firstNeed, secondNeed]; linarith [Int.natCast_nonneg k]
    | succ q =>
      rw [bound_succ (by omega), firstNeed, secondNeed]
      split_ifs <;> simp

private theorem graph_wellFormed : WellFormed (graphInstance n E k) := by
  refine ⟨fun proc hproc v hv => ?_, fun p hp => threeStep.legal_alone hp, ?_⟩
  · obtain ⟨p, -, rfl⟩ := List.mem_map.mp hproc
    simp only [process, List.mem_cons, List.not_mem_nil, or_false] at hv
    rw [resources_eq]
    rcases hv with rfl | rfl | rfl <;> simp
  · refine ⟨by simp [graphInstance], by simp [graphInstance], fun t ht => ?_⟩
    have := Finset.mem_Icc.mp ht
    simp only [graphInstance, List.length_nil] at this
    omega

private theorem sum_edge (A : Finset ℕ) {q : ℕ} (hq : q < E.length) :
    ∑ p ∈ A, firstNeed E p (q + 1) = (A.filter (touches · E[q] = true)).card := by
  simp [firstNeed, hq, Finset.sum_boole]

private theorem graph_feasible_iff : DeadlockPotentialFeasible (graphInstance n E k) ↔
    ∃ A ⊆ Finset.range (n + 2), k + 2 ≤ A.card ∧
      ∀ e ∈ E, (A.filter (touches · e = true)).card ≤ 1 := by
  rw [threeStep.feasible_iff rfl, processes_eq, resources_eq]
  constructor
  · rintro ⟨A, hA, -, hfit, j, hj, hb⟩
    have hedge : ∀ q (hq : q < E.length), (A.filter (touches · E[q] = true)).card ≤ 1 :=
      fun q hq => by
        have := hfit (q + 1) (by omega)
        rw [sum_edge A hq, bound_succ hq] at this
        exact_mod_cast this
    refine ⟨A, hA, ?_, fun e he => ?_⟩
    · cases j with
      | zero =>
        rw [bound_zero] at hb
        simp only [firstNeed, secondNeed, Finset.sum_const, nsmul_eq_mul, mul_one] at hb
        omega
      | succ q =>
        have hq : q < E.length := by omega
        have := hedge q hq
        rw [bound_succ hq, sum_edge A hq, secondNeed] at hb
        omega
    · obtain ⟨q, hq, rfl⟩ := List.mem_iff_getElem.mp he
      exact hedge q hq
  · rintro ⟨A, hA, hcard, hedge⟩
    have hle := Finset.card_le_card hA
    rw [Finset.card_range] at hle
    refine ⟨A, hA, Finset.card_pos.mp (by omega), fun j hj => ?_, 0, by omega, ?_⟩
    · cases j with
      | zero =>
        rw [bound_zero]
        simp only [firstNeed, Finset.sum_const, nsmul_eq_mul, mul_one]
        omega
      | succ q =>
        have hq : q < E.length := by omega
        rw [bound_succ hq, sum_edge A hq]
        exact_mod_cast hedge _ (List.getElem_mem hq)
    · rw [bound_zero]
      simp only [firstNeed, secondNeed, Finset.sum_const, nsmul_eq_mul, mul_one]
      omega

end Instance

/-! ### Independent sets -/

private theorem indepSet_iff {n k : ℕ} {bits : List Bool} (hb : bits.length = (pairs n).length) :
    (∃ s, (toGraph n bits).IsNIndepSet k s) ↔
      DeadlockPotentialFeasible (graphInstance n (edgesOfBits n bits) k) := by
  classical
  rw [graph_feasible_iff]
  constructor
  · rintro ⟨s, hs⟩
    have hdis : Disjoint (s.map Fin.valEmbedding) {n, n + 1} := by
      rw [Finset.disjoint_left]
      intro v hv hv'
      obtain ⟨u, -, rfl⟩ := Finset.mem_map.mp hv
      have := u.isLt
      simp only [Fin.valEmbedding_apply, Finset.mem_insert, Finset.mem_singleton] at hv'
      omega
    refine ⟨s.map Fin.valEmbedding ∪ {n, n + 1}, fun v hv => ?_, ?_, fun e he => ?_⟩
    · rw [Finset.mem_range]
      rcases Finset.mem_union.mp hv with hv | hv
      · obtain ⟨u, -, rfl⟩ := Finset.mem_map.mp hv
        exact u.isLt.trans (by omega)
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hv
        omega
    · rw [Finset.card_union_of_disjoint hdis, Finset.card_map, hs.card_eq]
      simp
    · obtain ⟨hlt, hen⟩ := edge_increasing he
      have hmem : ∀ v < n, v ∈ s.map Fin.valEmbedding ∪ {n, n + 1} → ∃ h : v < n, ⟨v, h⟩ ∈ s :=
        fun v hv hv' => by
          rcases Finset.mem_union.mp hv' with h | h
          · obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp h
            exact ⟨u.isLt, hu⟩
          · simp only [Finset.mem_insert, Finset.mem_singleton] at h
            omega
      have hnot : ¬(e.1 ∈ s.map Fin.valEmbedding ∪ {n, n + 1} ∧
          e.2 ∈ s.map Fin.valEmbedding ∪ {n, n + 1}) := fun ⟨h₁, h₂⟩ => by
        obtain ⟨_, h₁⟩ := hmem _ (hlt.trans hen) h₁
        obtain ⟨_, h₂⟩ := hmem _ hen h₂
        have hne : (⟨e.1, hlt.trans hen⟩ : Fin n) ≠ ⟨e.2, hen⟩ := fun h =>
          hlt.ne (Fin.val_eq_of_eq h)
        exact hs.isIndepSet h₁ h₂ hne ⟨hne, (mem_edges hb hlt hen).mp he⟩
      rw [Finset.card_le_one]
      intro a ha b hb'
      simp only [Finset.mem_filter, touches, Bool.or_eq_true, decide_eq_true_eq] at ha hb'
      obtain ⟨ha, ha'⟩ := ha
      obtain ⟨hb₁, hb₂⟩ := hb'
      rcases ha' with rfl | rfl <;> rcases hb₂ with rfl | rfl
      · rfl
      · exact (hnot ⟨ha, hb₁⟩).elim
      · exact (hnot ⟨hb₁, ha⟩).elim
      · rfl
  · rintro ⟨A, hA, hcard, hedge⟩
    have hcover : A ⊆ (Finset.univ.filter fun v : Fin n => v.val ∈ A).map Fin.valEmbedding ∪
        {n, n + 1} := fun v hv => by
      have hv' := Finset.mem_range.mp (hA hv)
      rcases lt_or_ge v n with hlt | hge
      · exact Finset.mem_union_left _ (Finset.mem_map.mpr ⟨⟨v, hlt⟩, by simpa using hv, rfl⟩)
      · refine Finset.mem_union_right _ ?_
        simp only [Finset.mem_insert, Finset.mem_singleton]
        omega
    have hle := (Finset.card_le_card hcover).trans (Finset.card_union_le _ _)
    rw [Finset.card_map, Finset.card_pair (by omega)] at hle
    obtain ⟨s, hsub, hs⟩ := Finset.exists_subset_card_eq
      (show k ≤ (Finset.univ.filter fun v : Fin n => v.val ∈ A).card by omega)
    refine ⟨s, ⟨fun u hu v hv hne hadj => ?_, hs⟩⟩
    have hu' := (Finset.mem_filter.mp (hsub hu)).2
    have hv' := (Finset.mem_filter.mp (hsub hv)).2
    have hval : u.val ≠ v.val := fun h => hne (Fin.ext h)
    have hlt : min u.val v.val < max u.val v.val := by omega
    have hmax : max u.val v.val < n := by omega
    have he : (min u.val v.val, max u.val v.val) ∈ edgesOfBits n bits := by
      apply (mem_edges hb hlt hmax).mpr
      simpa only [adjBits, min_eq_left hlt.le, max_eq_right hlt.le] using hadj.2
    refine hval (Finset.card_le_one.mp (hedge _ he) _ ?_ _ ?_)
    · simp only [Finset.mem_filter, touches, Bool.or_eq_true, decide_eq_true_eq]
      exact ⟨hu', by omega⟩
    · simp only [Finset.mem_filter, touches, Bool.or_eq_true, decide_eq_true_eq]
      exact ⟨hv', by omega⟩

/-! ### The reduction -/

/-- The instance built from a bit string `x`, used only for its length, and the vertex count, the
edges and the target size of a graph; the last component is ignored. -/
private def build (p : List Bool × ℕ × Edges × ℕ × ℕ) : DeadlockPotentialInstance :=
  ((p.2.1 + p.2.2.2.1 + 2) :: p.2.2.1.map fun _ => 1,
    ((List.range p.1.length).filter fun v => decide (v < p.2.1 + 2)).map fun v =>
      process p.2.1 p.2.2.1 v, [])

private theorem polyRaw_build : PolyRaw build := by
  unfold build process touches
  fun_prop

private theorem filter_range {m l : ℕ} (h : m ≤ l) :
    ((List.range l).filter fun v => decide (v < m)) = List.range m := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [List.range_add, List.filter_append, List.filter_eq_self.mpr (by simp),
    List.filter_eq_nil_iff.mpr (by simp), List.append_nil]

private theorem build_eq {x : List Bool} {n : ℕ} (hx : n + 2 ≤ x.length) (E : Edges) (k c : ℕ) :
    build (x, n, E, k, c) = graphInstance n E k := by
  simp only [build, graphInstance, filter_range hx]

private theorem dec_bitEncode (i : DeadlockPotentialInstance) :
    deadlockPotentialDec (bitEncode i) = true ↔ WellFormed i ∧ DeadlockPotentialFeasible i := by
  simp [deadlockPotentialDec, bitDecode_bitEncode]

private theorem indSetDec_polyManyOneRed_deadlockPotential :
    PolyManyOneRed indSetDec deadlockPotentialDec := by
  classical
  obtain ⟨F, hF, hFe⟩ := polyRaw_build
  refine ⟨fun x => if (cliqueToDensest x).isEmpty then [true] else
      F (delimit (bitEncode x) ++ cliqueToDensest x),
    polyIte (isPolyTime_cliqueToDensest.comp polyIsEmpty) (polyConst [true])
      ((polyPack polyEncode isPolyTime_cliqueToDensest).comp hF), fun x => ?_⟩
  have hbad : deadlockPotentialDec [true] = false := by
    have h : bitDecode (α := DeadlockPotentialInstance) [true] = none := rfl
    simp [deadlockPotentialDec, h]
  cases hd : decodeKG x with
  | none =>
    simp [indSetDec, kgDec_of_decodeKG_eq_none hd, cliqueToDensest, hd, hbad]
  | some q =>
    obtain ⟨k, n, bits⟩ := q
    obtain rfl := decodeKG_eq_some_iff.mp hd
    by_cases hb : bits.length = (pairs n).length
    · have hy : cliqueToDensest (encodeKG k n bits) =
          bitEncode (n, edgesOfBits n bits, k, k.choose 2) := by simp [cliqueToDensest, hb]
      have hne : (cliqueToDensest (encodeKG k n bits)).isEmpty = false := by
        rw [hy, PolyRaw.encode_pair, List.isEmpty_eq_false_iff]
        intro h
        have := congrArg List.length h
        simp only [List.length_append, length_delimit, List.length_nil] at this
        omega
      have hlen : n + 2 ≤ (encodeKG k n bits).length := by
        simp only [encodeKG, List.length_append, List.length_cons, List.length_replicate]
        omega
      beta_reduce
      rw [hne]
      simp only [Bool.false_eq_true, ite_false]
      rw [hy, ← PolyRaw.encode_pair, hFe, build_eq hlen, Bool.eq_iff_iff, dec_bitEncode,
        indSetDec, kgDec_encodeKG_eq_true]
      simp only [hb, true_and, graph_wellFormed]
      exact indepSet_iff hb
    · have he : cliqueToDensest (encodeKG k n bits) = [] := by simp [cliqueToDensest, hb]
      beta_reduce
      rw [he]
      simp only [List.isEmpty_nil, ite_true, hbad]
      rw [Bool.eq_false_iff]
      simp [indSetDec, kgDec_encodeKG_eq_true, hb]

/-- **SAT reduces to DEADLOCK POTENTIAL.** The reduction is polynomial-time and preserves the
decision on every bit string.

For the underlying NP-hardness result: Johnson (1983), NP-completeness column; Minoura (1982). -/
public theorem satDec_polyManyOneRed_deadlockPotential :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec deadlockPotentialDec :=
  (satDec_polyManyOneRed_cliqueDec.trans cliqueDec_polyManyOneRed_indSetDec).trans
    indSetDec_polyManyOneRed_deadlockPotential

end MetaMathlibExt.Complexity.NPComplete.DeadlockPotential
