/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.UnitOpenShopNoWaitPrecedenceTotalCompletionDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLoops
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import Mathlib.Algebra.BigOperators.Fin

/-!
# No-wait unit open shop with precedence and total completion time belongs to NP

For a well-formed instance with a feasible schedule, record each job's window start and
operation times. The job's `m` unit operations start at distinct integer times in a window of
length `m`, so they fill it. The verifier sums the window ends and enumerates machines from
each input row, not from the binary machine count, which can be large when there are no jobs.
-/

namespace MetaMathlibExt.Complexity.NPComplete.UnitOpenShopNoWaitPrecedenceTotalCompletion

open MetaMathlibExt BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.UnitFlowShopPrecedenceMakespan
open Cslib.Complexity.PolynomialEncoding FrameLoop
open Cslib.Complexity.PolyTimeKit

private abbrev Input := UnitFlowShopPrecedenceMakespanInstance
private abbrev Cert := List (ℕ × List ℕ)

private abbrev Valid (i : Input) (w : Cert) : Prop :=
  let jobs := List.range i.2.1.length
  let machines := fun j => List.range (i.2.1.getD j []).length
  let s := fun j => (w.getD j (0, [])).1
  let t := fun j k => (w.getD j (0, [])).2.getD k 0
  0 < i.1 ∧ (∀ r ∈ i.2.1, r.length = i.1 ∧ ∀ p ∈ r, p = 1) ∧
    (∀ a ∈ i.2.2.1, a.1 < i.2.1.length ∧ a.2 < i.2.1.length ∧ s a.1 + i.1 ≤ s a.2) ∧
    (jobs.map fun j => s j + i.1).sum ≤ i.2.2.2 ∧
    ∀ j ∈ jobs, ∀ k ∈ machines j, s j ≤ t j k ∧ t j k < s j + i.1 ∧
      (∀ l ∈ machines j, t j k = t j l → k = l) ∧
      ∀ u ∈ jobs, t j k = t u k → j = u

attribute [local fun_prop] PolyRaw.le PolyRaw.listSum

private theorem testsValid : PolyRaw (fun q : Input × Cert => decide (Valid q.1 q.2)) := by
  simp only [Valid, Bool.decide_and, List.decide_forall_mem, decide_implies, dite_eq_ite]
  fun_prop

private theorem sound {i : Input} {w : Cert} (hw : Valid i w) :
    WellFormed i ∧ UnitOpenShopNoWaitPrecedenceTotalCompletionFeasible i := by
  obtain ⟨m, P, A, K⟩ := i
  simp only [Valid, List.mem_range, ← List.sum_toFinset _ List.nodup_range,
    List.toFinset_range, Finset.sum_range] at hw
  obtain ⟨hm, hP, hA, hsum, H⟩ := hw
  let s := fun j => (w.getD j (0, [])).1
  have op (j : Fin P.length) (k : Fin m) := by
    have h := H j j.isLt
    rw [List.getD_eq_getElem _ _ j.isLt, (hP _ (List.getElem_mem j.isLt)).1] at h
    exact h k k.isLt
  have arc (u v : Fin P.length) (h : Prec A u v) : s u < s v :=
    (Nat.lt_add_of_pos_right hm).trans_le (hA (u.val, v.val) h).2.2
  have path (u v : Fin P.length) (h : Relation.TransGen (Prec A) u v) : s u < s v := by
    induction h with
    | single h => exact arc _ _ h
    | tail _ h ih => exact ih.trans (arc _ _ h)
  refine ⟨⟨hm, hP, fun a ha => ⟨(hA a ha).1, (hA a ha).2.1⟩,
    fun j h => lt_irrefl _ (path j j h)⟩, fun k j => (w.getD j (0, [])).2.getD k 0,
    ⟨?_, ?_, ?_⟩, fun j => ⟨s j, fun k => ⟨(op j k).1, (op j k).2.1⟩⟩, ?_⟩
  · exact fun k j u he => Fin.ext ((op j k).2.2.2 u u.isLt he)
  · exact fun j k l he => Fin.ext ((op j k).2.2.1 l l.isLt he)
  · intro u v h k l
    exact (Nat.succ_le_of_lt (op u k).2.1).trans (((hA (u.val, v.val) h).2.2).trans (op v l).1)
  · exact (Finset.sum_le_sum fun j _ => Finset.sup_le fun k _ =>
      Nat.succ_le_of_lt (op j k).2.1).trans hsum

/-- With no repeated time, every slot of a unit job's window is occupied. -/
private theorem fills {m s : ℕ} {t : Fin m → ℕ} (hi : Function.Injective t)
    (ht : ∀ k, s ≤ t k ∧ t k < s + m) (u : ℕ) (h₀ : s ≤ u) (h₁ : u < s + m) :
    ∃ k, t k = u := by
  let f : Fin m → Fin m := fun k => ⟨t k - s, by have := ht k; omega⟩
  have hinj : Function.Injective f := by
    intro k l h
    have e : t k - s = t l - s := congrArg Fin.val h
    exact hi (by have := ht k; have := ht l; omega)
  obtain ⟨k, hk⟩ := Finite.surjective_of_injective hinj ⟨u - s, by omega⟩
  have e : t k - s = u - s := congrArg Fin.val hk
  exact ⟨k, by have := ht k; omega⟩

private theorem tab {α : Type} {n : ℕ} (f : Fin n → α) (d : α) {j : ℕ} (hj : j < n) :
    (List.ofFn f).getD j d = f ⟨j, hj⟩ := by
  rw [List.getD_eq_getElem _ _ (by simpa using hj), List.getElem_ofFn]

private theorem certSize {m K : ℕ} {P : List (List ℕ)} (A : List (ℕ × ℕ))
    (hP : ∀ r ∈ P, r.length = m) (s : Fin P.length → ℕ) (σ : Fin m → Fin P.length → ℕ)
    (hs : ∀ j, s j ≤ K) (ht : ∀ k j, σ k j ≤ K) :
    (bitEncode (List.ofFn fun j => (s j, List.ofFn fun k => σ k j))).length ≤
      4 * ((bitEncode (m, P, A, K)).length + 1) ^ 2 := by
  let L := (bitEncode (m, P, A, K)).length
  -- Count the operations and one delimiter per row, without bounding `m` for an empty table.
  have slots (R : List (List ℕ)) (hR : ∀ r ∈ R, r.length = m) :
      R.length * (m + 1) ≤ (bitEncode R).length := by
    induction R with
    | nil => simp
    | cons r rs ih =>
      rw [List.forall_mem_cons] at hR
      rw [List.length_cons, Nat.succ_mul, length_bitEncode_cons]
      have := ih hR.2
      have := length_le_length_bitEncode r
      omega
  have hL : P.length * (m + 1) ≤ L := by
    refine (slots P hP).trans ?_
    simp only [L, length_bitEncode_prod]
    omega
  have hsize {v : ℕ} (hv : v ≤ K) : (bitEncode v).length ≤ L := by
    simp only [L, length_bitEncode_prod, BinaryNatEncoding.length_bitEncode]
    have := Nat.size_le_size hv
    omega
  refine (length_bitEncode_list_le (m := (m + 1) * (2 * L + 1)) ?_).trans ?_
  · intro r hr
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hr
    rw [length_bitEncode_prod, Nat.succ_mul m, Nat.add_comm (m * _)]
    refine Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left 2 (hsize (hs j))) 1) ?_
    refine (length_bitEncode_list_le (m := L) ?_).trans_eq (by simp)
    intro v hv
    obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hv
    exact hsize (ht k j)
  · rw [List.length_ofFn]
    calc
      _ ≤ P.length * (m + 1) * (4 * L + 3) := by ring_nf; omega
      _ ≤ L * (4 * L + 3) := Nat.mul_le_mul_right _ hL
      _ ≤ 4 * (L + 1) ^ 2 := by ring_nf; omega

private theorem complete {i : Input} (hw : WellFormed i)
    (hf : UnitOpenShopNoWaitPrecedenceTotalCompletionFeasible i) :
    ∃ w : Cert, Valid i w ∧ (bitEncode w).length ≤ 4 * ((bitEncode i).length + 1) ^ 2 := by
  obtain ⟨m, P, A, K⟩ := i
  obtain ⟨hm, hP, hA, -⟩ := hw
  obtain ⟨σ, ⟨hmach, hjob, hprec⟩, hwin, hsum⟩ := hf
  choose s hs using hwin
  let c (j : Fin P.length) := s j + m
  have last (j : Fin P.length) : ∃ k, σ k j + 1 = c j := by
    obtain ⟨k, h⟩ := fills (hjob j) (hs j) (s j + m - 1) (by omega) (by omega)
    exact ⟨k, by unfold c; omega⟩
  have total : ∑ j, c j ≤ K := by
    refine le_trans (Finset.sum_le_sum ?_) hsum
    intro j _
    obtain ⟨k, he⟩ := last j
    rw [← he]
    exact Finset.le_sup (f := fun k => σ k j + 1) (Finset.mem_univ k)
  let row := fun j => (s j, List.ofFn fun k => σ k j)
  refine ⟨List.ofFn row, ?_, ?_⟩
  · simp only [Valid, List.mem_range, ← List.sum_toFinset _ List.nodup_range,
      List.toFinset_range, Finset.sum_range]
    refine ⟨hm, hP, ?_, ?_, ?_⟩
    · intro a ha
      obtain ⟨hu, hv⟩ := hA _ ha
      refine ⟨hu, hv, ?_⟩
      rw [tab row _ hu, tab row _ hv]
      obtain ⟨k, he⟩ := last ⟨a.1, hu⟩
      obtain ⟨l, hl⟩ := fills (hjob ⟨a.2, hv⟩) (hs _) (s _) le_rfl (by omega)
      change c ⟨a.1, hu⟩ ≤ s ⟨a.2, hv⟩
      rw [← he, ← hl]
      exact hprec ⟨a.1, hu⟩ ⟨a.2, hv⟩ ha k l
    · refine (Finset.sum_le_sum fun j _ => ?_).trans total
      rw [tab row _ j.isLt]
    · intro j hj
      rw [List.getD_eq_getElem _ _ hj, (hP _ (List.getElem_mem hj)).1, tab row _ hj]
      intro k hk
      simp only [row, tab _ _ hk]
      refine ⟨(hs _ _).1, (hs _ _).2, ?_, ?_⟩
      · intro l hl
        rw [tab _ _ hl]
        exact fun he => congrArg Fin.val (hjob _ he)
      · intro u hu
        rw [tab _ _ hu, tab _ _ hk]
        exact fun he => congrArg Fin.val (hmach _ he)
  · have hc (j : Fin P.length) : c j ≤ K :=
      (Finset.single_le_sum (f := c) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)).trans total
    exact certSize A (fun r hr => (hP r hr).1) s σ (fun j => (Nat.le_add_right _ _).trans (hc j))
      (fun k j => (hs j k).2.le.trans (hc j))

/-- **NO-WAIT OPEN SHOP O|p_ij=1;prec;no-wait|ΣC_i belongs to NP.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem unitOpenShopNoWaitPrecedenceTotalCompletion_mem_NP :
    unitOpenShopNoWaitPrecedenceTotalCompletionDec ∈ Cslib.Complexity.NP := by
  have cn := polyCanonical_nat
  have cl := polyCanonical_list cn
  have ci : PolyCanonical Input := polyCanonical_prod cn (polyCanonical_prod (polyCanonical_list cl)
    (polyCanonical_prod (polyCanonical_list (polyCanonical_prod cn cn)) cn))
  have hn := polyDecodable_nat
  have hl := polyDecodable_list hn
  have hi : PolyDecodable Input := polyDecodable_prod hn (polyDecodable_prod (polyDecodable_list hl)
    (polyDecodable_prod (polyDecodable_list (polyDecodable_prod hn hn)) hn))
  refine mem_NP_of_polyRaw
    (P := fun i => WellFormed i ∧ UnitOpenShopNoWaitPrecedenceTotalCompletionFeasible i)
    ci hi (polyCanonical_list (polyCanonical_prod cn cl))
    (polyDecodable_list (polyDecodable_prod hn hl)) (fun x => ?_) testsValid
    (fun _ _ h => sound (of_decide_eq_true h)) (Polynomial.C 4 * (Polynomial.X + 1) ^ 2) ?_
  · cases hx : bitDecode (α := Input) x <;>
      simp [unitOpenShopNoWaitPrecedenceTotalCompletionDec, hx]
  · intro i hg
    obtain ⟨w, hv, hlen⟩ := complete hg.1 hg.2
    exact ⟨w, decide_eq_true hv, by simpa using hlen⟩

end MetaMathlibExt.Complexity.NPComplete.UnitOpenShopNoWaitPrecedenceTotalCompletion
