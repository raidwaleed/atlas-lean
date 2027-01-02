/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.CuttingStockDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Cast.Field
import Mathlib.Tactic.Linarith

/-!
# CUTTING STOCK belongs to NP

Compress a packing by minimizing the support of its multiplicities. On that support,
subset sums of the patterns (augmented with a bin counter) must all be different. They
fit in the box bounded by the demands and bin count, so the logarithm of its volume
bounds the number of patterns. No loop of the verifier ranges over the bins.
-/

namespace MetaMathlibExt.Complexity.NPComplete.CuttingStock

/-! ### Sparsifying a sum of nonnegative integer vectors -/

open Finset in
private theorem compress {I J : Type} [Fintype I] [Fintype J] (v : I → J → ℕ) (n : ℕ)
    (bound : ∀ j, ∑ i, v i j < 2 ^ n) :
    ∃ l : List (ℕ × I), l.length ≤ n * Fintype.card J ∧
      ∀ j, (l.map fun p => p.1 * v p.2 j).sum = ∑ i, v i j := by
  classical
  let supp := fun m : I → ℕ => univ.filter fun i => 0 < m i
  let good := fun m : I → ℕ => ∀ j, ∑ i, m i * v i j = ∑ i, v i j
  have ex : ∃ k, ∃ m, good m ∧ (supp m).card = k :=
    ⟨_, fun _ => 1, fun j => by simp, rfl⟩
  obtain ⟨m, hm, hmin⟩ := Nat.find_spec ex
  let s := supp m
  -- Move as many copies as possible from A to B. If A is not contained in B,
  -- the least multiplicity in the difference disappears.
  have sub {A B : Finset I} (ha : A ⊆ s) (hb : B ⊆ s)
      (he : ∀ j, ∑ i ∈ A, v i j = ∑ i ∈ B, v i j) : A ⊆ B := by
    by_contra h
    obtain ⟨a, ha', hleast⟩ := exists_min_image (A \ B) m (sdiff_nonempty.mpr h)
    let inc := fun (T : Finset I) i => if i ∈ T then m a else 0
    let u := fun i => m i + inc B i - inc A i
    have bal (i : I) : u i + inc A i = m i + inc B i := by
      apply Nat.sub_add_cancel
      by_cases hi : i ∈ A \ B
      · have := hleast i hi
        simp only [inc, ite_eq_left (mem_sdiff.mp hi).1]
        omega
      · simp only [mem_sdiff, not_and, not_not] at hi
        by_cases hi' : i ∈ A <;> simp [inc, hi', show i ∈ A → i ∈ B from hi]
    have mass (T : Finset I) (j : J) : ∑ i, inc T i * v i j = m a * ∑ i ∈ T, v i j := by
      simp only [inc, ite_mul, zero_mul, sum_ite_mem, univ_inter, mul_sum]
    have hu : good u := by
      intro j
      have hh := sum_congr (s₁ := univ) rfl (fun i _ => congrArg (· * v i j) (bal i))
      simp only [add_mul, sum_add_distrib, mass, he, hm j] at hh
      exact Nat.add_right_cancel hh
    have hs : supp u ⊂ s := by
      constructor
      · intro i hi
        by_contra hi'
        have hB : i ∉ B := fun h => hi' (hb h)
        have hA : i ∉ A := fun h => hi' (ha h)
        exact hi' (by simpa [s, supp, u, inc, hA, hB] using hi)
      · intro h'
        obtain ⟨ha₁, ha₂⟩ := mem_sdiff.mp ha'
        have := h' (ha ha₁)
        simp [supp, u, inc, ha₁, ha₂] at this
    exact (Nat.not_le_of_lt (card_lt_card hs)) (hmin.le.trans (Nat.find_min' ex ⟨u, hu, rfl⟩))
  have small (A : ↥s.powerset) (j : J) : ∑ i ∈ A.val, v i j < 2 ^ n := by
    have hs := mem_powerset.mp A.property
    calc
      _ ≤ ∑ i ∈ A.val, m i * v i j := sum_le_sum fun i hi =>
        Nat.le_mul_of_pos_left _ (mem_filter.mp (hs hi)).2
      _ ≤ ∑ i, m i * v i j := sum_le_sum_of_subset (subset_univ _)
      _ < _ := by rw [hm]; exact bound j
  let f : ↥s.powerset → J → Fin (2 ^ n) := fun A j => ⟨_, small A j⟩
  have inj : Function.Injective f := by
    intro A B e
    have eq (j) := congrArg Fin.val (congrFun e j)
    have ha := mem_powerset.mp A.property
    have hb := mem_powerset.mp B.property
    exact Subtype.ext (Subset.antisymm (sub ha hb eq) (sub hb ha fun j => (eq j).symm))
  have hc := Fintype.card_le_of_injective f inj
  rw [Fintype.card_coe, card_powerset, Fintype.card_fun, Fintype.card_fin, ← pow_mul,
    Nat.pow_le_pow_iff_right (by decide : 1 < 2)] at hc
  refine ⟨s.toList.map fun i => (m i, i), by simpa, fun j => ?_⟩
  rw [List.map_map, ← List.sum_toFinset _ s.nodup_toList, toList_toFinset, ← hm j]
  exact sum_filter_of_ne fun i _ h => Nat.pos_of_ne_zero fun e => h (by simp [e])

/-! ### The certificate

A certificate lists patterns with multiplicities: the pair of `m` and `[c₀, c₁, …]` stands for
`m` bins that each hold `c_j` copies of item type `j`, where a missing count is zero. The check
tests that the instance is well formed and compares the bin total and the total of every type
with the instance. It tests the capacity of a pattern in natural numbers, after scaling every
size by the product of all denominators.
-/

open BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop

private abbrev Cert := List (ℕ × List ℕ)

private def denom (i : CuttingStockInstance) : ℕ := (i.1.map fun t => t.1.2).prod

private def check (z : CuttingStockInstance × Cert) : Bool :=
  z.1.1.all (fun t => decide (0 < t.1.2 ∧ t.1.1 ≤ t.1.2)) &&
    decide ((z.2.map Prod.fst).sum = z.1.2) &&
    z.1.1.zipIdx.all (fun t => decide ((z.2.map fun r => r.1 * r.2.getD t.2 0).sum = t.1.2)) &&
    z.2.all fun r => decide ((z.1.1.zipIdx.map fun t =>
      r.2.getD t.2 0 * t.1.1.1 * (denom z.1 / t.1.1.2)).sum ≤ denom z.1)

private theorem check_iff (i : CuttingStockInstance) (c : Cert) :
    check (i, c) = true ↔ WellFormed i ∧ (c.map Prod.fst).sum = i.2 ∧
      (∀ j : Fin i.1.length, (c.map fun r => r.1 * r.2.getD j 0).sum = (i.1.get j).2) ∧
      ∀ r ∈ c, ∑ j : Fin i.1.length, (r.2.getD j 0 : ℚ) * size i j ≤ 1 := by
  have hz : i.1.zipIdx = List.ofFn fun j : Fin i.1.length => (i.1.get j, (j : ℕ)) :=
    List.ext_getElem (by simp) (by simp)
  simp only [check, hz, List.map_ofFn, List.sum_ofFn, Function.comp_apply, Bool.and_eq_true,
    List.all_eq_true, decide_eq_true_eq, List.forall_mem_ofFn_iff, and_assoc]
  refine and_congr_right fun hw => and_congr_right' (and_congr_right' (forall₂_congr fun r _ => ?_))
  have hd : 0 < denom i := List.prod_pos (by simpa using fun b a k h => (hw ((a, b), k) h).1)
  rw [← mul_le_mul_iff_left₀ (by exact_mod_cast hd : (0 : ℚ) < denom i), Finset.sum_mul, one_mul,
    ← Nat.cast_le (α := ℚ), Nat.cast_sum]
  refine iff_of_eq (congrArg (· ≤ _) (Finset.sum_congr rfl fun j _ => ?_))
  have hp : ((i.1.get j).1.2 : ℚ) ≠ 0 := by exact_mod_cast (hw _ (i.1.get_mem j)).1.ne'
  have hdvd : (i.1.get j).1.2 ∣ denom i :=
    List.dvd_prod (List.mem_map_of_mem (f := fun t => t.1.2) (i.1.get_mem j))
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_div hdvd hp, size]
  ring

private theorem sound {i : CuttingStockInstance} {c : Cert} (h : check (i, c) = true) :
    WellFormed i ∧ CuttingStockFeasible i := by
  obtain ⟨hw, hk, ha, hc⟩ := (check_iff i c).mp h
  obtain ⟨ts, k⟩ := i
  let l := c.flatMap fun r => List.replicate r.1 r.2
  obtain rfl : l.length = k := by simpa [l, List.length_flatMap] using hk
  refine ⟨hw, fun b j => (l.get b).getD j 0, fun b => ?_, fun j => ?_⟩
  · obtain ⟨r, hr, hb⟩ := List.mem_flatMap.mp (l.get_mem b)
    simpa only [(List.mem_replicate.mp hb).2] using hc r hr
  · refine (Fin.sum_univ_fun_getElem l fun r => r.getD j 0).trans (Eq.trans ?_ (ha j))
    simp [l, List.flatMap_def, List.sum_flatten, Function.comp_def]

private noncomputable def budget : Polynomial ℕ :=
  .X * (.X + 1) * (2 * ((.X + 1) * (2 * .X + 1)) + 1)

/-- A well-formed feasible instance has an accepted certificate whose encoded length is at most
`budget` at the encoded length of the instance. -/
private theorem complete {i : CuttingStockInstance} (hw : WellFormed i)
    (hf : CuttingStockFeasible i) :
    ∃ c : Cert, check (i, c) = true ∧ (bitEncode c).length ≤ budget.eval (bitEncode i).length := by
  obtain ⟨c, hc, ha⟩ := hf
  let n := (bitEncode i).length
  have hfst : (bitEncode i.1).length ≤ n := PolyRaw.length_encode_fst_le i
  have hk : (bitEncode i.2).length ≤ n := PolyRaw.length_encode_snd_le i
  have hlen : i.1.length ≤ n := (PolyRaw.length_le_encode_list _).trans hfst
  have ht (j : Fin i.1.length) : (bitEncode (i.1.get j).2).length ≤ n :=
    (PolyRaw.length_encode_snd_le _).trans
      ((PolyRaw.length_encode_mem_le (i.1.get_mem j)).trans hfst)
  let v := fun (b : Fin i.2) (j : Option (Fin i.1.length)) => j.elim 1 (c b)
  have hb (j) : ∑ b, v b j < 2 ^ n := by
    rw [← Nat.size_le, ← BinaryNatEncoding.length_bitEncode]
    cases j with
    | none => simpa [v] using hk
    | some j => simpa [v, ha j] using ht j
  obtain ⟨l, hl, hs⟩ := compress v n hb
  have hbins : (l.map Prod.fst).sum = i.2 := by simpa [v] using hs none
  refine ⟨l.map fun p => (p.1, List.ofFn (c p.2)),
    (check_iff _ _).mpr ⟨hw, ?_, fun j => ?_, ?_⟩, ?_⟩
  · simpa [Function.comp_def] using hbins
  · simpa [Function.comp_def, v] using (hs (some j)).trans (ha j)
  · rintro _ hr
    obtain ⟨p, -, rfl⟩ := List.mem_map.mp hr
    simpa using hc p.2
  · refine (PolyRaw.length_encode_list_le _ ((n + 1) * (2 * n + 1)) ?_).trans ?_
    · simp only [List.forall_mem_map]
      intro p hp
      have h₁ := (PolyRaw.length_encode_nat_mono ((List.le_sum_of_mem
        (List.mem_map_of_mem (f := Prod.fst) hp)).trans_eq hbins)).trans hk
      have h₂ := PolyRaw.length_encode_list_le (List.ofFn (c p.2)) n
        (List.forall_mem_ofFn_iff.mpr fun j => (PolyRaw.length_encode_nat_mono
          ((Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ p.2)).trans_eq
            (ha j))).trans (ht j))
      have h₃ := Nat.mul_le_mul_right (2 * n + 1) hlen
      rw [List.length_ofFn] at h₂
      rw [PolyRaw.length_encode_prod]
      linarith
    · have h := hl.trans (Nat.mul_le_mul_left n (by simpa using hlen : _ ≤ n + 1))
      simpa only [budget, List.length_map, Polynomial.eval_mul, Polynomial.eval_add,
        Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_ofNat] using
        Nat.mul_le_mul_right _ h

/-! ### Polynomial running time -/

attribute [local fun_prop] PolyRaw.le PolyRaw.listSum PolyRaw.listProd

private theorem polyCheck : PolyRaw check := by
  unfold check denom
  fun_prop

/-- **CUTTING STOCK belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem cuttingStock_mem_NP :
    cuttingStockDec ∈ Cslib.Complexity.NP := by
  have hc := polyCanonical_nat
  have hd := polyDecodable_nat
  refine mem_NP_of_polyRaw (P := fun i => WellFormed i ∧ CuttingStockFeasible i)
    (polyCanonical_prod (polyCanonical_list (polyCanonical_prod (polyCanonical_prod hc hc) hc)) hc)
    (polyDecodable_prod (polyDecodable_list (polyDecodable_prod (polyDecodable_prod hd hd) hd)) hd)
    (polyCanonical_list (polyCanonical_prod hc (polyCanonical_list hc)))
    (polyDecodable_list (polyDecodable_prod hd (polyDecodable_list hd)))
    (fun x => ?_) polyCheck (fun _ _ => sound) budget fun _ h => complete h.1 h.2
  cases hx : bitDecode (α := CuttingStockInstance) x <;> simp [cuttingStockDec, hx]

end MetaMathlibExt.Complexity.NPComplete.CuttingStock
