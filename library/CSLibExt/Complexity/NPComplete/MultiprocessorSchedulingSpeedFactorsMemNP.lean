/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MultiprocessorSchedulingSpeedFactorsDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLoops
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import Mathlib.Algebra.BigOperators.Fin

/-!
# MULTIPROCESSOR SCHEDULING WITH SPEED FACTORS belongs to NP

The certificate lists one processor index per task. For each index occurring in the certificate,
the verifier scans the lengths and indices together, adding just the lengths assigned to that
processor. An idle processor needs no load check. For speed `a / b` the test on the accumulated
load `L` is `L * b ≤ K * a`, so the entire computation uses binary naturals.
-/

namespace MetaMathlibExt.Complexity.NPComplete.MultiprocessorSchedulingSpeedFactors

open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop

private abbrev Instance := MultiprocessorSchedulingSpeedFactorsInstance

private def total (ls js : List ℕ) (p : ℕ) : ℕ :=
  ((ls.zip js).map fun e => if e.2 = p then e.1 else 0).sum

private def within (i : Instance) (js : List ℕ) (j : ℕ) : Bool :=
  let s := i.2.1.getD j (0, 0)
  decide (j < i.2.1.length ∧ total i.1 js j * s.2 ≤ i.2.2 * s.1)

private def check (i : Instance) (js : List ℕ) : Bool :=
  let first := i.2.1.headD (0, 0)
  (i.1.all fun l => decide (0 < l)) && decide (0 < i.2.1.length ∧ 0 < i.2.2) &&
    (i.2.1.all fun s => decide (0 < s.2 ∧ s.2 ≤ s.1)) && decide (first.1 = first.2) &&
    decide (i.1.length = js.length) && js.all (within i js)

attribute [local fun_prop] PolyRaw.le PolyRaw.listSum PolyRaw.zip in
private theorem polyCheck : PolyRaw (fun z : Instance × List ℕ => check z.1 z.2) := by
  unfold check within total
  fun_prop

private theorem check_iff (i : Instance) (js : List ℕ) :
    check i js = true ↔ WellFormed i ∧ i.1.length = js.length ∧ ∀ j ∈ js, within i js j := by
  obtain ⟨ls, ss, k⟩ := i
  cases ss <;> simp [check, WellFormed, MultiprocessorScheduling.WellFormed,
    toMultiprocessorScheduling, and_assoc]

private def indices {n m : ℕ} (f : Fin n → Fin m) := List.ofFn fun t => (f t).val

private theorem total_indices (ls : List ℕ) {m : ℕ} (f : Fin ls.length → Fin m) (p : Fin m) :
    total ls (indices f) p.val = ∑ t ∈ Finset.univ.filter (fun t => f t = p), ls.get t := by
  rw [Finset.sum_filter, ← List.sum_ofFn]
  unfold total indices
  congr 1
  apply List.ext_getElem (by simp)
  intro t h₁ h₂
  simp [List.getElem_zip, Fin.ext_iff]

private theorem feasible_iff (i : Instance) (hi : WellFormed i) :
    MultiprocessorSchedulingSpeedFactorsFeasible i ↔
      ∃ f : Fin i.1.length → Fin i.2.1.length, ∀ j ∈ indices f, within i (indices f) j := by
  change (∃ f : Fin i.1.length → Fin i.2.1.length, ∀ p,
    (∑ t ∈ Finset.univ.filter (fun t => f t = p), (i.1.get t : ℚ)) / speed i p ≤ i.2.2) ↔ _
  refine exists_congr fun f => ?_
  have hc (p : Fin i.2.1.length) :
      (∑ t ∈ Finset.univ.filter (fun t => f t = p), (i.1.get t : ℚ)) / speed i p ≤ i.2.2 ↔
        within i (indices f) p.val := by
    obtain ⟨hb, hba⟩ := hi.2.1 _ (List.get_mem i.2.1 p)
    have ha : (0 : ℚ) < (i.2.1.get p).1 := by exact_mod_cast hb.trans_le hba
    rw [speed, div_div_eq_mul_div, div_le_iff₀ ha, ← Nat.cast_sum, ← total_indices i.1 f p]
    rw [← Nat.cast_mul, ← Nat.cast_mul, Nat.cast_le]
    simp [within, List.getD_eq_getElem?_getD]
  constructor
  · intro h j hj
    obtain ⟨t, rfl⟩ := List.mem_ofFn.mp hj
    exact (hc (f t)).mp (h (f t))
  · intro h p
    apply (hc p).mpr
    by_cases hp : p.val ∈ indices f
    · exact h _ hp
    · have hz : total i.1 (indices f) p.val = 0 := by
        rw [total_indices i.1 f p]
        apply Finset.sum_eq_zero
        intro t ht
        exact (hp (List.mem_ofFn.mpr ⟨t, congrArg Fin.val (Finset.mem_filter.mp ht).2⟩)).elim
      simp [within, hz]

private theorem sound (i : Instance) (js : List ℕ) (hv : check i js = true) :
    WellFormed i ∧ MultiprocessorSchedulingSpeedFactorsFeasible i := by
  obtain ⟨hi, hl, hall⟩ := (check_iff i js).mp hv
  have hbound (j : ℕ) (hj : j ∈ js) : j < i.2.1.length := (of_decide_eq_true (hall j hj)).1
  let f : Fin i.1.length → Fin i.2.1.length := fun t =>
    ⟨js[t.val]'(hl ▸ t.isLt), hbound _ (List.getElem_mem _)⟩
  have he : indices f = js := by
    unfold indices
    apply List.ext_getElem (by simp [hl])
    intro t h₁ h₂
    rw [List.getElem_ofFn]
  exact ⟨hi, (feasible_iff i hi).mpr ⟨f, by rw [he]; exact hall⟩⟩

/-- **MULTIPROCESSOR SCHEDULING WITH SPEED FACTORS belongs to NP.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem multiprocessorSchedulingSpeedFactors_mem_NP :
    multiprocessorSchedulingSpeedFactorsDec ∈ Cslib.Complexity.NP := by
  have cn := polyCanonical_nat
  have dn := polyDecodable_nat
  have cl := polyCanonical_list cn
  have dl := polyDecodable_list dn
  have cs := polyCanonical_list (polyCanonical_prod cn cn)
  have ds := polyDecodable_list (polyDecodable_prod dn dn)
  open Polynomial in
    refine mem_NP_of_polyRaw
      (P := fun i => WellFormed i ∧ MultiprocessorSchedulingSpeedFactorsFeasible i)
      (polyCanonical_prod cl (polyCanonical_prod cs cn))
      (polyDecodable_prod dl (polyDecodable_prod ds dn)) cl dl ?_ polyCheck sound
      (X * (2 * X + 1)) ?_
  · intro x
    unfold multiprocessorSchedulingSpeedFactorsDec
    cases bitDecode (α := Instance) x <;> simp
  · rintro i ⟨hi, hf⟩
    obtain ⟨f, h⟩ := (feasible_iff i hi).mp hf
    refine ⟨indices f, (check_iff i _).mpr ⟨hi, by simp [indices], h⟩, ?_⟩
    simp only [Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_add,
      Polynomial.eval_ofNat, Polynomial.eval_one]
    have hx := bitDecode_bitEncode i
    apply bounded_nat_list_encode_length_le
    · simpa [indices] using decoded_fst_list_length_le hx
    · intro j hj
      obtain ⟨t, rfl⟩ := List.mem_ofFn.mp hj
      exact (f t).isLt.trans_le (decoded_middle_list_length_le hx)

end MetaMathlibExt.Complexity.NPComplete.MultiprocessorSchedulingSpeedFactors
