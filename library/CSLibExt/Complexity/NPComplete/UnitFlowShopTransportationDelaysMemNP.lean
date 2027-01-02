/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.UnitFlowShopTransportationDelaysDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.List.FinRange

/-!
# Unit flow shop with transportation delays belongs to NP

A certificate lists one pair `(a, b)` of start times per job, in the order of the jobs. The check
asks that there are as many pairs as jobs, that `a + d < b < K` for the pair and the delay `d` of
each job, and that the first entries are distinct and the second entries are distinct. The strict
inequalities account for the unit processing times.

An accepted certificate gives a schedule with makespan at most `K`. Conversely, the start times of
such a schedule form an accepted certificate of encoded length at most `L * (6 * L + 3)`, where `L`
is the length of the canonical encoding of the instance.
-/

namespace MetaMathlibExt.Complexity.NPComplete.UnitFlowShopTransportationDelays

open BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop
open Cslib.Complexity.PolyTimeKit (length_bitEncode_list_le length_bitEncode_prod)

private def check (i : UnitFlowShopTransportationDelaysInstance) (c : List (ℕ × ℕ)) : Bool :=
  decide (i.1.length = c.length) &&
    (i.1.zip c).all (fun p => decide (p.2.1 + p.1 < p.2.2) && decide (p.2.2 < i.2)) &&
    decide ((c.map Prod.fst).dedup = c.map Prod.fst) &&
    decide ((c.map Prod.snd).dedup = c.map Prod.snd)

private theorem check_ofFn {i : UnitFlowShopTransportationDelaysInstance} (r : Job i → ℕ × ℕ) :
    check i (List.ofFn r) = true ↔
      (∀ j, (r j).1 + delay i j < (r j).2 ∧ (r j).2 < i.2) ∧
        Function.Injective (Prod.fst ∘ r) ∧ Function.Injective (Prod.snd ∘ r) := by
  simp [check, delay, List.dedup_eq_self, List.map_ofFn, List.nodup_ofFn, List.all_eq_true,
    List.forall_mem_iff_getElem, Fin.forall_iff, and_assoc]

private theorem sound {i : UnitFlowShopTransportationDelaysInstance} {c : List (ℕ × ℕ)}
    (h : check i c = true) : UnitFlowShopTransportationDelaysFeasible i := by
  have hl : i.1.length = c.length := by
    simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
    exact h.1.1.1
  obtain ⟨r, rfl⟩ : ∃ r : Job i → ℕ × ℕ, c = List.ofFn r :=
    ⟨fun j => c.get (j.cast hl), by rw [← List.ofFn_congr hl.symm, List.ofFn_get]⟩
  obtain ⟨ht, ha, hb⟩ := (check_ofFn r).mp h
  refine ⟨![Prod.fst ∘ r, Prod.snd ∘ r], ⟨?_, fun j => ?_⟩, fun j => (ht j).2⟩
  · exact Fin.forall_fin_two.mpr ⟨⟨ha, fun _ _ h => h⟩, ⟨hb, fun _ _ h => h⟩⟩
  · change (r j).1 + 1 + delay i j ≤ (r j).2
    have := (ht j).1
    omega

attribute [local fun_prop] PolyRaw.zip in
private theorem polyCheck : PolyRaw fun z : UnitFlowShopTransportationDelaysInstance ×
    List (ℕ × ℕ) => check z.1 z.2 := by
  unfold check
  fun_prop

/-- **FLOW SHOP WITH TRANSPORTATION DELAYS `F2|p_ij=1;t_i|C_max` belongs to NP.** A yes-instance
has a polynomially bounded certificate checkable in polynomial time. -/
public theorem unitFlowShopTransportationDelays_mem_NP :
    unitFlowShopTransportationDelaysDec ∈ Cslib.Complexity.NP := by
  classical
  have cn := polyCanonical_nat
  have dn := polyDecodable_nat
  refine mem_NP_of_polyRaw (P := UnitFlowShopTransportationDelaysFeasible)
    (polyCanonical_prod (polyCanonical_list cn) cn) (polyDecodable_prod (polyDecodable_list dn) dn)
    (polyCanonical_list (polyCanonical_prod cn cn)) (polyDecodable_list (polyDecodable_prod dn dn))
    (fun x => ?_) polyCheck (fun _ _ => sound)
    (Polynomial.X * (6 * Polynomial.X + 3)) ?_
  · cases hx : bitDecode (α := UnitFlowShopTransportationDelaysInstance) x <;>
      simp [unitFlowShopTransportationDelaysDec, hx, WellFormed]
  · rintro i ⟨σ, hs, hk⟩
    refine ⟨List.ofFn fun j => (σ 0 j, σ 1 j),
      (check_ofFn _).mpr ⟨fun j => ⟨?_, hk j⟩, (hs.1 0).1, (hs.1 1).1⟩, ?_⟩
    · have := hs.2 j
      dsimp only
      omega
    · have hi := length_bitEncode_prod i
      have hn := PolyRaw.length_le_encode_list i.1
      refine (length_bitEncode_list_le (m := 3 * (bitEncode i).length + 1) ?_).trans ?_
      · refine List.forall_mem_ofFn_iff.mpr fun j => ?_
        have h₀ := Nat.size_le_size (show σ 0 j ≤ i.2 by have := hs.2 j; have := hk j; omega)
        have h₁ := Nat.size_le_size (show σ 1 j ≤ i.2 by have := hk j; omega)
        simp only [length_bitEncode_prod, BinaryNatEncoding.length_bitEncode] at hi ⊢
        omega
      · simp only [List.length_ofFn, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X,
          Polynomial.eval_ofNat]
        exact Nat.mul_le_mul (by omega) (by omega)

end MetaMathlibExt.Complexity.NPComplete.UnitFlowShopTransportationDelays
