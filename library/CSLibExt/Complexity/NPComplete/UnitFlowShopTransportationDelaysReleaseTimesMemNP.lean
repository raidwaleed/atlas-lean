/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.UnitFlowShopTransportationDelaysReleaseTimesDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLoops
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import Mathlib.Algebra.BigOperators.Fin

/-!
# Unit flow shop with transportation delays and release dates belongs to NP

A certificate lists the two starts `(a, b)` of each job, in input order. The verifier checks that
there is one pair per job, that each job respects its release date and its delay, that the first
starts are distinct and so are the second starts, and that the completion times `b + 1` sum to at
most the bound. Every start of a feasible schedule is below the bound, so a yes-instance has an
accepted certificate of polynomial length.
-/

namespace MetaMathlibExt.Complexity.NPComplete.UnitFlowShopTransportationDelaysReleaseTimes

open MetaMathlibExt BitstringEncoding
open Cslib.Complexity PolyTimeKit PolynomialEncoding FrameLoop

private abbrev Input := UnitFlowShopTransportationDelaysReleaseTimesInstance

-- Here `z` pairs an instance with a certificate, and `q` pairs the release date and the delay of
-- a job with its two starts.
private def check (z : Input × List (ℕ × ℕ)) : Bool :=
  decide (z.1.1.length = z.2.length) &&
    (z.1.1.zip z.2).all (fun q => decide (q.1.1 ≤ q.2.1) && decide (q.2.1 + 1 + q.1.2 ≤ q.2.2)) &&
    decide (z.2.map Prod.fst).Nodup && decide (z.2.map Prod.snd).Nodup &&
    decide ((z.2.map fun s => s.2 + 1).sum ≤ z.1.2)

attribute [local fun_prop] PolyRaw.le PolyRaw.listSum PolyRaw.zip in
private theorem polyRaw_check : PolyRaw check := by
  unfold check
  simp only [← List.dedup_eq_self]
  fun_prop

-- A list of pairs passes the check exactly when it lists the two starts of each job in a schedule
-- that respects the delays, the release dates and the bound.
private theorem check_iff (i : Input) (c : List (ℕ × ℕ)) :
    check (i, c) = true ↔ ∃ σ : Fin 2 → Job i → ℕ, c = List.ofFn (fun j => (σ 0 j, σ 1 j)) ∧
      UnitFlowShopTransportationDelays.IsUnitFlowShopSchedule (delay i) σ ∧
      (∀ j, releaseDate i j ≤ σ 0 j) ∧ ∑ j, (σ 1 j + 1) ≤ i.2 := by
  have key (σ : Fin 2 → Job i → ℕ) :
      check (i, List.ofFn fun j => (σ 0 j, σ 1 j)) = true ↔
        UnitFlowShopTransportationDelays.IsUnitFlowShopSchedule (delay i) σ ∧
        (∀ j, releaseDate i j ≤ σ 0 j) ∧ ∑ j, (σ 1 j + 1) ≤ i.2 := by
    have hz : (∀ q ∈ i.1.zip (List.ofFn fun j => (σ 0 j, σ 1 j)),
        q.1.1 ≤ q.2.1 ∧ q.2.1 + 1 + q.1.2 ≤ q.2.2) ↔
          ∀ j, releaseDate i j ≤ σ 0 j ∧ σ 0 j + 1 + delay i j ≤ σ 1 j := by
      simp [List.forall_mem_iff_getElem, Fin.forall_iff, releaseDate, delay]
    simp only [check, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, List.length_ofFn,
      hz, List.map_ofFn, List.nodup_ofFn, List.sum_ofFn, true_and,
      UnitFlowShopTransportationDelays.IsUnitFlowShopSchedule, Fin.forall_fin_two]
    exact ⟨fun ⟨⟨⟨h, h₀⟩, h₁⟩, hs⟩ => ⟨⟨⟨⟨h₀, fun _ _ h => h⟩, h₁, fun _ _ h => h⟩,
        fun j => (h j).2⟩, fun j => (h j).1, hs⟩,
      fun ⟨⟨⟨⟨h₀, _⟩, h₁, _⟩, hd⟩, hr, hs⟩ => ⟨⟨⟨fun j => ⟨hr j, hd j⟩, h₀⟩, h₁⟩, hs⟩⟩
  refine ⟨fun h => ?_, fun ⟨σ, hc, h⟩ => hc ▸ (key σ).2 h⟩
  have hl : i.1.length = c.length := by
    simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
    exact h.1.1.1.1
  let σ : Fin 2 → Job i → ℕ := fun m j => if m = 0 then (c.get (j.cast hl)).1
    else (c.get (j.cast hl)).2
  have hc : c = List.ofFn fun j => (σ 0 j, σ 1 j) :=
    (List.ofFn_get c).symm.trans (List.ofFn_congr hl.symm c.get)
  exact ⟨σ, hc, (key σ).1 (hc ▸ h)⟩

/-- **FLOW SHOP WITH TRANSPORTATION DELAYS `F2|p_ij=1;t_i;r_i|∑ C_i` belongs to NP.** A
yes-instance has a polynomially bounded certificate checkable in polynomial time. -/
public theorem unitFlowShopTransportationDelaysReleaseTimes_mem_NP :
    unitFlowShopTransportationDelaysReleaseTimesDec ∈ Cslib.Complexity.NP := by
  have cn := polyCanonical_nat
  have dn := polyDecodable_nat
  refine mem_NP_of_polyRaw
    (P := fun i => WellFormed i ∧ UnitFlowShopTransportationDelaysReleaseTimesFeasible i)
    (polyCanonical_prod (polyCanonical_list (polyCanonical_prod cn cn)) cn)
    (polyDecodable_prod (polyDecodable_list (polyDecodable_prod dn dn)) dn)
    (polyCanonical_list (polyCanonical_prod cn cn)) (polyDecodable_list (polyDecodable_prod dn dn))
    (fun x => ?_) polyRaw_check (fun i c h => ?_)
    (Polynomial.X * (Polynomial.C 6 * Polynomial.X + Polynomial.C 3)) (fun i h => ?_)
  · unfold unitFlowShopTransportationDelaysReleaseTimesDec
    cases bitDecode (α := Input) x <;> simp
  · obtain ⟨σ, -, h⟩ := (check_iff i c).1 h
    exact ⟨trivial, σ, h⟩
  · obtain ⟨-, σ, h⟩ := h
    refine ⟨_, (check_iff i _).2 ⟨σ, rfl, h⟩, ?_⟩
    have hn := length_le_length_bitEncode i.1
    have hi := length_bitEncode_prod i
    rw [BinaryNatEncoding.length_bitEncode] at hi
    refine (length_bitEncode_list_le (m := 3 * i.2.size + 1) fun y hy => ?_).trans ?_
    · obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hy
      have hj := Finset.single_le_sum (f := fun l => σ 1 l + 1) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ j)
      have hd := h.1.2 j
      have hs := h.2.2
      have h₀ := Nat.size_le_size (show σ 0 j ≤ i.2 by omega)
      have h₁ := Nat.size_le_size (show σ 1 j ≤ i.2 by omega)
      simp only [length_bitEncode_prod, BinaryNatEncoding.length_bitEncode]
      omega
    · simp only [List.length_ofFn, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X,
        Polynomial.eval_C]
      exact Nat.mul_le_mul (by omega) (by omega)

end MetaMathlibExt.Complexity.NPComplete.UnitFlowShopTransportationDelaysReleaseTimes
