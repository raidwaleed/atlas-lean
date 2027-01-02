/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.HamiltonianCycleDirectedDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryNatGcd
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier

/-!
# HAMILTONIAN CYCLE (DIRECTED) belongs to NP

A certificate for an instance `(n, E)` is a list `c` of vertices: the order of a directed
Hamiltonian cycle.

* `Check`: the instance is well formed, `c` has no repetition, has length `n` and contains every
  number below its length, and `E` lists the arc from the entry of `c` at each position to the
  entry at the next position, cyclically. So `c` passes exactly when the instance is well formed
  and `c` is one of its directed Hamiltonian cycles (`check_iff`).
* `length_encode_le`: every entry of a list `c` that passes the check starts an arc of `E`, so `c`
  has at most as many entries as `E`, each with an encoding no longer than that of `E`.
* `hamiltonianCycleDirected_mem_NP`: HAMILTONIAN CYCLE (DIRECTED) belongs to NP, by
  `Cslib.Complexity.PolynomialEncoding.mem_NP_of_polyRaw` applied to `Check`.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.HamiltonianCycleDirected

open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding Cslib.Complexity.PolynomialEncoding.FrameLoop

/-! ### The check on decoded instances -/

/-- The check of a list `c` of vertices against an instance `(n, E)`: the instance is well formed,
`c` has no repetition, has length `n` and contains every number below its length, and `E` lists the
arc from the entry of `c` at each position to the entry at the next position, cyclically. The
quantifiers range over the positions of `c`, because `n` is written in binary. -/
private def Check (i : HamiltonianCycleDirectedInstance) (c : List ℕ) : Prop :=
  WellFormed i ∧ c.Nodup ∧ c.length = i.1 ∧ (∀ v ∈ List.range c.length, v ∈ c) ∧
    ∀ j ∈ List.range c.length, (c.getD j 0, c.getD ((j + 1) % c.length) 0) ∈ i.2

/-- A list passes the check exactly when the instance is well formed and the list is a directed
Hamiltonian cycle of the instance. -/
private theorem check_iff {i : HamiltonianCycleDirectedInstance} {c : List ℕ} :
    Check i c ↔ WellFormed i ∧ c.Nodup ∧ c.length = i.1 ∧ (∀ v < i.1, v ∈ c) ∧
      ∀ j < i.1, DAdj i.2 (c.getD j 0) (c.getD ((j + 1) % i.1) 0) := by
  simp +contextual [Check, DAdj]

/-- A list that passes the check has an encoding of length at most `m (2 m + 1)`, where `m` is the
length of the encoding of the instance. -/
private theorem length_encode_le {i : HamiltonianCycleDirectedInstance} {c : List ℕ}
    (h : Check i c) :
    (bitEncode c).length ≤ (bitEncode i).length * (2 * (bitEncode i).length + 1) := by
  obtain ⟨-, hc, -, -, hadj⟩ := h
  have hsub : c ⊆ i.2.map Prod.fst := fun v hv => by
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hv
    have := hadj j (List.mem_range.mpr hj)
    rw [List.getD_eq_getElem _ _ hj] at this
    exact List.mem_map_of_mem (f := Prod.fst) this
  have hE := PolyRaw.length_encode_snd_le i
  refine (PolyRaw.length_encode_list_le c _ fun v hv => ?_).trans (Nat.mul_le_mul_right _ ?_)
  · obtain ⟨e, he, rfl⟩ := List.mem_map.mp (hsub hv)
    exact (PolyRaw.length_encode_fst_le e).trans ((PolyRaw.length_encode_mem_le he).trans hE)
  · have hlen := (List.subperm_of_subset hc hsub).length_le
    rw [List.length_map] at hlen
    exact hlen.trans ((PolyRaw.length_le_encode_list _).trans hE)

/-! ### Membership in NP -/

attribute [local fun_prop] BinaryNatGcd.mod2 in
open Classical in
/-- The check is raw polynomial-time. -/
private theorem polyCheck :
    PolyRaw fun z : HamiltonianCycleDirectedInstance × List ℕ => decide (Check z.1 z.2) := by
  simp only [Check, WellFormed, ← List.dedup_eq_self, ne_eq, Bool.decide_and, decide_not,
    List.decide_forall_mem]
  fun_prop

/-- **HAMILTONIAN CYCLE (DIRECTED) belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem hamiltonianCycleDirected_mem_NP :
    hamiltonianCycleDirectedDec ∈ Cslib.Complexity.NP := by
  classical
  refine mem_NP_of_polyRaw
    (P := fun i => WellFormed i ∧ HamiltonianCycleDirectedFeasible i)
    (polyCanonical_prod polyCanonical_nat
      (polyCanonical_list (polyCanonical_prod polyCanonical_nat polyCanonical_nat)))
    (polyDecodable_prod polyDecodable_nat
      (polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat)))
    (polyCanonical_list polyCanonical_nat) (polyDecodable_list polyDecodable_nat) (fun x => ?_)
    polyCheck (fun i c h => ?_) (Polynomial.X * (2 * Polynomial.X + 1)) fun i ⟨hw, c, hc⟩ => ?_
  · cases h : bitDecode (α := HamiltonianCycleDirectedInstance) x <;>
      simp [hamiltonianCycleDirectedDec, h]
  · exact (check_iff.mp (of_decide_eq_true h)).imp_right fun h => ⟨c, h⟩
  · have h := check_iff.mpr ⟨hw, hc⟩
    exact ⟨c, decide_eq_true h, by simpa using length_encode_le h⟩

end MetaMathlibExt.Complexity.NPComplete.HamiltonianCycleDirected
