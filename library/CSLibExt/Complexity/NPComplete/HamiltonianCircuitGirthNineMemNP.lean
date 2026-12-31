/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.HamiltonianCircuitGirthNineDefs
import CSLibExt.Complexity.NPComplete.HamiltonianPathBetweenTwoPointsMemNP
import CSLibExt.Complexity.NPComplete.ThreeColorabilityGirthNineMemNP
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import MathlibExt.Computability.TuringMachine.Composition

/-!
# HAMILTONIAN CIRCUIT on graphs of girth at least 9 belongs to NP

The certificate consists of a listed edge, the vertex list in increasing order and the vertex list
in path order, where the path runs from the first end of the edge to the second.
-/

namespace MetaMathlibExt.Complexity.NPComplete.HamiltonianCircuitGirthNine

open BitstringEncoding
open HamiltonianCycleUndirected (Graph HamiltonianCycleUndirectedInstance
  HamiltonianCycleUndirectedFeasible)
open HamiltonianPathBetweenTwoPoints (HamiltonianPathBetweenTwoPointsInstance)
open ThreeColorabilityGirthNine (girthTest polyGirthTest shortCycle shortCycle_iff edgeFrames_eq)
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan

private abbrev Certificate := (ℕ × ℕ) × HamiltonianPathBetweenTwoPoints.Certificate

-- The check on a decoded instance and certificate. The path check also tests that the instance is
-- well formed as an undirected graph.
private def check (z : HamiltonianCycleUndirectedInstance × Certificate) : Bool :=
  decide (2 < z.1.1 ∧ z.2.1 ∈ z.1.2) && !shortCycle z.1.2 &&
    HamiltonianPathBetweenTwoPoints.check (z.1.1, z.1.2, z.2.1) z.2.2

private theorem polyCheck : PolyRaw check := by
  have girth : PolyRaw fun i : GraphColoring.GraphColoringInstance => !shortCycle i.2.1 :=
    ⟨fun x => [girthTest x], polyBit polyGirthTest, fun i => by
      simp only [girthTest, PolyRaw.encode_prod, PolyRaw.encode_bool, afterFrame_delimit,
        firstFrame_delimit, edgeFrames_eq (bitDecode_bitEncode i.2.1)]⟩
  have path : PolyRaw fun z : HamiltonianPathBetweenTwoPointsInstance ×
      HamiltonianPathBetweenTwoPoints.Certificate =>
        HamiltonianPathBetweenTwoPoints.check z.1 z.2 :=
    ⟨fun x => [HamiltonianPathBetweenTwoPoints.verify (firstFrame x, afterFrame x)],
      polyBit ((polyPair polyFirstFrame polyAfterFrame).comp
        HamiltonianPathBetweenTwoPoints.polyVerify), fun ⟨i, c⟩ => by
      simp only [PolyRaw.encode_pair i c, PolyRaw.encode_bool, firstFrame_delimit,
        afterFrame_delimit, HamiltonianPathBetweenTwoPoints.verify_eq (bitDecode_bitEncode i)
          (bitDecode_bitEncode c)]⟩
  have edge : PolyRaw fun z : HamiltonianCycleUndirectedInstance × Certificate =>
      decide (2 < z.1.1 ∧ z.2.1 ∈ z.1.2) := by fun_prop
  exact (edge.and_comp (.comp (f := fun z => (z.1.1, z.1.2, 0)) (by fun_prop) girth)).and_comp
    (.comp (f := fun z => ((z.1.1, z.1.2, z.2.1), z.2.2)) (by fun_prop) path)

private theorem sound (i : HamiltonianCycleUndirectedInstance) (c : Certificate)
    (h : check (i, c) = true) : WellFormed i ∧ HamiltonianCycleUndirectedFeasible i := by
  obtain ⟨n, es⟩ := i
  obtain ⟨⟨u, v⟩, c⟩ := c
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h
  obtain ⟨⟨⟨hn, he⟩, hg⟩, hc⟩ := h
  obtain ⟨hwell, hu, hv, p, hp⟩ := HamiltonianPathBetweenTwoPoints.check_sound hc
  have hadj : (Graph (n, es)).Adj ⟨u, hu⟩ ⟨v, hv⟩ :=
    ⟨fun eq => (hwell.1.2.2 (u, v) he).2.2.1 (congrArg Fin.val eq), .inl he⟩
  refine ⟨⟨hwell.1, (shortCycle_iff (i := (n, es, 0)) hwell.1.2).mp hg⟩, hn,
    hp.isHamiltonian_of_adj hadj ?_⟩
  have hlen := hp.length_eq
  simp only [Fintype.card_fin] at hlen
  omega

private theorem complete (i : HamiltonianCycleUndirectedInstance)
    (h : WellFormed i ∧ HamiltonianCycleUndirectedFeasible i) :
    ∃ c : Certificate, check (i, c) = true ∧
      (bitEncode c).length ≤ 290 * ((bitEncode i).length + 1) ^ 2 := by
  obtain ⟨n, es⟩ := i
  obtain ⟨hw, hn, hg⟩ := h
  have hn' : 2 < n := hn
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr (by omega)
  obtain ⟨a, b, p, hab, hp, -⟩ := SimpleGraph.isHamiltonian_iff_exists_adj_and_isHamiltonian.mp hg
  have edge : ∃ e ∈ es, HamiltonianPathBetweenTwoPoints.WellFormed (n, es, e) ∧
      HamiltonianPathBetweenTwoPoints.HamiltonianPathBetweenTwoPointsFeasible (n, es, e) := by
    rcases hab.2 with he | he
    · exact ⟨(a.val, b.val), he, ⟨hw.1, a.isLt, b.isLt⟩, a.isLt, b.isLt, p, hp⟩
    · exact ⟨(b.val, a.val), he, ⟨hw.1, b.isLt, a.isLt⟩, b.isLt, a.isLt, p.reverse, hp.reverse⟩
  obtain ⟨e, he, hwell, hpath⟩ := edge
  obtain ⟨c, hc, hlen⟩ :=
    HamiltonianPathBetweenTwoPoints.check_complete (bitDecode_bitEncode _) hwell hpath
  refine ⟨(e, c), ?_, ?_⟩
  · simp [check, hn', he, hc, (shortCycle_iff (i := (n, es, 0)) hw.1.2).mpr hw.2]
  · have hb := PolyRaw.length_encode_mem_le he
    have hsize : (bitEncode (n, es, e)).length + 1 ≤ 3 * ((bitEncode (n, es)).length + 1) := by
      simp only [PolyRaw.length_encode_prod (n, _), PolyRaw.length_encode_prod (es, e)]
      omega
    have hes := PolyRaw.length_encode_snd_le (n, es)
    rw [PolyRaw.length_encode_prod]
    nlinarith [Nat.pow_le_pow_left hsize 2]

/-- **HAMILTONIAN CIRCUIT on graphs of girth at least 9 belongs to NP.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem hamiltonianCircuitGirthNine_mem_NP :
    hamiltonianCircuitGirthNineDec ∈ Cslib.Complexity.NP := by
  have hC := polyCanonical_prod polyCanonical_nat polyCanonical_nat
  have hD := polyDecodable_prod polyDecodable_nat polyDecodable_nat
  have lC := polyCanonical_list polyCanonical_nat
  have lD := polyDecodable_list polyDecodable_nat
  refine mem_NP_of_polyRaw (P := fun i => WellFormed i ∧ HamiltonianCycleUndirectedFeasible i)
    (polyCanonical_prod polyCanonical_nat (polyCanonical_list hC))
    (polyDecodable_prod polyDecodable_nat (polyDecodable_list hD))
    (polyCanonical_prod hC (polyCanonical_prod lC lC))
    (polyDecodable_prod hD (polyDecodable_prod lD lD)) (fun x => ?_) polyCheck sound
    (Polynomial.C 290 * (Polynomial.X + 1) ^ 2) fun i h => by simpa using complete i h
  cases hx : bitDecode (α := HamiltonianCycleUndirectedInstance) x <;>
    simp [hamiltonianCircuitGirthNineDec, hx]

end MetaMathlibExt.Complexity.NPComplete.HamiltonianCircuitGirthNine
