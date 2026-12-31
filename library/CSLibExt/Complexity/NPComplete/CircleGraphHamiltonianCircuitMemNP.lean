/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.CircleGraphHamiltonianCircuitDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import MathlibExt.Combinatorics.SimpleGraph.HamiltonianCycle

/-!
# HAMILTONIAN CIRCUIT on circle graphs belongs to NP

* `circleGraphHamiltonianCircuit_mem_NP`: HAMILTONIAN CIRCUIT on circle graphs belongs to NP.
-/

namespace MetaMathlibExt.Complexity.NPComplete.CircleGraphHamiltonianCircuit

open MetaMathlibExt BitstringEncoding Cslib.Complexity.PolynomialEncoding FrameLoop
open MetaMathlibExt.Complexity.NPComplete.DominatingSetCircleGraph (circleGraph)

-- The certificate lists the vertices of a Hamiltonian cycle in cyclic order, as numbers below the
-- number `n` of chords. The verifier checks the chord conditions of `WellFormed`, that `n ≥ 3`,
-- that the list has `n` entries, each below `n` and occurring once, and that the chords of every
-- entry and of the previous one, cyclically, cross. Such a list visits every vertex, so it closes
-- up to a Hamiltonian cycle; conversely, the vertices after the start of a Hamiltonian cycle form
-- such a list.

/-! ### The check on decoded data -/

-- The endpoints of `p` and `q` interleave as `p.1 < q.1 < p.2 < q.2`.
private def interleave (p q : ℕ × ℕ) : Bool :=
  decide (p.1 < q.1) && decide (q.1 < p.2) && decide (p.2 < q.2)

-- `a` and `b` are different, and the endpoints of the chords of `C` that they number interleave in
-- one of the two orders. A number past the end of `C` stands for the pair `(0, 0)`.
private def crosses (C : CircleGraphHamiltonianCircuitInstance) (a b : ℕ) : Bool :=
  !decide (a = b) && (interleave (C.getD a (0, 0)) (C.getD b (0, 0)) ||
    interleave (C.getD b (0, 0)) (C.getD a (0, 0)))

-- The verifier's test on a decoded instance and certificate. The last entry of the certificate is
-- put in front of it, so position `j` of the longer list holds the entry that cyclically precedes
-- entry `j`.
private def check (q : CircleGraphHamiltonianCircuitInstance × List ℕ) : Bool :=
  q.1.all (fun c => decide (c.1 < c.2)) &&
    decide ((q.1.flatMap fun c => [c.1, c.2]).dedup = q.1.flatMap fun c => [c.1, c.2]) &&
    decide (2 < q.1.length) && decide (q.2.length = q.1.length) &&
    q.2.all (fun a => decide (a < q.1.length)) && decide (q.2.dedup = q.2) &&
    (List.range q.2.length).all fun j =>
      crosses q.1 ((q.2.drop (q.2.length - 1) ++ q.2).getD j 0) (q.2.getD j 0)

private theorem polyRaw_check : PolyRaw check := by
  unfold check crosses interleave
  fun_prop

/-! ### What the check means -/

private theorem crosses_iff {C : CircleGraphHamiltonianCircuitInstance} (a b : Fin C.length) :
    crosses C a b = true ↔ (circleGraph C).Adj a b := by
  simp [crosses, interleave, circleGraph, SimpleGraph.fromRel_adj, Fin.ext_iff, and_assoc]

private theorem check_iff {C : CircleGraphHamiltonianCircuitInstance} {l : List (Fin C.length)}
    (hl : l ≠ []) : check (C, l.map Fin.val) = true ↔ WellFormed C ∧ 2 < C.length ∧
      l.length = C.length ∧ l.Nodup ∧ (l.getLast hl :: l).IsChain (circleGraph C).Adj := by
  have hd : (l.map Fin.val).drop (l.length - 1) ++ l.map Fin.val =
      (l.getLast hl :: l).map Fin.val := by
    rw [← List.map_drop, List.drop_length_sub_one hl]
    rfl
  simp only [check, WellFormed, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.dedup_eq_self, List.length_map, hd, List.nodup_map_iff Fin.val_injective, and_assoc,
    List.isChain_iff_getElem, List.mem_range, List.forall_mem_map, Fin.is_lt, implies_true,
    true_and, List.length_cons, Nat.add_lt_add_iff_right]
  iterate 5 refine and_congr_right fun _ => ?_
  refine forall₂_congr fun j hj => ?_
  rw [← crosses_iff]
  simp [-List.map_cons, hj, Nat.lt_succ_of_lt hj]

/-! ### Soundness and completeness -/

private theorem feasible_of_check {C : CircleGraphHamiltonianCircuitInstance} {c : List ℕ}
    (h : check (C, c) = true) : WellFormed C ∧ CircleGraphHamiltonianCircuitFeasible C := by
  have hlt : ∀ a ∈ c, a < C.length := by
    simp only [check, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
    exact h.1.1.2
  lift c to List (Fin C.length) using hlt
  have hne : c ≠ [] := by
    rintro rfl
    simp [check] at h
    omega
  obtain ⟨hw, h2, hlen, hnd, hchain⟩ := (check_iff hne).1 h
  have hu : c.toFinset = Finset.univ := Finset.eq_univ_of_card _
    (by rw [List.toFinset_card_of_nodup hnd, hlen, Fintype.card_fin])
  exact ⟨hw, h2, .of_cyclic_list _ _ (List.cons_ne_nil _ _) (List.getLast_cons hne).symm hchain
    hnd (fun v => List.mem_toFinset.1 (hu ▸ Finset.mem_univ v)) (by simp; omega)⟩

private theorem certificate_of_feasible {C : CircleGraphHamiltonianCircuitInstance}
    (hw : WellFormed C) (hf : CircleGraphHamiltonianCircuitFeasible C) :
    ∃ c : List ℕ, c.length = C.length ∧ (∀ a ∈ c, a < C.length) ∧ check (C, c) = true := by
  obtain ⟨h3, hH⟩ := hf
  obtain ⟨a, p, hp⟩ := hH (by rw [Fintype.card_fin]; omega)
  have hlen : p.tail.support.length = C.length := by
    rw [hp.isHamiltonian_tail.length_support, Fintype.card_fin]
  refine ⟨p.tail.support.map Fin.val, by simpa using hlen, by simp, (check_iff
    p.tail.support_ne_nil).2 ⟨hw, h3, hlen, hp.isHamiltonian_tail.isPath.support_nodup, ?_⟩⟩
  rw [p.tail.getLast_support, p.cons_support_tail hp.isCycle.not_nil]
  exact p.isChain_adj_support

/-! ### Membership in NP -/

/-- **HAMILTONIAN CIRCUIT on circle graphs belongs to NP.** A yes-instance has a polynomially
bounded certificate checkable in polynomial time. -/
public theorem circleGraphHamiltonianCircuit_mem_NP :
    circleGraphHamiltonianCircuitDec ∈ Cslib.Complexity.NP := by
  have hC : PolyCanonical CircleGraphHamiltonianCircuitInstance :=
    polyCanonical_list (polyCanonical_prod polyCanonical_nat polyCanonical_nat)
  have hD : PolyDecodable CircleGraphHamiltonianCircuitInstance :=
    polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat)
  refine mem_NP_of_polyRaw (P := fun C => WellFormed C ∧ CircleGraphHamiltonianCircuitFeasible C)
    hC hD (polyCanonical_list polyCanonical_nat) (polyDecodable_list polyDecodable_nat)
    (fun x => ?_) polyRaw_check (fun _ _ => feasible_of_check)
    (Polynomial.X * (Polynomial.C 2 * Polynomial.X + 1)) fun C h => ?_
  · cases hx : bitDecode (α := CircleGraphHamiltonianCircuitInstance) x <;>
      simp [circleGraphHamiltonianCircuitDec, hx]
  · obtain ⟨c, hlen, hlt, hc⟩ := certificate_of_feasible h.1 h.2
    -- the certificate built from a Hamiltonian cycle has `n` entries, each below `n`, and `n` is at
    -- most the length of the encoding of `C`
    have hn := PolyRaw.length_le_encode_list C
    refine ⟨c, hc, (bounded_nat_list_encode_length_le c C.length hlen.le hlt).trans ?_⟩
    simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X,
      Polynomial.eval_one]
    gcongr

end MetaMathlibExt.Complexity.NPComplete.CircleGraphHamiltonianCircuit
