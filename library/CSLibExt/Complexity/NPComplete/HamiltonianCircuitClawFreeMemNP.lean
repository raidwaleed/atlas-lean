/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.HamiltonianCircuitClawFreeDefs
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier

/-!
# HAMILTONIAN CIRCUIT for claw-free graphs belongs to NP

The witness lists the vertices in circuit order. We check that the vertex count `n` is at
least three, that the edge list is simple with endpoints below `n`, and that the witness has
length `n` and contains every number below its length. We check consecutive edges, including
the closing edge, and search for an induced claw among quadruples of listed vertices. The
loops use list lengths, not the binary input number `n`.

For a yes-instance every vertex occurs on an edge, so the circuit order obtained from a
Hamiltonian path with adjacent endpoints has polynomial encoded length. The shared theorem
`mem_NP_of_polyRaw` handles decoding the instance and witness.
-/

namespace MetaMathlibExt.Complexity.NPComplete.HamiltonianCircuitClawFree

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open HamiltonianCycleUndirected (Graph HamiltonianCycleUndirectedInstance
  HamiltonianCycleUndirectedFeasible)
open Cslib.Complexity.PolynomialEncoding FrameLoop
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)

-- `Bits`, `Edges`, `adjacent`, `adjacent_eq`, `linked`, `linked_iff`, `vertices_le` and
-- `polyAdjacent` are public, without pages, for reuse in
-- `CSLibExt.Complexity.NPComplete.UndirectedPathGraphHamiltonianCircuitMemNP`.
public abbrev Bits := List Bool
public abbrev Edges := List (ℕ × ℕ)

/-! ### Checking edges -/

private def matchesEdge (p e : Bits) : Bool :=
  decide (decodeNat (firstFrame p) = decodeNat (firstFrame e)) &&
    decide (decodeNat (afterFrame p) = decodeNat (afterFrame e))

public def adjacent (E u v : Bits) : Bool :=
  !decide (decodeNat u = decodeNat v) &&
    (anyF matchesEdge (delimit u ++ v) E || anyF matchesEdge (delimit v ++ u) E)

private theorem hasEdge_iff {E u v : Bits} {es : Edges} {a b : ℕ}
    (he : bitDecode E = some es) (ha : decodeNat u = a) (hb : decodeNat v = b) :
    anyF matchesEdge (delimit u ++ v) E = true ↔ (a, b) ∈ es := by
  rw [anyF_decode (Q := fun e => decide ((a, b) = e)) he]
  · simp [List.any_eq_true]
  · intro e p hp
    obtain ⟨hu, hv⟩ := decode_pair_fields hp
    simp only [matchesEdge, firstFrame_delimit, afterFrame_delimit, ha, hb, Option.some.inj hu,
      Option.some.inj hv, Prod.ext_iff, Bool.decide_and]

public def linked (es : Edges) (a b : ℕ) : Bool :=
  decide (a ≠ b ∧ ((a, b) ∈ es ∨ (b, a) ∈ es))

public theorem adjacent_eq {E u v : Bits} {es : Edges} {a b : ℕ}
    (he : bitDecode E = some es) (ha : decodeNat u = a) (hb : decodeNat v = b) :
    adjacent E u v = linked es a b := by
  rw [Bool.eq_iff_iff]
  simp only [adjacent, Bool.and_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not, Bool.or_eq_true, hasEdge_iff he ha hb, hasEdge_iff he hb ha,
    ha, hb, linked, decide_eq_true_eq]

public theorem linked_iff {n : ℕ} {es : Edges} {a b : Fin n} :
    linked es a.val b.val = true ↔ (Graph (n, es)).Adj a b := by
  simp only [linked, decide_eq_true_eq, ne_eq, Fin.val_inj]
  rfl

/-! ### Looking for a claw -/

private def formsClaw (es : Edges) (c a b d : ℕ) : Bool :=
  !decide (a = b) && !decide (a = d) && !decide (b = d) &&
    linked es c a && linked es c b && linked es c d &&
    !linked es a b && !linked es a d && !linked es b d

private def noClaw (es : Edges) (vs : List ℕ) : Bool :=
  !(vs.any fun c => vs.any fun a => vs.any fun b => vs.any (formsClaw es c a b))

private theorem noClaw_iff {n : ℕ} {es : Edges} {vs : List (Fin n)}
    (hall : ∀ v, v ∈ vs) : noClaw es (vs.map Fin.val) = true ↔ (Graph (n, es)).IsClawFree := by
  have h : ∀ P : ℕ → Bool, (vs.map Fin.val).any P = true ↔ ∃ v : Fin n, P v.val = true := by
    intro P
    simp [List.any_eq_true, hall]
  rw [noClaw, Bool.not_eq_true', ← Bool.not_eq_true]
  simp only [h, formsClaw, Bool.and_eq_true, Bool.not_eq_true', ← Bool.not_eq_true,
    decide_eq_true_eq, Fin.val_inj, linked_iff, SimpleGraph.IsClawFree, and_assoc]
  apply not_congr
  refine exists_congr fun c => exists_congr fun a => exists_congr fun b => exists_congr fun d => ?_
  constructor
  · rintro ⟨hab, had, hbd, ca, cb, cd, rest⟩
    exact ⟨ca.ne, cb.ne, cd.ne, hab, had, hbd, ca, cb, cd, rest⟩
  · exact fun h => h.2.2.2

/-! ### Verifying the vertex order -/

private def tour (es : Edges) (vs : List ℕ) : Bool :=
  (vs.zip (vs.drop 1 ++ [vs.headD 0])).all fun p => linked es p.1 p.2

private theorem tour_iff {n : ℕ} {es : Edges} {vs : List (Fin n)} (hne : vs ≠ []) :
    tour es (vs.map Fin.val) = true ↔ (vs ++ [vs.head hne]).IsChain (Graph (n, es)).Adj := by
  obtain _ | ⟨v, vs⟩ := vs
  · contradiction
  have h := List.isChain_cons_append_singleton_iff_forall₂
    (R := fun x y => linked es x y = true) (a := v.val) (l := vs.map Fin.val) (b := v.val)
  rw [List.forall₂_iff_zip] at h
  have hh : ((v :: vs ++ [v]).map Fin.val).IsChain (fun x y => linked es x y = true) ↔
      (v :: vs ++ [v]).IsChain (Graph (n, es)).Adj := by
    rw [List.isChain_map]
    simp only [linked_iff]
  rw [List.map_append, List.map_cons, List.map_singleton, h] at hh
  simpa [tour, List.all_eq_true, Prod.forall] using hh

/-! ### Correctness of the verifier -/

private def verify (q : HamiltonianCycleUndirectedInstance × List ℕ) : Bool :=
  let n := q.1.1
  let es := q.1.2
  let vs := q.2
  decide (2 < n) && decide (es.dedup = es) &&
    (es.all fun e => decide (e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2 ∧ (e.2, e.1) ∉ es)) &&
    decide (vs.length = n) && ((List.range vs.length).all fun i => decide (i ∈ vs)) &&
    tour es vs && noClaw es vs

private theorem check_sound (i : HamiltonianCycleUndirectedInstance) (vs : List ℕ)
    (h : verify (i, vs) = true) : WellFormed i ∧ HamiltonianCycleUndirectedFeasible i := by
  obtain ⟨n, es⟩ := i
  simp only [verify, Bool.and_eq_true, decide_eq_true_eq, List.dedup_eq_self,
    List.all_eq_true, and_assoc] at h
  obtain ⟨hn, hd, he, hl, hs, ht, hcl⟩ := h
  rw [hl] at hs
  have hp : vs.Perm (List.range n) :=
    ((List.subperm_of_subset List.nodup_range hs).perm_of_length_le (by simp [hl])).symm
  let vs' : List (Fin n) := vs.attach.map fun a => ⟨a.val, List.mem_range.1 (hp.mem_iff.1 a.2)⟩
  have hmap : vs'.map Fin.val = vs := by simp [vs', Function.comp_def]
  have hall : ∀ i : Fin n, i ∈ vs' := fun i => by
    rw [← List.mem_map_of_injective Fin.val_injective, hmap, hp.mem_iff]
    exact List.mem_range.2 i.isLt
  have hlen : vs'.length = n := by simpa [vs'] using hp.length_eq
  have hne : vs' ≠ [] := List.ne_nil_of_length_pos (by omega)
  rw [← hmap] at ht hcl
  refine ⟨⟨⟨by change 0 < n; omega, hd, he⟩, (noClaw_iff hall).1 hcl⟩, hn, ?_⟩
  have chain := (tour_iff hne).1 ht
  let p := SimpleGraph.Walk.ofSupport vs' hne chain.left_of_append
  have hham : p.IsHamiltonian := by
    intro i
    rw [show p.support = vs' from SimpleGraph.Walk.support_ofSupport ..,
      ← List.count_map_of_injective vs' Fin.val Fin.val_injective i, hmap, hp.count_eq,
      List.count_range, ite_eq_left i.isLt]
  apply hham.isHamiltonian_of_adj
  · exact (chain.rel_getLast_head_of_append hne (List.cons_ne_nil _ _)).symm
  · rw [hham.length_eq, Fintype.card_fin]
    omega

-- Every vertex is an endpoint. This bound is in terms of the actual edge list, not the
-- binary vertex count.
public theorem vertices_le {n : ℕ} {es : Edges} (hn : 3 ≤ n)
    (hg : (Graph (n, es)).IsHamiltonian) : n ≤ 2 * es.length := by
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.2 (by omega)
  let ends := es.flatMap fun e => [e.1, e.2]
  have hs : List.range n ⊆ ends := by
    intro i hi
    let v : Fin n := ⟨i, List.mem_range.1 hi⟩
    obtain ⟨u, hu⟩ := hg.connected.preconnected.exists_adj_of_nontrivial v
    change v ≠ u ∧ ((i, u.val) ∈ es ∨ (u.val, i) ∈ es) at hu
    rcases hu.2 with h | h
    · exact List.mem_flatMap.2 ⟨_, h, by simp⟩
    · exact List.mem_flatMap.2 ⟨_, h, by simp⟩
  simpa [ends, List.length_flatMap, Nat.mul_comm] using
    (List.subperm_of_subset List.nodup_range hs).length_le

private theorem check_complete {n : ℕ} {es : Edges} (hw : WellFormed (n, es))
    (hf : HamiltonianCycleUndirectedFeasible (n, es)) :
    ∃ vs, verify ((n, es), vs) = true ∧ (bitEncode vs).length ≤ n * (2 * n + 1) := by
  obtain ⟨hn, hg⟩ := hf
  change 3 ≤ n at hn
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.2 (by omega)
  obtain ⟨a, b, p, hab, hp, -⟩ := SimpleGraph.isHamiltonian_iff_exists_adj_and_isHamiltonian.1 hg
  let vs := p.support.map Fin.val
  have hlen : vs.length = n := by simp [vs, hp.length_support]
  have hb : ∀ i ∈ vs, i < n := by
    intro i hi
    obtain ⟨v, -, rfl⟩ := List.mem_map.1 hi
    exact v.isLt
  refine ⟨vs, ?_, bounded_nat_list_encode_length_le vs n hlen.le hb⟩
  simp only [verify, Bool.and_eq_true, decide_eq_true_eq, List.dedup_eq_self,
    List.all_eq_true, and_assoc]
  refine ⟨hn, hw.1.2.1, hw.1.2.2, hlen, ?_, (tour_iff p.support_ne_nil).2 ?_,
    (noClaw_iff hp.mem_support).2 hw.2⟩
  · rw [hlen]
    intro i hi
    exact List.mem_map.2 ⟨⟨i, List.mem_range.1 hi⟩, hp.mem_support _, rfl⟩
  · refine List.isChain_append.2 ⟨p.isChain_adj_support, .singleton _, ?_⟩
    simp [List.getLast?_eq_some_getLast p.support_ne_nil, hab.symm]

/-! ### Polynomial time on bit strings -/

public theorem polyAdjacent {E u v : Bits → Bits} (he : IsPolyTime E) (hu : IsPolyTime u)
    (hv : IsPolyTime v) : IsPolyTime fun s => adjacent (E s) (u s) (v s) := by
  have f := polyFirstFrame
  have a := polyAfterFrame
  have hm : IsPolyTime fun s => matchesEdge (firstFrame s) (afterFrame s) :=
    combine Bool.and (polyNatEq (f.comp f) (a.comp f)) (polyNatEq (f.comp a) (a.comp a))
  exact combine Bool.and (polyNotB (polyNatEq hu hv))
    (combine Bool.or (polyAnyF hm (polyPack hu hv) he) (polyAnyF hm (polyPack hv hu) he))

attribute [local fun_prop] PolyRaw.zip

private theorem polyVerify : PolyRaw verify := by
  unfold verify tour noClaw formsClaw linked
  simp only [ne_eq, Bool.decide_and, Bool.decide_or, decide_not]
  fun_prop

/-- **HAMILTONIAN CIRCUIT for claw-free graphs belongs to NP.** A yes-instance has a polynomially
bounded certificate checkable in polynomial time. -/
public theorem hamiltonianCircuitClawFree_mem_NP :
    hamiltonianCircuitClawFreeDec ∈ Cslib.Complexity.NP := by
  refine mem_NP_of_polyRaw
    (polyCanonical_prod polyCanonical_nat
      (polyCanonical_list (polyCanonical_prod polyCanonical_nat polyCanonical_nat)))
    (polyDecodable_prod polyDecodable_nat
      (polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat)))
    (polyCanonical_list polyCanonical_nat) (polyDecodable_list polyDecodable_nat)
    (fun x => ?_) polyVerify check_sound
    (Polynomial.C 2 * Polynomial.X * (Polynomial.C 4 * Polynomial.X + 1)) ?_
  · cases hx : bitDecode (α := HamiltonianCycleUndirectedInstance) x <;>
      simp [hamiltonianCircuitClawFreeDec, hx]
  · rintro ⟨n, es⟩ ⟨hw, hf⟩
    obtain ⟨vs, hv, hlen⟩ := check_complete hw hf
    have he := decoded_snd_list_length_le (bitDecode_bitEncode (n, es))
    have hb := vertices_le hf.1 hf.2
    refine ⟨vs, hv, hlen.trans ?_⟩
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_add,
      Polynomial.eval_one]
    exact Nat.mul_le_mul (by omega) (by omega)

end MetaMathlibExt.Complexity.NPComplete.HamiltonianCircuitClawFree
