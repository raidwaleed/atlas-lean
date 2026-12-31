/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.HamiltonianPathUndirectedDefs
public import CSLibExt.Computability.Complexity.Defs
public import MathlibExt.Combinatorics.SimpleGraph.VisibleOrder
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier

/-!
# Hamiltonian path on cubic planar graphs belongs to NP

The certificate lists the vertices of the path and two ranks for each vertex. The path doubles
as the list of all vertices for the degree check and for the four nested loops checking
`SimpleGraph.VisibleOrder`. The ranks are indexed by vertex number, not path position. In a cubic
graph every vertex is incident with an explicitly listed edge, so the certificate that completeness
builds for a yes-instance has encoded length at most quadratic in that of the instance. The
verifier never enumerates the potentially large binary range.
-/

namespace MetaMathlibExt.Complexity.NPComplete.HamiltonianPathCubicPlanar

open MetaMathlibExt.Complexity.NPComplete.HamiltonianPathUndirected

@[expose] public section

open Classical in
/-- Well-formedness of an instance: a well-formed HAMILTONIAN PATH instance whose graph is
cubic (every vertex has degree exactly `3`) and planar. -/
def CubicPlanarWellFormed (i : HamiltonianPathUndirectedInstance) : Prop :=
  WellFormed i ∧ (Graph i).IsRegularOfDegree 3 ∧ (Graph i).IsPlanar

open Classical in
/-- HAMILTONIAN PATH on cubic planar graphs as a decision problem over bitstrings. -/
noncomputable def hamiltonianPathCubicPlanarDec :
    MetaMathlibExt.ComplexityTheory.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode
      (α := HamiltonianPathUndirectedInstance) x with
  | some i => decide (CubicPlanarWellFormed i ∧ HamiltonianPathUndirectedFeasible i)
  | none => false

end

open MetaMathlibExt BitstringEncoding Cslib.Complexity.PolynomialEncoding FrameLoop

/-! ### The check on decoded data -/

-- `a` and `b` are different, and `E` lists the edge between them in one of its two orientations.
private def linked (E : List (ℕ × ℕ)) (a b : ℕ) : Bool :=
  !decide (a = b) && (decide ((a, b) ∈ E) || decide ((b, a) ∈ E))

-- `E` lists an edge between every two consecutive entries of `l`.
private def chain (E : List (ℕ × ℕ)) (l : List ℕ) : Bool :=
  (List.range l.length).all fun j =>
    !decide (j + 1 < l.length) || linked E (l.getD j 0) (l.getD (j + 1) 0)

-- Rank tables are total: a failed lookup has value zero. Even a malformed table must give
-- injective ranks and pass every comparison to witness a drawing.
private def injective (X l : List ℕ) : Bool :=
  l.all fun a => l.all fun b => !decide (X.getD a 0 = X.getD b 0) || decide (a = b)

private def drawing (E : List (ℕ × ℕ)) (X Y l : List ℕ) : Bool :=
  injective X l && injective Y l &&
    l.all fun a => l.all fun b => l.all fun c => l.all fun d =>
      !(linked E a b && linked E c d &&
        decide (X.getD a 0 < X.getD c 0) && decide (X.getD c 0 < X.getD b 0) &&
        (decide (Y.getD c 0 < Y.getD a 0) || decide (Y.getD c 0 < Y.getD b 0)) &&
        decide (Y.getD a 0 < Y.getD d 0) && decide (Y.getD b 0 < Y.getD d 0))

private def wellFormed (i : HamiltonianPathUndirectedInstance) : Bool :=
  decide (0 < i.1) && decide (i.2.dedup = i.2) && i.2.all fun e =>
    decide (e.1 < i.1) && decide (e.2 < i.1) && !decide (e.1 = e.2) && !decide ((e.2, e.1) ∈ i.2)

-- The certificate consists of the path, the horizontal ranks and the insertion ranks.
private def check (q : HamiltonianPathUndirectedInstance × (List ℕ × List ℕ × List ℕ)) : Bool :=
  q.2.1.all (fun a => decide (a < q.1.1)) &&
    (wellFormed q.1 && decide (q.2.1.dedup = q.2.1) && decide (q.2.1.length = q.1.1) &&
      chain q.1.2 q.2.1 &&
      q.2.1.all (fun a => decide ((q.2.1.filter (linked q.1.2 a)).length = 3)) &&
      drawing q.1.2 q.2.2.1 q.2.2.2 q.2.1)

private lemma polyRaw_check : PolyRaw check := by
  unfold check wellFormed chain drawing injective linked
  fun_prop

/-! ### What the check means -/

variable {i : HamiltonianPathUndirectedInstance} {l : List (Fin i.1)}

private lemma covers (hd : l.Nodup) (hl : l.length = i.1) (v : Fin i.1) : v ∈ l := by
  have hu : l.toFinset = Finset.univ := Finset.eq_univ_of_card _
    (by rw [List.toFinset_card_of_nodup hd, hl, Fintype.card_fin])
  exact List.mem_toFinset.1 (hu ▸ Finset.mem_univ v)

private lemma linked_iff (a b : Fin i.1) : linked i.2 a b = true ↔ (Graph i).Adj a b := by
  simp [linked, Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj, Fin.ext_iff]

private lemma chain_iff : chain i.2 (l.map Fin.val) = true ↔
    ∀ j (h : j + 1 < l.length), (Graph i).Adj (l[j]'(Nat.lt_of_succ_lt h)) (l[j + 1]'h) := by
  simp only [chain, List.all_eq_true, List.mem_range, List.length_map, Bool.or_eq_true,
    Bool.not_eq_true', decide_eq_false_iff_not, ← imp_iff_not_or]
  refine forall_congr' fun j => ⟨fun h hj => ?_, fun h _ hj => ?_⟩
  · simpa [Nat.lt_of_succ_lt hj, hj, linked_iff] using h (Nat.lt_of_succ_lt hj) hj
  · simpa [Nat.lt_of_succ_lt hj, hj, linked_iff] using h hj

private lemma drawing_iff (hall : ∀ v, v ∈ l) (X Y : List ℕ) :
    drawing i.2 X Y (l.map Fin.val) = true ↔
      (Graph i).VisibleOrder (fun u => X.getD u 0) (fun u => Y.getD u 0) := by
  simp only [drawing, injective, SimpleGraph.VisibleOrder, Function.Injective, Bool.and_eq_true,
    Bool.or_eq_true, Bool.not_eq_true', ← Bool.not_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.forall_mem_map, hall, forall_true_left, linked_iff, Fin.val_inj, ← imp_iff_not_or,
    lt_max_iff, ← not_lt, max_lt_iff, not_and, and_assoc]

open Classical in
private lemma check_iff (X Y : List ℕ) : check (i, l.map Fin.val, X, Y) = true ↔
    WellFormed i ∧ l.Nodup ∧ l.length = i.1 ∧
      (∀ j (h : j + 1 < l.length), (Graph i).Adj (l[j]'(Nat.lt_of_succ_lt h)) (l[j + 1]'h)) ∧
      (Graph i).IsRegularOfDegree 3 ∧
      (Graph i).VisibleOrder (fun u => X.getD u 0) (fun u => Y.getD u 0) := by
  have hw : wellFormed i = true ↔ WellFormed i := by
    simp [wellFormed, WellFormed, List.dedup_eq_self, and_assoc]
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, hw, List.dedup_eq_self,
    List.nodup_map_iff Fin.val_injective, List.length_map, chain_iff, and_assoc,
    show (l.map Fin.val).all (fun a => decide (a < i.1)) = true by simp, true_and]
  refine and_congr_right fun _ => and_congr_right fun hd => and_congr_right fun hl =>
    and_congr_right fun _ => ?_
  have hall := covers hd hl
  refine and_congr ?_ (drawing_iff hall X Y)
  have hdeg (v : Fin i.1) :
      ((l.map Fin.val).filter (linked i.2 v)).length = (Graph i).degree v := by
    rw [List.filter_map, List.length_map, ← List.toFinset_card_of_nodup (hd.filter _),
      ← SimpleGraph.card_neighborFinset_eq_degree]
    congr 1
    ext u
    simp [hall, linked_iff]
  simp [hall, hdeg, SimpleGraph.IsRegularOfDegree]

/-! ### Soundness and completeness -/

private lemma sound {c : List ℕ × List ℕ × List ℕ} (h : check (i, c) = true) :
    CubicPlanarWellFormed i ∧ HamiltonianPathUndirectedFeasible i := by
  obtain ⟨l, X, Y⟩ := c
  have hlt : ∀ a ∈ l, a < i.1 := by
    simp only [check, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
    exact h.1
  lift l to List (Fin i.1) using hlt
  obtain ⟨hw, hd, hl, hc, hr, hv⟩ := (check_iff X Y).1 h
  exact ⟨⟨hw, hr, hv.planar⟩, l, hd, hl, covers hd hl, hc⟩

open Classical in
-- Every vertex of a cubic graph is an endpoint of a listed edge.
private lemma vertexCount_le (hr : (Graph i).IsRegularOfDegree 3) :
    i.1 ≤ 2 * (bitEncode i).length := by
  have hsub : List.range i.1 ⊆ i.2.map Prod.fst ++ i.2.map Prod.snd := fun a ha => by
    obtain ⟨u, hu⟩ := ((Graph i).degree_pos_iff_exists_adj ⟨a, List.mem_range.1 ha⟩).1
      (by rw [hr]; omega)
    have h := (linked_iff _ _).2 hu
    simp only [linked, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
    exact List.mem_append.2 (h.2.imp (List.mem_map_of_mem (f := Prod.fst))
      (List.mem_map_of_mem (f := Prod.snd)))
  have hn := (List.nodup_range.subperm hsub).length_le
  have he := decoded_snd_list_length_le (bitDecode_bitEncode i)
  simp only [List.length_range, List.length_append, List.length_map] at hn
  omega

private lemma complete (hw : CubicPlanarWellFormed i) (hp : HamiltonianPathUndirectedFeasible i) :
    ∃ c, check (i, c) = true ∧ (bitEncode c).length ≤
      5 * ((2 * (bitEncode i).length + 1) * (4 * (bitEncode i).length + 3)) + 2 := by
  classical
  obtain ⟨hf, hr, hG⟩ := hw
  obtain ⟨X, Y, hv, hb⟩ := SimpleGraph.VisibleOrder.of_planar hr hG
  rw [Fintype.card_fin] at hb
  obtain ⟨l, hd, hl, -, hc⟩ := hp
  refine ⟨(l.map Fin.val, List.ofFn X, List.ofFn Y),
    (check_iff _ _).2 ⟨hf, hd, hl, hc, hr, by simpa using hv⟩, ?_⟩
  have hn := vertexCount_le hr
  have bound (L : List ℕ) (hL : L.length = i.1) (hB : ∀ a ∈ L, a ≤ i.1) : (bitEncode L).length ≤
      (2 * (bitEncode i).length + 1) * (4 * (bitEncode i).length + 3) :=
    (bounded_nat_list_encode_length_le L (i.1 + 1) (by omega)
      fun a ha => Nat.lt_succ_iff.2 (hB a ha)).trans (Nat.mul_le_mul (by omega) (by omega))
  have b₁ := bound (l.map Fin.val) (by simpa using hl) (by simp [Fin.is_le'])
  have b₂ := bound (List.ofFn X) (by simp) (by simpa [List.mem_ofFn] using fun a => (hb a).1)
  have b₃ := bound (List.ofFn Y) (by simp) (by simpa [List.mem_ofFn] using fun a => (hb a).2)
  simp only [PolyRaw.encode_pair, List.length_append, length_delimit]
  omega

/-- **HAMILTONIAN PATH on cubic planar graphs belongs to NP.** A yes-instance has a polynomially
bounded certificate checkable in polynomial time. -/
public theorem hamiltonianPathCubicPlanar_mem_NP :
    hamiltonianPathCubicPlanarDec ∈ Cslib.Complexity.NP := by
  have hN := polyCanonical_list polyCanonical_nat
  have hN' := polyDecodable_list polyDecodable_nat
  refine mem_NP_of_polyRaw
    (P := fun i => CubicPlanarWellFormed i ∧ HamiltonianPathUndirectedFeasible i)
    (polyCanonical_prod polyCanonical_nat
      (polyCanonical_list (polyCanonical_prod polyCanonical_nat polyCanonical_nat)))
    (polyDecodable_prod polyDecodable_nat
      (polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat)))
    (polyCanonical_prod hN (polyCanonical_prod hN hN))
    (polyDecodable_prod hN' (polyDecodable_prod hN' hN')) (fun x => ?_) polyRaw_check
    (fun _ _ => sound) (5 * ((2 * .X + 1) * (4 * .X + 3)) + 2)
    fun i h => by simpa using complete h.1 h.2
  cases hx : bitDecode (α := HamiltonianPathUndirectedInstance) x <;>
    simp [hamiltonianPathCubicPlanarDec, hx]

end MetaMathlibExt.Complexity.NPComplete.HamiltonianPathCubicPlanar
