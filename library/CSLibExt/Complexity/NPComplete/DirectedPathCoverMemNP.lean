/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.DirectedPathCoverDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLoops
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier

/-!
# DIRECTED PATH COVER belongs to NP

A certificate for an instance `(n, E, K)` is a list `P` of paths. It need not cover all vertices:
every vertex below `n` on no path of `P` counts as a one-vertex path, which is never listed. This
matters when `n` is large and most vertices are on no arc. If the paths of `P` list `b` vertices,
all distinct and below `n`, then the cover has `|P| + (n - b)` paths. The check `Check i P` asks
that the instance is well formed, that `|P| + n ≤ K + b`, that the listed vertices are distinct and
below `n`, and that consecutive vertices of a listed path are joined by arcs.

* `sound`: if the check passes, the instance is well formed, and the listed paths and the
  one-vertex paths of the other vertices form a cover by at most `K` paths.
* `complete`: for a well-formed instance with a cover by at most `K` paths, the distinct paths of
  the cover with at least two vertices pass the check. Their vertices are ends of arcs, so these
  paths list at most `2 |E|` vertices, and the encoding of this list of paths has at most `X²` bits,
  where `X` is the length of the encoding of the instance.
* `polyCheck`: the check is a raw polynomial-time test on decoded values.
* `directedPathCover_mem_NP`: DIRECTED PATH COVER belongs to NP, by
  `Cslib.Complexity.PolynomialEncoding.mem_NP_of_polyRaw`.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.DirectedPathCover

open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop

/-- The check of a list `P` of paths against a decoded instance `(n, E, K)`: the instance is well
formed; `|P| + n ≤ K + b`, where `b` is the number of vertices that the paths of `P` list; the
listed vertices are distinct and below `n`; and consecutive vertices of a listed path are joined by
arcs. -/
private def Check (i : DirectedPathCoverInstance) (P : List (List ℕ)) : Prop :=
  WellFormed i ∧ P.length + i.1 ≤ i.2.2 + P.flatten.length ∧ P.flatten.Nodup ∧
    (∀ v ∈ P.flatten, v < i.1) ∧
    ∀ p ∈ P, ∀ j ∈ List.range p.length, p.length ≤ j + 1 ∨ (p.getD j 0, p.getD (j + 1) 0) ∈ i.2.1

private instance instDecidableCheck (i : DirectedPathCoverInstance) (P : List (List ℕ)) :
    Decidable (Check i P) := by
  unfold Check WellFormed
  infer_instance

/-- **Soundness.** A list of paths that passes the check gives a well-formed instance with a cover
by at most `K` paths: the listed paths and a one-vertex path for every other vertex. -/
private theorem sound {i : DirectedPathCoverInstance} {P : List (List ℕ)} (h : Check i P) :
    WellFormed i ∧ DirectedPathCoverFeasible i := by
  obtain ⟨n, E, K⟩ := i
  obtain ⟨hw, hK, hnd, hlt, harc⟩ := h
  let C := P ++ ((List.range n).filter (· ∉ P.flatten)).map ([·])
  have hC : C.flatten = P.flatten ++ (List.range n).filter (· ∉ P.flatten) := by
    simp [C, ← List.flatMap_def]
  have hCnd : C.flatten.Nodup := hC ▸ hnd.append (List.nodup_range.filter _) fun v hv hU => by
    simpa [hv] using (List.mem_filter.1 hU).2
  have hCn : ∀ v, v ∈ C.flatten ↔ v < n := by grind
  have hlen := (hCnd.subperm fun v hv => List.mem_range.2 ((hCn v).1 hv)).length_le
  refine ⟨hw, C, ?_, fun p hp => ⟨(List.nodup_flatten.1 hCnd).1 p hp,
    fun v hv => (hCn v).1 (List.mem_flatten.2 ⟨p, hp, hv⟩), fun j hj => ?_⟩, fun v hv => ?_⟩
  · simp only [hC, C, List.length_append, List.length_map, List.length_range] at hlen hK ⊢
    omega
  · rcases List.mem_append.1 hp with hp | hp
    · simpa [DAdj] using (harc p hp j (by simp; omega)).resolve_left (by omega)
    · obtain ⟨v, -, rfl⟩ := List.mem_map.1 hp
      simp at hj
  · obtain ⟨p, hp, hvp⟩ := List.mem_flatten.1 ((hCn v).2 hv)
    refine ⟨p, hp, hvp, fun q hq hvq => ?_⟩
    by_contra hne
    exact (List.nodup_flatten.1 hCnd).2.forall hq hp hne hvq hvp

-- The length of the canonical encoding of a list of lists, from that of the concatenated list.
private theorem length_encode_lists (P : List (List ℕ)) :
    (bitEncode P).length = 2 * (bitEncode P.flatten).length + P.length := by
  induction P with
  | nil => rfl
  | cons p P ih => grind [PolyRaw.encode_cons, PolyRaw.encode_append, length_delimit]

-- Dropping the lists with fewer than two entries from a list of lists removes at least as many
-- lists as entries, and leaves at least as many entries as lists.
private theorem length_filter_lists (l : List (List ℕ)) :
    (l.filter (2 ≤ ·.length)).length + l.flatten.length ≤
        l.length + (l.filter (2 ≤ ·.length)).flatten.length ∧
      (l.filter (2 ≤ ·.length)).length ≤ (l.filter (2 ≤ ·.length)).flatten.length := by
  induction l with grind

/-- **Completeness.** A well-formed instance with a cover by at most `K` paths has a list of paths
that passes the check and whose encoding is at most as long as the square of the length of the
encoding of the instance: the distinct paths of the cover with at least two vertices. -/
private theorem complete {i : DirectedPathCoverInstance} (hw : WellFormed i)
    (hf : DirectedPathCoverFeasible i) :
    ∃ P, Check i P ∧ (bitEncode P).length ≤ (bitEncode i).length ^ 2 := by
  obtain ⟨n, E, K⟩ := i
  obtain ⟨paths, hK, hpaths, hcov⟩ := hf
  dsimp only at hK hpaths hcov
  let P := paths.dedup.filter (2 ≤ ·.length)
  have hP {p} (hp : p ∈ P) : p ∈ paths ∧ 2 ≤ p.length := by simpa [P] using hp
  have hnd : P.flatten.Nodup := by
    refine List.nodup_flatten.2 ⟨fun p hp => (hpaths p (hP hp).1).1,
      ((List.nodup_dedup _).filter _).pairwise_of_forall_ne fun p hp q hq hne v hvp hvq => ?_⟩
    obtain ⟨r, -, -, hr⟩ := hcov v ((hpaths p (hP hp).1).2.1 v hvp)
    exact hne ((hr p (hP hp).1 hvp).trans (hr q (hP hq).1 hvq).symm)
  have hlt : ∀ v ∈ P.flatten, v < n := fun v hv => by
    obtain ⟨p, hp, hvp⟩ := List.mem_flatten.1 hv
    exact (hpaths p (hP hp).1).2.1 v hvp
  obtain ⟨hlen, hPS⟩ : P.length + _ ≤ _ + P.flatten.length ∧ P.length ≤ P.flatten.length :=
    length_filter_lists paths.dedup
  have hn : n ≤ paths.dedup.flatten.length :=
    List.length_range.ge.trans (List.nodup_range.subperm fun v hv => by
      obtain ⟨p, hp, hvp, -⟩ := hcov v (List.mem_range.1 hv)
      exact List.mem_flatten.2 ⟨p, List.mem_dedup.2 hp, hvp⟩).length_le
  refine ⟨P, ⟨hw, ?_, hnd, hlt, fun p hp j _ => or_iff_not_imp_left.2 fun hj => ?_⟩, ?_⟩
  · have := (List.dedup_sublist paths).length_le
    dsimp only
    omega
  · simpa [DAdj] using (hpaths p (hP hp).1).2.2 j (by omega)
  · -- Every vertex of a path with at least two vertices is an end of an arc.
    have hends : P.flatten ⊆ E.map Prod.fst ++ E.map Prod.snd := fun v hv => by
      obtain ⟨p, hp, hvp⟩ := List.mem_flatten.1 hv
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hvp
      have h2 := (hP hp).2
      have harc := (hpaths p (hP hp).1).2.2
      simp only [DAdj, List.contains_iff_mem] at harc
      have := harc j
      have := harc (j - 1)
      grind
    have hS := (hnd.subperm hends).length_le
    have hE := PolyRaw.length_le_encode_list E
    have hb := list_nat_encode_length_le P.flatten n.size fun v hv => Nat.size_le_size (hlt v hv).le
    simp only [List.length_append, List.length_map] at hS
    have := Nat.mul_le_mul_right (2 * n.size + 1) (hS.trans (Nat.add_le_add hE hE))
    rw [length_encode_lists]
    simp only [PolyRaw.encode_prod, List.length_append, length_delimit,
      BinaryNatEncoding.length_bitEncode]
    refine le_trans ?_ (Nat.pow_le_pow_left
      (show 2 * n.size + 2 * (bitEncode E).length + 2 ≤ _ by omega) 2)
    nlinarith

attribute [local fun_prop] PolyRaw.le in
private theorem polyCheck : PolyRaw fun q : DirectedPathCoverInstance × List (List ℕ) =>
    decide (Check q.1 q.2) := by
  simp only [Check, WellFormed, ← List.dedup_eq_self, ne_eq, Bool.decide_and, Bool.decide_or,
    decide_not, List.decide_forall_mem]
  fun_prop

/-- **DIRECTED PATH COVER belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem directedPathCover_mem_NP :
    directedPathCoverDec ∈ Cslib.Complexity.NP := by
  have cn := polyCanonical_nat
  have dn := polyDecodable_nat
  refine mem_NP_of_polyRaw (α := DirectedPathCoverInstance) (β := List (List ℕ))
    (polyCanonical_prod cn (polyCanonical_prod (polyCanonical_list (polyCanonical_prod cn cn)) cn))
    (polyDecodable_prod dn (polyDecodable_prod (polyDecodable_list (polyDecodable_prod dn dn)) dn))
    (polyCanonical_list (polyCanonical_list cn)) (polyDecodable_list (polyDecodable_list dn))
    (P := fun i => WellFormed i ∧ DirectedPathCoverFeasible i) (fun x => ?_) polyCheck
    (fun _ _ h => sound (of_decide_eq_true h)) (Polynomial.X ^ 2) fun i h => ?_
  · cases h : bitDecode (α := DirectedPathCoverInstance) x <;> simp [directedPathCoverDec, h]
  · simpa using complete h.1 h.2

end MetaMathlibExt.Complexity.NPComplete.DirectedPathCover
