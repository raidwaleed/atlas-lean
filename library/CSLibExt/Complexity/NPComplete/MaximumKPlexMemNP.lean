/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MaximumKPlexDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLoops
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import Mathlib.Data.Finset.Fin

/-!
# MAXIMUM K-PLEX belongs to NP

For fixed `k`, the verifier checks that the decoded instance `(n, E, c)` is well formed and
that the certificate lists `c` distinct vertices below `n`. It filters the list to check that
each listed vertex has at least `c - k` neighbours in the list, without enumerating all `n`
vertices.

A `k`-plex with more than `k` vertices has no isolated vertex, so each of its vertices occurs
in `E`. Thus a `k`-plex has at most `k + 2 |E|` vertices. Each vertex takes at most as many
bits as the framed count `n`, so a yes-instance with canonical encoding of length `m` has an
accepted vertex list of encoded length at most `(k + m) * m`.

Source: derived here.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.MaximumKPlex

open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop
open Cslib.Complexity.PolyTimeKit

/-! ### The check on decoded instances -/

private def joined (E : List (ℕ × ℕ)) (a b : ℕ) : Bool :=
  decide (a ≠ b ∧ ((a, b) ∈ E ∨ (b, a) ∈ E))

private def check (k : ℕ) (z : MaximumKPlexInstance × List ℕ) : Bool :=
  let i := z.1
  let L := z.2
  let wf : Decidable (WellFormed i) := by unfold WellFormed; infer_instance
  decide (WellFormed i ∧ L.Nodup ∧ (∀ v ∈ L, v < i.1) ∧ L.length = i.2.2 ∧
    ∀ v ∈ L, L.length - k ≤ (L.filter fun u => joined i.2.1 v u).length)

attribute [local fun_prop] PolyRaw.le

private theorem checkPoly (k : ℕ) : PolyRaw (check k) := by
  unfold check
  simp only [WellFormed, joined, ← List.dedup_eq_self, List.decide_forall_mem,
    Bool.decide_and, Bool.decide_or, ne_eq, decide_not]
  fun_prop

private theorem graph_adj {n c : ℕ} {E : List (ℕ × ℕ)} (u v : Fin n) :
    (Graph (n, E, c)).Adj u v ↔ u ≠ v ∧ ((u.val, v.val) ∈ E ∨ (v.val, u.val) ∈ E) :=
  SimpleGraph.fromRel_adj _ _ _

-- Counting neighbours in a list without duplicates agrees with counting them in the set.
private theorem plex_iff {k n c : ℕ} {E : List (ℕ × ℕ)} {S : Finset (Fin n)} {L : List ℕ}
    (hd : L.Nodup) (hm : S.map Fin.valEmbedding = L.toFinset) :
    (L.length = c ∧ ∀ v ∈ L, L.length - k ≤ (L.filter (joined E v)).length) ↔
      S.card = c ∧ IsKPlex (Graph (n, E, c)) k S := by
  classical
  have hlen : L.length = S.card := by
    rw [← List.toFinset_card_of_nodup hd, ← hm, Finset.card_map]
  have hmem (v : ℕ) : v ∈ L ↔ v ∈ S.map Fin.valEmbedding := by simp [hm]
  have hcount (v : Fin n) : (L.filter (joined E v.val)).length =
      (S.filter fun u => (Graph (n, E, c)).Adj v u).card := by
    rw [← List.toFinset_card_of_nodup (hd.filter _), List.toFinset_filter, ← hm,
      Finset.filter_map, Finset.card_map]
    apply congrArg Finset.card
    apply Finset.filter_congr
    intro u _
    simp [joined, graph_adj, Fin.ext_iff]
  simp only [hlen, hmem, Finset.forall_mem_map, Fin.valEmbedding_apply, hcount, IsKPlex]

/-! ### The size of a `k`-plex -/

/-- A `k`-plex with more than `k` vertices has no isolated vertex, so it has at most `k + 2 |E|`
vertices. -/
private theorem card_le_of_isKPlex {k n c : ℕ} {E : List (ℕ × ℕ)} {S : Finset (Fin n)}
    (hk : IsKPlex (Graph (n, E, c)) k S) : S.card ≤ k + 2 * E.length := by
  classical
  by_cases hS : S.card ≤ k
  · omega
  let ends := E.map Prod.fst ++ E.map Prod.snd
  have hle : S.card ≤ ends.toFinset.card := by
    refine Finset.card_le_card_of_injOn Fin.val ?_ (fun _ _ _ _ h => Fin.ext h)
    intro v hv
    have hpos := lt_of_lt_of_le (Nat.sub_pos_of_lt (lt_of_not_ge hS)) (hk v hv)
    obtain ⟨u, hu⟩ := Finset.card_pos.mp hpos
    rw [Finset.mem_coe, List.mem_toFinset, List.mem_append]
    rcases ((graph_adj v u).mp (Finset.mem_filter.mp hu).2).2 with h | h
    · exact .inl (List.mem_map_of_mem (f := Prod.fst) h)
    · exact .inr (List.mem_map_of_mem (f := Prod.snd) h)
  have := hle.trans (List.toFinset_card_le _)
  simp only [ends, List.length_append, List.length_map] at this
  omega

/-! ### MAXIMUM K-PLEX belongs to NP -/

/-- **MAXIMUM $k$-PLEX belongs to NP for every natural number $k$.** Let $k$ be a natural number.
An instance is a triple $(n, E, c)$ of a natural number $n$, a list $E$ of pairs of natural numbers
and a natural number $c$. It is well formed when $c > 0$, no pair occurs twice in $E$, and every
pair $(u, v)$ in $E$ has $u < n$, $v < n$, $u \ne v$ and $(v, u) \notin E$; then $E$ lists the
edges of a simple graph $G$ on the vertices $\{0, \dots, n - 1\}$. A set $S$ of vertices is a
*$k$-plex* of $G$ when every vertex of $S$ is adjacent to at least $|S| - k$ vertices of $S$, where
the difference is $0$ when $|S| \le k$. The decision problem MAXIMUM $k$-PLEX accepts a bit string
exactly when it decodes, under the canonical bitstring encoding of such triples, to a well-formed
instance whose graph has a $k$-plex with exactly $c$ vertices. It belongs to NP: a yes-instance has
a polynomially bounded certificate checkable in polynomial time.

Source: derived here. -/
public theorem maximumKPlexDec_mem_NP (k : ℕ) : maximumKPlexDec k ∈ Cslib.Complexity.NP := by
  classical
  have cn := polyCanonical_nat
  have dn := polyDecodable_nat
  refine mem_NP_of_polyRaw (P := fun i => WellFormed i ∧ MaximumKPlexFeasible k i)
    (polyCanonical_prod cn (polyCanonical_prod (polyCanonical_list (polyCanonical_prod cn cn)) cn))
    (polyDecodable_prod dn (polyDecodable_prod (polyDecodable_list (polyDecodable_prod dn dn)) dn))
    (polyCanonical_list cn) (polyDecodable_list dn) (fun x => ?_) (checkPoly k) ?_
    ((Polynomial.C k + Polynomial.X) * Polynomial.X) ?_
  · cases hx : bitDecode (α := MaximumKPlexInstance) x <;> simp [maximumKPlexDec, hx]
  · rintro ⟨n, E, c⟩ L h
    simp only [check, decide_eq_true_eq] at h
    obtain ⟨hw, hd, hb, hp⟩ := h
    have hlt : ∀ v ∈ L.toFinset, v < n := by simpa only [List.mem_toFinset] using hb
    exact ⟨hw, L.toFinset.attachFin hlt,
      (plex_iff hd (Finset.map_valEmbedding_attachFin hlt)).mp hp⟩
  · rintro ⟨n, E, c⟩ ⟨hw, S, hS, hk⟩
    let L := (S.map Fin.valEmbedding).toList
    have hd : L.Nodup := Finset.nodup_toList _
    have hm : S.map Fin.valEmbedding = L.toFinset := (Finset.toList_toFinset _).symm
    have hb : ∀ v ∈ L, v < n := by
      simp only [L, Finset.mem_toList, Finset.forall_mem_map, Fin.valEmbedding_apply, Fin.isLt,
        implies_true]
    refine ⟨L, ?_, ?_⟩
    · simp only [check, decide_eq_true_eq]
      exact ⟨hw, hd, hb, (plex_iff hd hm).mpr ⟨hS, hk⟩⟩
    · refine (list_nat_encode_length_le L n.size fun v hv => Nat.size_le_size (hb v hv).le).trans ?_
      have hcard := card_le_of_isKPlex hk
      have hE := PolyRaw.length_le_encode_list E
      simp only [L, Finset.length_toList, Finset.card_map, Polynomial.eval_mul, Polynomial.eval_add,
        Polynomial.eval_C, Polynomial.eval_X, length_bitEncode_prod,
        BinaryNatEncoding.length_bitEncode]
      exact Nat.mul_le_mul (by omega) (by omega)

-- `hk` is kept from the wanted statement; the proof does not use it, as `maximumKPlexDec_mem_NP`
-- holds for every `k`.
set_option linter.unusedVariables false in
/-- **MAXIMUM K-PLEX belongs to NP for every fixed positive integer `k`.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
@[nolint unusedArguments]
public theorem maximumKPlex_mem_NP (k : ℕ) (hk : 1 ≤ k) :
    maximumKPlexDec k ∈ Cslib.Complexity.NP :=
  maximumKPlexDec_mem_NP k

end MetaMathlibExt.Complexity.NPComplete.MaximumKPlex
