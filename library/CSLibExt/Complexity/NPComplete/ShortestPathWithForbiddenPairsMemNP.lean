/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.ShortestPathWithForbiddenPairsDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier

/-!
# SHORTEST PATH WITH FORBIDDEN PAIRS belongs to NP

The certificate lists the interior vertices of a path from `s` to `f`. The verifier puts `s` before
them and `f` after them, removes repetitions, and checks that the instance is well formed and that
the resulting list is a path as the problem asks for. Removing repetitions leaves the single vertex
`s` when `s = f` and the interior is empty.

Every interior vertex of a simple path is an endpoint of a listed edge. So a yes-instance has an
accepted certificate whose encoded length is at most quadratic in that of the instance, even when
the binary vertex count is large.
-/

namespace MetaMathlibExt.Complexity.NPComplete.ShortestPathWithForbiddenPairs

open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop

private abbrev Inst := ShortestPathWithForbiddenPairsInstance

-- The start, the vertices `p` and the end, with only the last occurrence of each vertex kept.
private def route (i : Inst) (p : List ℕ) : List ℕ := (i.2.2.2.1 :: p ++ [i.2.2.2.2.1]).dedup

-- The instance is well formed and the route through `p` is a path as the problem asks for.
private def Accepts (i : Inst) (p : List ℕ) : Prop :=
  WellFormed i ∧ (route i p).head? = some i.2.2.2.1 ∧
    (route i p).IsChain (fun u v => (u, v) ∈ i.2.1 ∨ (v, u) ∈ i.2.1) ∧
    (∀ c ∈ i.2.2.1, c.1 ∈ route i p → c.2 ∈ route i p → c.1 = c.2) ∧
    (route i p).length ≤ i.2.2.2.2.2 + 1

private instance (i : Inst) (p : List ℕ) : Decidable (Accepts i p) := by
  unfold Accepts WellFormed
  infer_instance

private theorem sound {i : Inst} {p : List ℕ} (h : Accepts i p) :
    WellFormed i ∧ ShortestPathWithForbiddenPairsFeasible i := by
  obtain ⟨hw, hh, hc, hp, hk⟩ := h
  obtain ⟨t, ht⟩ : [i.2.2.2.2.1] <:+ route i p := by
    rw [route, List.dedup_append]
    exact List.suffix_union_right _ _
  exact ⟨hw, _, hh, List.getLast?_eq_some_iff.mpr ⟨t, ht.symm⟩, List.nodup_dedup _, hc, hp, hk⟩

-- Let `p` have no repetitions, and let every two consecutive entries of `p ++ [f]` be joined by an
-- edge in `E`, in either direction. Then the entries of `p` are endpoints of edges in `E`, and `p`
-- has encoded length at most `2 m (2 m + 1)`, `m` the encoded length of `E`.
private theorem short {E : List (ℕ × ℕ)} {p : List ℕ} {f : ℕ} (hn : p.Nodup)
    (hc : (p ++ [f]).IsChain fun u v => (u, v) ∈ E ∨ (v, u) ∈ E) :
    (bitEncode p).length ≤ 2 * (bitEncode E).length * (2 * (bitEncode E).length + 1) := by
  have hp : p ⊆ E.map Prod.fst ++ E.map Prod.snd := fun v hv => by
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hv
    have h := List.isChain_iff_getElem.mp hc k (by simpa using hk)
    rw [List.getElem_append_left hk] at h
    exact List.mem_append.mpr (h.imp (List.mem_map_of_mem (f := Prod.fst))
      (List.mem_map_of_mem (f := Prod.snd)))
  refine (PolyRaw.length_encode_list_le p _ fun v hv => ?_).trans (Nat.mul_le_mul_right _ ?_)
  · rcases List.mem_append.mp (hp hv) with h | h <;> obtain ⟨e, he, rfl⟩ := List.mem_map.mp h
    · exact (PolyRaw.length_encode_fst_le e).trans (PolyRaw.length_encode_mem_le he)
    · exact (PolyRaw.length_encode_snd_le e).trans (PolyRaw.length_encode_mem_le he)
  · have h₁ := (hn.subperm hp).length_le
    have h₂ := PolyRaw.length_le_encode_list E
    simp only [List.length_append, List.length_map] at h₁
    omega

-- A well-formed instance with a path as the problem asks for has an accepted certificate of encoded
-- length at most `2 m (2 m + 1)`, `m` the encoded length of the instance: the interior of the path.
private theorem complete {i : Inst} (hw : WellFormed i)
    (hf : ShortestPathWithForbiddenPairsFeasible i) : ∃ p, Accepts i p ∧
      (bitEncode p).length ≤ 2 * (bitEncode i).length * (2 * (bitEncode i).length + 1) := by
  obtain ⟨l, hh, hl, hn, hc, hr⟩ := hf
  obtain ⟨l, rfl⟩ := List.getLast?_eq_some_iff.mp hl
  cases l with
  | nil =>
    have h : route i [] = [i.2.2.2.2.1] := by
      rw [route, ← Option.some.inj hh]
      simp
    exact ⟨[], by rw [Accepts, h]; exact ⟨hw, hh, hc, hr⟩, by simp [PolyRaw.encode_nil]⟩
  | cons a p =>
    obtain rfl := Option.some.inj hh
    have h : route i p = _ := List.dedup_eq_self.mpr hn
    refine ⟨p, by rw [Accepts, h]; exact ⟨hw, hh, hc, hr⟩,
      (short (List.nodup_append.mp hn).1.tail hc.tail).trans ?_⟩
    have := (PolyRaw.length_encode_fst_le i.2).trans (PolyRaw.length_encode_snd_le i)
    gcongr

attribute [local fun_prop] PolyRaw.le PolyRaw.tail PolyRaw.zip in
open Classical in
private theorem polyAccepts : PolyRaw fun z : Inst × List ℕ => decide (Accepts z.1 z.2) := by
  have head (l : List ℕ) (s : ℕ) : l.head? = some s ↔ l.take 1 = [s] := by cases l <;> simp
  have chain (R : ℕ → ℕ → Prop) (l : List ℕ) :
      l.IsChain R ↔ ∀ e ∈ l.zip l.tail, R e.1 e.2 := by
    induction l with
    | nil => simp
    | cons a l ih => cases l <;> simp_all
  simp only [Accepts, WellFormed, route, head, chain, ← List.dedup_eq_self, ne_eq,
    List.decide_forall_mem, Bool.decide_and, Bool.decide_or, decide_not]
  simp only [imp_iff_not_or, Bool.decide_or, decide_not]
  fun_prop

/-- **SHORTEST PATH WITH FORBIDDEN PAIRS belongs to NP.** A yes-instance has a polynomially
bounded certificate checkable in polynomial time. -/
public theorem shortestPathWithForbiddenPairs_mem_NP :
    shortestPathWithForbiddenPairsDec ∈ Cslib.Complexity.NP := by
  have c := polyCanonical_nat
  have d := polyDecodable_nat
  have cp := polyCanonical_prod c c
  have dp := polyDecodable_prod d d
  have cE := polyCanonical_list cp
  have dE := polyDecodable_list dp
  refine mem_NP_of_polyRaw (α := Inst) (β := List ℕ)
    (polyCanonical_prod c (polyCanonical_prod cE (polyCanonical_prod cE (polyCanonical_prod c cp))))
    (polyDecodable_prod d (polyDecodable_prod dE (polyDecodable_prod dE (polyDecodable_prod d dp))))
    (polyCanonical_list c) (polyDecodable_list d)
    (P := fun i => WellFormed i ∧ ShortestPathWithForbiddenPairsFeasible i) (fun x => ?_)
    polyAccepts (fun _ _ h => sound (of_decide_eq_true h))
    (2 * Polynomial.X * (2 * Polynomial.X + 1)) fun i h => ?_
  · cases h : bitDecode (α := Inst) x <;> simp [shortestPathWithForbiddenPairsDec, h]
  · simpa using complete h.1 h.2

end MetaMathlibExt.Complexity.NPComplete.ShortestPathWithForbiddenPairs
