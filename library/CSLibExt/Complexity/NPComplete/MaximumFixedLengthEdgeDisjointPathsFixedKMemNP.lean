/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MaximumFixedLengthEdgeDisjointPathsFixedKDefs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier

/-!
# NP membership for fixed-length edge-disjoint paths

For fixed `K ≥ 4`, the verifier checks the decoded instance and a list of vertex lists.
It reads positions `0` through `K` in each row, defaulting to zero for missing entries.
It rejects duplicate rows and checks that different rows share no unordered edge.
For a yes-instance, `complete` builds one row of `K + 1` vertices per path. Their first
edges are distinct, so the number of rows is at most the length of the input edge list.
This gives a quadratic bound on the encoded length of the witness that `complete` builds
in terms of the canonical instance encoding.
-/

namespace MetaMathlibExt.Complexity.NPComplete.MaximumFixedLengthEdgeDisjointPathsFixedK

open MetaMathlibExt BitstringEncoding
open MathlibExt.Combinatorics.SimpleGraph.MengerEdgeWanted
open Cslib.Complexity.PolynomialEncoding FrameLoop
open Cslib.Complexity.Karp (edgeGraph)

private def Fits (n : ℕ) (E : List (ℕ × ℕ)) (s t K : ℕ) (v : ℕ → ℕ) : Prop :=
  v 0 = s ∧ v K = t ∧ (∀ i ≤ K, v i < n) ∧ (∀ i ≤ K, ∀ j ≤ K, v i = v j → i = j) ∧
    ∀ i < K, (v i, v (i + 1)) ∈ E ∨ (v (i + 1), v i) ∈ E

private def Separate (K : ℕ) (v u : ℕ → ℕ) : Prop :=
  ∀ i < K, ∀ j < K, s(v i, v (i + 1)) ≠ s(u j, u (j + 1))

private theorem realise {n : ℕ} {E : List (ℕ × ℕ)} {s t : Fin n} {K : ℕ} {v : ℕ → ℕ}
    (h : Fits n E s t K v) :
    ∃ p : (edgeGraph n E).Path s t, p.val.length = K ∧
      ∀ i ≤ K, (p.val.getVert i).val = v i := by
  induction K generalizing s v with
  | zero =>
    have he : s = t := Fin.ext (h.1.symm.trans h.2.1)
    subst t
    refine ⟨⟨.nil, by simp⟩, rfl, ?_⟩
    intro i hi
    obtain rfl : i = 0 := by omega
    exact h.1.symm
  | succ K ih =>
    obtain ⟨hs, ht, hb, hinj, he⟩ := h
    let a : Fin n := ⟨v 1, hb 1 (by omega)⟩
    have ha : (edgeGraph n E).Adj s a := by
      refine ⟨fun eq => ?_, ?_⟩
      · have := hinj 0 (by omega) 1 (by omega) (hs.trans (congrArg Fin.val eq))
        omega
      · simpa only [hs] using he 0 (by omega)
    obtain ⟨p, hp, hv⟩ := ih (s := a) (v := fun j => v (j + 1))
      ⟨rfl, ht, fun i hi => hb _ (by omega), fun i hi j hj hij =>
        Nat.succ.inj (hinj _ (by omega) _ (by omega) hij), fun i hi => he _ (by omega)⟩
    let q := SimpleGraph.Walk.cons ha p.val
    have hq : q.length = K + 1 := by simp [q, hp]
    have hval : ∀ i ≤ K + 1, (q.getVert i).val = v i := by
      rintro (_ | i) hi
      · exact hs.symm
      · simp only [q, SimpleGraph.Walk.getVert_cons_succ]
        exact hv i (by omega)
    refine ⟨⟨q, (SimpleGraph.Walk.IsPath.getVert_injOn_iff q).mp ?_⟩, hq, hval⟩
    intro i hi j hj hij
    change i ≤ q.length at hi
    change j ≤ q.length at hj
    rw [hq] at hi hj
    exact hinj i hi j hj (by rw [← hval i hi, ← hval j hj, hij])

private def vertex (p : List ℕ) (i : ℕ) : ℕ := p.getD i 0

private def Certified (n : ℕ) (E : List (ℕ × ℕ)) (s t J K : ℕ) (ps : List (List ℕ)) : Prop :=
  ps.length = J ∧ ps.Nodup ∧ (∀ p ∈ ps, Fits n E s t K (vertex p)) ∧
    ∀ p ∈ ps, ∀ q ∈ ps, p ≠ q → Separate K (vertex p) (vertex q)

private theorem sound {n s t J K : ℕ} {E : List (ℕ × ℕ)} {ps : List (List ℕ)}
    (hs : s < n) (ht : t < n) (h : Certified n E s t J K ps) :
    EdgeDisjointFeasible (n, E, s, t, J, K) := by
  obtain ⟨rfl, hn, hv, hd⟩ := h
  choose P hlen hval using fun j : Fin ps.length =>
    realise (s := ⟨s, hs⟩) (t := ⟨t, ht⟩) (hv _ (ps.get_mem j))
  refine ⟨hs, ht, P, ?_, hlen⟩
  change IsEdgeDisjointSTPaths P
  intro i j hij e hi hj
  obtain ⟨a, ha, hea⟩ := List.mem_iff_getElem.mp hi
  obtain ⟨b, hb, heb⟩ := List.mem_iff_getElem.mp hj
  rw [SimpleGraph.Walk.getElem_edges] at hea heb
  have hak : a < K := by rw [← hlen i]; simpa using ha
  have hbk : b < K := by rw [← hlen j]; simpa using hb
  apply hd _ (ps.get_mem i) _ (ps.get_mem j) (fun eq => hij (hn.get_inj_iff.mp eq)) a hak b hbk
  rw [← hval i a hak.le, ← hval i (a + 1) hak, ← hval j b hbk.le, ← hval j (b + 1) hbk]
  exact congrArg (Sym2.map Fin.val) (hea.trans heb.symm)

private theorem complete {n s t J K : ℕ} {E : List (ℕ × ℕ)} (hK : 0 < K)
    (h : EdgeDisjointFeasible (n, E, s, t, J, K)) :
    ∃ ps, Certified n E s t J K ps ∧ (bitEncode ps).length ≤
      let m := (bitEncode (n, E, s, t, J)).length
      m * (2 * ((K + 1) * (2 * m + 1)) + 1) := by
  classical
  obtain ⟨hs, ht, P, hd, hl⟩ := h
  change Fin J → (edgeGraph n E).Path ⟨s, hs⟩ ⟨t, ht⟩ at P
  change ∀ j, (P j).val.length = K at hl
  let row (j : Fin J) := List.ofFn fun i : Fin (K + 1) => ((P j).val.getVert i.val).val
  have readAt (j : Fin J) (i : ℕ) (hi : i ≤ K) :
      vertex (row j) i = ((P j).val.getVert i).val := by
    rw [vertex, List.getD_eq_getElem _ _ (by simpa [row] using hi), List.getElem_ofFn]
  have fit (j : Fin J) : Fits n E s t K (vertex (row j)) := by
    refine ⟨?_, ?_, fun i hi => ?_, fun a ha b hb eq => ?_, fun a ha => ?_⟩
    · rw [readAt j 0 (by omega), SimpleGraph.Walk.getVert_zero]
    · rw [readAt j K le_rfl, ← hl j, SimpleGraph.Walk.getVert_length]
    · rw [readAt j i hi]
      exact Fin.isLt _
    · rw [readAt j a ha, readAt j b hb] at eq
      exact (P j).property.getVert_injOn (show a ≤ (P j).val.length by rwa [hl])
        (show b ≤ (P j).val.length by rwa [hl]) (Fin.ext eq)
    · rw [readAt j a ha.le, readAt j (a + 1) ha]
      exact ((P j).val.adj_getVert_succ (show a < (P j).val.length by rwa [hl])).2
  have sep (i j : Fin J) (hne : i ≠ j) : Separate K (vertex (row i)) (vertex (row j)) := by
    intro a ha b hb he
    rw [readAt i a ha.le, readAt i (a + 1) ha, readAt j b hb.le, readAt j (b + 1) hb] at he
    have he' : s((P i).val.getVert a, (P i).val.getVert (a + 1)) =
        s((P j).val.getVert b, (P j).val.getVert (b + 1)) :=
      Sym2.map.injective Fin.val_injective he
    exact hd i j hne _ (((P i).val.mk_mem_edges_iff_exists).mpr ⟨a, by rwa [hl], he'⟩)
      (((P j).val.mk_mem_edges_iff_exists).mpr ⟨b, by rwa [hl], rfl⟩)
  have inj : Function.Injective row := by
    intro i j hij
    by_contra hne
    exact sep i j hne 0 hK 0 hK (by rw [hij])
  refine ⟨List.ofFn row, ⟨List.length_ofFn, List.nodup_ofFn.mpr inj, ?_, ?_⟩, ?_⟩
  · intro p hp
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hp
    exact fit j
  · intro p hp q hq hne
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hp
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hq
    exact sep i j fun eq => hne (congrArg row eq)
  · -- Distinct first edges give a bound in terms of the actual input, even for sparse graphs.
    let first (i : Fin J) := s(vertex (row i) 0, vertex (row i) 1)
    let edges := E.map fun e => s(e.1, e.2)
    let m := (bitEncode (n, E, s, t, J)).length
    have hJ : J ≤ m := by
      have hcard : (Finset.univ : Finset (Fin J)).card ≤ edges.toFinset.card := by
        apply Finset.card_le_card_of_injOn first
        · intro i _
          apply List.mem_toFinset.mpr
          rcases (fit i).2.2.2.2 0 hK with he | he
          · exact List.mem_map.mpr ⟨_, he, rfl⟩
          · exact List.mem_map.mpr ⟨_, he, Sym2.eq_swap⟩
        · intro i _ j _ eq
          exact by_contra fun hne => sep i j hne 0 hK 0 hK eq
      have hE : E.length ≤ m := (PolyRaw.length_le_encode_list E).trans
        ((PolyRaw.length_encode_fst_le (E, s, t, J)).trans
          (PolyRaw.length_encode_snd_le (n, E, s, t, J)))
      exact le_trans (by simpa [edges] using hcard.trans (List.toFinset_card_le edges)) hE
    have hb := PolyRaw.length_encode_list_le (List.ofFn row) ((K + 1) * (2 * m + 1)) (by
      intro r hr
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hr
      have hrlen : (row i).length = K + 1 := List.length_ofFn
      rw [← hrlen]
      apply PolyRaw.length_encode_list_le
      intro a ha
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp ha
      exact (PolyRaw.length_encode_nat_mono (Fin.isLt _).le).trans
        (PolyRaw.length_encode_fst_le (n, E, s, t, J)))
    rw [List.length_ofFn] at hb
    exact hb.trans (Nat.mul_le_mul_right _ hJ)

private def inputCheck (K : ℕ) (a : FixedLengthInstance) : Bool :=
  let n := a.1
  let E := a.2.1
  let s := a.2.2.1
  let t := a.2.2.2.1
  let J := a.2.2.2.2
  decide ((E.dedup = E ∧ ∀ e ∈ E, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2 ∧ (e.2, e.1) ∉ E) ∧
    s < n ∧ t < n ∧ s ≠ t ∧ 0 < J ∧ J ≤ n ∧ 0 < K ∧ K ≤ n)

private def rowsCheck (K : ℕ) (a : FixedLengthInstance) (ps : List (List ℕ)) : Bool :=
  let E := a.2.1
  decide (ps.length = a.2.2.2.2 ∧ ps.dedup = ps ∧
    (∀ p ∈ ps, vertex p 0 = a.2.2.1 ∧ vertex p K = a.2.2.2.1 ∧
      (∀ i ∈ List.range (K + 1), vertex p i < a.1) ∧
      (∀ i ∈ List.range (K + 1), ∀ j ∈ List.range (K + 1), vertex p i ≠ vertex p j ∨ i = j) ∧
      ∀ i ∈ List.range K, (vertex p i, vertex p (i + 1)) ∈ E ∨
        (vertex p (i + 1), vertex p i) ∈ E) ∧
    ∀ p ∈ ps, ∀ q ∈ ps, p = q ∨ ∀ i ∈ List.range K, ∀ j ∈ List.range K,
      s(vertex p i, vertex p (i + 1)) ≠ s(vertex q j, vertex q (j + 1)))

private theorem rowsCheck_iff (n s t J K : ℕ) (E : List (ℕ × ℕ)) (ps : List (List ℕ)) :
    rowsCheck K (n, E, s, t, J) ps = true ↔ Certified n E s t J K ps := by
  simp only [rowsCheck, decide_eq_true_eq, List.dedup_eq_self, List.mem_range, Nat.lt_succ_iff,
    Certified, Fits, Separate, imp_iff_not_or, ne_eq, not_not]

attribute [local fun_prop] PolyRaw.le

private theorem polyVerify (K : ℕ) : PolyRaw (fun z : FixedLengthInstance × List (List ℕ) =>
    inputCheck K z.1 && rowsCheck K z.1 z.2) := by
  simp only [inputCheck, rowsCheck, vertex, Bool.decide_and, List.decide_forall_mem,
    Bool.decide_or, ne_eq, decide_not, Sym2.eq_iff]
  fun_prop

/-- **MAXIMUM FIXED-LENGTH EDGE-DISJOINT PATHS belongs to NP for every fixed `K ≥ 4`.** A
yes-instance has a polynomially bounded certificate checkable in polynomial time. -/
public theorem maximumFixedLengthEdgeDisjointPathsFixedK_mem_NP (K : ℕ) (hK : 4 ≤ K) :
    fixedLengthDec K ∈ Cslib.Complexity.NP := by
  have hc := polyCanonical_nat
  have hd := polyDecodable_nat
  open Polynomial in
    refine mem_NP_of_polyRaw
      (polyCanonical_prod hc (polyCanonical_prod (polyCanonical_list (polyCanonical_prod hc hc))
        (polyCanonical_prod hc (polyCanonical_prod hc hc))))
      (polyDecodable_prod hd (polyDecodable_prod (polyDecodable_list (polyDecodable_prod hd hd))
        (polyDecodable_prod hd (polyDecodable_prod hd hd))))
      (polyCanonical_list (polyCanonical_list hc)) (polyDecodable_list (polyDecodable_list hd))
      (P := fun a => inputCheck K a = true ∧ EdgeDisjointFeasible (withLength a K))
      ?_ (polyVerify K) ?_ (X * (2 * (C (K + 1) * (2 * X + 1)) + 1)) ?_
  · intro x
    cases hx : bitDecode (α := FixedLengthInstance) x with
    | none => simp [fixedLengthDec, hx]
    | some a =>
      simp only [fixedLengthDec, hx, inputCheck, Option.some.injEq, exists_eq_left',
        decide_eq_true_eq, List.dedup_eq_self]
      rfl
  · rintro ⟨n, E, s, t, J⟩ ps h
    rw [Bool.and_eq_true, rowsCheck_iff] at h
    refine ⟨h.1, ?_⟩
    have hw := of_decide_eq_true h.1
    exact sound hw.2.1 hw.2.2.1 h.2
  · rintro ⟨n, E, s, t, J⟩ ⟨hw, hf⟩
    obtain ⟨ps, hp, hb⟩ := complete (K := K) (by omega) hf
    refine ⟨ps, ?_, by simpa using hb⟩
    rw [Bool.and_eq_true, rowsCheck_iff]
    exact ⟨hw, hp⟩

end MetaMathlibExt.Complexity.NPComplete.MaximumFixedLengthEdgeDisjointPathsFixedK
