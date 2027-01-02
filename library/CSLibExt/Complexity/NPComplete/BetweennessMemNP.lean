/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.BetweennessDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier

/-!
# BETWEENNESS belongs to NP

A certificate is a list `C` of pairs `(v, p)`, giving positions `p` to elements `v`. The check
`check i C` asks that every triple `(a, b, c)` of the instance has entries below `n` that are
pairwise distinct, that `C` gives each of `a`, `b`, `c` a position, and that every position `C`
gives `b` lies strictly between every position it gives `a` and every position it gives `c`.
Positions need not be distinct, and an element may be listed more than once.

* `check_sound`: sorting `0, …, n - 1` by the first position assigned to each element in a
  passing certificate (defaulting to `0`) gives a satisfying ordering of a well-formed instance.
* `check_complete`, `length_certificateOf_le`: for a well-formed instance with a satisfying
  permutation of `0, …, n - 1`, listing each entry of each triple at its index in the permutation
  gives a passing certificate of at most `(3 |x|)²` bits, where `x` is the canonical instance
  encoding. This construction need not list elements absent from the triples.
* `checkPoly`: the comparisons and nested searches on decoded inputs are raw polynomial-time.
* `betweenness_mem_NP`: BETWEENNESS belongs to NP by `mem_NP_of_polyRaw`.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.Betweenness

open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop

/-! ### The check on decoded instances -/

/-- The certificate: a position `p` for each pair `(v, p)` of an element `v`. -/
private abbrev Certificate := List (ℕ × ℕ)

/-- `y` lies strictly between `x` and `z`. -/
private def between (x y z : ℕ) : Bool :=
  decide (x < y) && decide (y < z) || decide (z < y) && decide (y < x)

/-- A triple whose entries are below `n` and pairwise distinct. -/
private def tripleOk (n : ℕ) (t : ℕ × ℕ × ℕ) : Bool :=
  decide (t.1 < n) && decide (t.2.1 < n) && decide (t.2.2 < n) &&
    !decide (t.1 = t.2.1) && !decide (t.1 = t.2.2) && !decide (t.2.1 = t.2.2)

/-- The certificate gives the element `v` a position. -/
private def listed (C : Certificate) (v : ℕ) : Bool :=
  C.any fun p => decide (p.1 = v)

/-- Every position that `C` gives the middle element of `t` lies strictly between every position
it gives the first element and every position it gives the last. -/
private def ordered (C : Certificate) (t : ℕ × ℕ × ℕ) : Bool :=
  C.all fun p => !decide (p.1 = t.1) || C.all fun q => !decide (q.1 = t.2.1) ||
    C.all fun r => !decide (r.1 = t.2.2) || between p.2 q.2 r.2

/-- The check of one triple of an instance with `n` elements. -/
private def tripleCheck (n : ℕ) (C : Certificate) (t : ℕ × ℕ × ℕ) : Bool :=
  tripleOk n t && listed C t.1 && listed C t.2.1 && listed C t.2.2 && ordered C t

/-- The check of a certificate against a decoded instance. -/
private def check (i : BetweennessInstance) (C : Certificate) : Bool :=
  i.2.all (tripleCheck i.1 C)

/-- The position of `v`: that of the first pair of `C` for `v`, and `0` without one. -/
private def posOf (C : Certificate) (v : ℕ) : ℕ :=
  ((C.find? fun p => decide (p.1 = v)).map Prod.snd).getD 0

private theorem posOf_mem {C : Certificate} {v : ℕ} (h : listed C v = true) :
    (v, posOf C v) ∈ C := by
  cases hf : C.find? (fun p => decide (p.1 = v)) with
  | none =>
    obtain ⟨p, hp, hpv⟩ := List.any_eq_true.1 h
    exact absurd hpv (List.find?_eq_none.1 hf p hp)
  | some q =>
    have hq := List.mem_of_find?_eq_some hf
    have hqv : q.1 = v := by simpa using List.find?_some hf
    simp only [posOf, hf, Option.map_some, Option.getD_some]
    rw [← hqv]
    exact hq

/-- The numbers `0, …, n - 1` sorted by `pos`. -/
private def sortBy (pos : ℕ → ℕ) (n : ℕ) : List ℕ :=
  (List.range n).mergeSort fun a b => decide (pos a ≤ pos b)

private theorem sortBy_perm (pos : ℕ → ℕ) (n : ℕ) : (sortBy pos n).Perm (List.range n) :=
  List.mergeSort_perm _ _

/-- Sorting by `pos` puts an element of smaller `pos` first. -/
private theorem idxOf_lt_idxOf_sortBy {pos : ℕ → ℕ} {n a b : ℕ} (ha : a < n) (hb : b < n)
    (h : pos a < pos b) : (sortBy pos n).idxOf a < (sortBy pos n).idxOf b := by
  have hsorted : (sortBy pos n).Pairwise fun x y => decide (pos x ≤ pos y) = true :=
    List.pairwise_mergeSort (fun x y z hxy hyz => by simp only [decide_eq_true_eq] at *; omega)
      (fun x y => by simp only [Bool.or_eq_true, decide_eq_true_eq]; omega) _
  have hia : (sortBy pos n).idxOf a < (sortBy pos n).length := List.idxOf_lt_length_of_mem
    ((sortBy_perm pos n).mem_iff.2 (List.mem_range.2 ha))
  have hib : (sortBy pos n).idxOf b < (sortBy pos n).length := List.idxOf_lt_length_of_mem
    ((sortBy_perm pos n).mem_iff.2 (List.mem_range.2 hb))
  by_contra hle
  rcases (Nat.not_lt.1 hle).lt_or_eq with hlt | heq
  · have := List.pairwise_iff_getElem.1 hsorted _ _ hib hia hlt
    rw [List.getElem_idxOf hib, List.getElem_idxOf hia, decide_eq_true_eq] at this
    omega
  · have hab : b = a := by
      rw [← List.getElem_idxOf hib, ← List.getElem_idxOf hia]
      simp only [heq]
    subst hab
    omega

/-- **Soundness.** A passing certificate gives a well-formed, feasible instance. -/
private theorem check_sound {i : BetweennessInstance} {C : Certificate}
    (h : check i C = true) : WellFormed i ∧ BetweennessFeasible i := by
  obtain ⟨n, T⟩ := i
  simp only [check, List.all_eq_true] at h
  have hok : ∀ t ∈ T, t.1 < n ∧ t.2.1 < n ∧ t.2.2 < n ∧ t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧
      t.2.1 ≠ t.2.2 := by
    intro t ht
    have := h t ht
    simp only [tripleCheck, tripleOk, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq,
      decide_eq_false_iff_not] at this
    exact ⟨this.1.1.1.1.1.1.1.1.1, this.1.1.1.1.1.1.1.1.2, this.1.1.1.1.1.1.1.2,
      this.1.1.1.1.1.1.2, this.1.1.1.1.1.2, this.1.1.1.1.2⟩
  refine ⟨hok, sortBy (posOf C) n, sortBy_perm _ _, fun t ht => ?_⟩
  have htc := h t ht
  simp only [tripleCheck, Bool.and_eq_true] at htc
  obtain ⟨⟨⟨⟨-, ha⟩, hb⟩, hc⟩, hord⟩ := htc
  have hbtw : between (posOf C t.1) (posOf C t.2.1) (posOf C t.2.2) = true := by
    simp only [ordered, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true',
      decide_eq_false_iff_not] at hord
    rcases hord _ (posOf_mem ha) with h₁ | h₁
    · exact absurd rfl h₁
    rcases h₁ _ (posOf_mem hb) with h₂ | h₂
    · exact absurd rfl h₂
    rcases h₂ _ (posOf_mem hc) with h₃ | h₃
    · exact absurd rfl h₃
    exact h₃
  obtain ⟨han, hbn, hcn, -⟩ := hok t ht
  simp only [between, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hbtw
  rcases hbtw with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · exact Or.inl ⟨idxOf_lt_idxOf_sortBy han hbn h₁, idxOf_lt_idxOf_sortBy hbn hcn h₂⟩
  · exact Or.inr ⟨idxOf_lt_idxOf_sortBy hcn hbn h₁, idxOf_lt_idxOf_sortBy hbn han h₂⟩

/-- The certificate of an ordering: each element of each triple at its index in the ordering. -/
private def certificateOf (T : List (ℕ × ℕ × ℕ)) (ord : List ℕ) : Certificate :=
  T.flatMap fun t => [(t.1, ord.idxOf t.1), (t.2.1, ord.idxOf t.2.1), (t.2.2, ord.idxOf t.2.2)]

private theorem mem_certificateOf {T : List (ℕ × ℕ × ℕ)} {ord : List ℕ} {p : ℕ × ℕ}
    (hp : p ∈ certificateOf T ord) :
    p.2 = ord.idxOf p.1 ∧ ∃ t ∈ T, p.1 = t.1 ∨ p.1 = t.2.1 ∨ p.1 = t.2.2 := by
  simp only [certificateOf, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hp
  obtain ⟨t, ht, rfl | rfl | rfl⟩ := hp
  · exact ⟨rfl, t, ht, Or.inl rfl⟩
  · exact ⟨rfl, t, ht, Or.inr (Or.inl rfl)⟩
  · exact ⟨rfl, t, ht, Or.inr (Or.inr rfl)⟩

/-- **Completeness.** A well-formed instance whose triples an ordering satisfies passes the
certificate of that ordering. -/
private theorem check_complete {i : BetweennessInstance} (hw : WellFormed i) {ord : List ℕ}
    (hord : ∀ t ∈ i.2, (ord.idxOf t.1 < ord.idxOf t.2.1 ∧ ord.idxOf t.2.1 < ord.idxOf t.2.2) ∨
      (ord.idxOf t.2.2 < ord.idxOf t.2.1 ∧ ord.idxOf t.2.1 < ord.idxOf t.1)) :
    check i (certificateOf i.2 ord) = true := by
  obtain ⟨n, T⟩ := i
  simp only [check, List.all_eq_true]
  intro t ht
  have hmem : ∀ v, (v = t.1 ∨ v = t.2.1 ∨ v = t.2.2) → (v, ord.idxOf v) ∈ certificateOf T ord := by
    intro v hv
    simp only [certificateOf, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]
    refine ⟨t, ht, ?_⟩
    rcases hv with rfl | rfl | rfl <;> simp
  have hlisted : ∀ v, (v = t.1 ∨ v = t.2.1 ∨ v = t.2.2) → listed (certificateOf T ord) v = true :=
    fun v hv => List.any_eq_true.2 ⟨_, hmem v hv, by simp⟩
  obtain ⟨han, hbn, hcn, hab, hac, hbc⟩ := hw t ht
  simp only [tripleCheck, Bool.and_eq_true]
  refine ⟨⟨⟨⟨?_, hlisted _ (Or.inl rfl)⟩, hlisted _ (Or.inr (Or.inl rfl))⟩,
    hlisted _ (Or.inr (Or.inr rfl))⟩, ?_⟩
  · simp [tripleOk, han, hbn, hcn, hab, hac, hbc]
  · simp only [ordered, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true',
      decide_eq_false_iff_not]
    intro p hp
    by_cases hpa : p.1 = t.1
    · refine Or.inr fun q hq => ?_
      by_cases hqb : q.1 = t.2.1
      · refine Or.inr fun r hr => ?_
        by_cases hrc : r.1 = t.2.2
        · right
          rw [(mem_certificateOf hp).1, (mem_certificateOf hq).1, (mem_certificateOf hr).1, hpa,
            hqb, hrc]
          simpa [between] using hord t ht
        · exact Or.inl hrc
      · exact Or.inl hqb
    · exact Or.inl hpa

/-! ### Polynomial-time verification and the length of the constructed witness -/

private theorem checkPoly : PolyRaw (fun z : BetweennessInstance × Certificate =>
    check z.1 z.2) := by
  unfold check tripleCheck tripleOk listed ordered between
  fun_prop

/-- For a well-formed instance with canonical encoding `x` and any permutation of `0, …, n - 1`,
`certificateOf` constructs a list whose encoding has at most `(3 |x|)²` bits. -/
private theorem length_certificateOf_le {i : BetweennessInstance} (hw : WellFormed i)
    {ord : List ℕ} (hperm : ord.Perm (List.range i.1)) :
    (bitEncode (certificateOf i.2 ord)).length ≤ (3 * (bitEncode i).length) ^ 2 := by
  refine (PolyRaw.length_encode_list_le _ (3 * i.1.size + 1) ?_).trans ?_
  · intro p hp
    obtain ⟨hp₂, t, ht, hv⟩ := mem_certificateOf hp
    obtain ⟨han, hbn, hcn, -⟩ := hw t ht
    have hvn : p.1 < i.1 := by
      rcases hv with h | h | h <;> rw [h] <;> assumption
    have hidx : ord.idxOf p.1 ≤ i.1 :=
      List.idxOf_le_length.trans (hperm.length_eq.trans List.length_range).le
    rw [BinaryNatEncoding.bitEncode_pair_nat_length, hp₂]
    have := Nat.size_le_size hvn.le
    have := Nat.size_le_size hidx
    omega
  · have hlen : (certificateOf i.2 ord).length = 3 * i.2.length := by
      simp [certificateOf, List.length_flatMap, Nat.mul_comm]
    rw [hlen, PolyRaw.length_encode_prod i, BinaryNatEncoding.length_bitEncode, pow_two]
    have := PolyRaw.length_le_encode_list i.2
    exact Nat.mul_le_mul (by omega) (by omega)

/-- **BETWEENNESS belongs to NP.** A yes-instance has a polynomially bounded certificate checkable
in polynomial time. -/
public theorem betweenness_mem_NP :
    betweennessDec ∈ Cslib.Complexity.NP := by
  classical
  have cn := polyCanonical_nat
  have cp := polyCanonical_prod cn cn
  have dn := polyDecodable_nat
  have dp := polyDecodable_prod dn dn
  refine mem_NP_of_polyRaw (P := fun i => WellFormed i ∧ BetweennessFeasible i)
    (polyCanonical_prod cn (polyCanonical_list (polyCanonical_prod cn cp)))
    (polyDecodable_prod dn (polyDecodable_list (polyDecodable_prod dn dp)))
    (polyCanonical_list cp) (polyDecodable_list dp) (fun x => ?_) checkPoly
    (fun _ _ h => check_sound h) ((Polynomial.C 3 * Polynomial.X) ^ 2) ?_
  · cases hx : bitDecode (α := BetweennessInstance) x <;> simp [betweennessDec, hx]
  · rintro i ⟨hw, ord, hperm, hord⟩
    exact ⟨certificateOf i.2 ord, check_complete hw hord,
      by simpa using length_certificateOf_le hw hperm⟩

end MetaMathlibExt.Complexity.NPComplete.Betweenness
