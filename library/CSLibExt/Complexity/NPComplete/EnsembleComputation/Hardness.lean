/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.EnsembleComputationDefs
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Computability.Complexity.Karp.Clique
import CSLibExt.Complexity.NPComplete.EnsembleComputation.Certificate
import CSLibExt.Computability.Complexity.DensestKSubgraph.Internal.Hardness.Reduction
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryNatGcd
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import MathlibExt.Computability.TuringMachine.Composition

/-!
# VERTEX COVER reduces to ENSEMBLE COMPUTATION

This module proves `vertexCoverDec_polyManyOneRed_ensembleComputation`: VERTEX COVER
(`Cslib.Complexity.Karp.vertexCoverDec`: does a graph on `n` vertices have a vertex cover of
exactly `k` vertices?) reduces to ENSEMBLE COMPUTATION (`ensembleComputationDec`) by a
polynomial-time many-one reduction.

The map. For a bit string that encodes a VERTEX COVER instance (`k` ones, a zero, `n` ones, a
zero, then exactly one bit for each pair `i < j < n`) with `k ≤ n`, whose graph has the edge list
`E` (each edge `(u, v)` with `u < v`, in encoding order), the map returns the encoding of the
ENSEMBLE COMPUTATION instance with `m = n + 1`, so `A = {0, …, n}`, with one member `[u, v, n]`
(the set `{u, v, n}`) for each edge `(u, v)` of `E`, and with the bound `J = k + |E|` when
`k + |E|` is positive and `J = 1` when `k = 0` and `E` is empty. The map sends each of the
following bit strings to the encoding of the instance `rejected = (0, [], 0)`, which is not well
formed because its bound is zero: a bit string that does not begin with two unary numbers (runs
of ones, each ended by a zero), a bit string that begins with them but has the wrong number of
pair bits, and a bit string that encodes an instance with `k > n`.

Yes-instances. A vertex cover `S` of exactly `k` vertices gives a sequence of `k + |E|` unions with
disjoint operands, and `k + |E| ≤ J`: first `{v} ∪ {n}` for each `v ∈ S`, then, for each edge,
`{u, n} ∪ {w}`, where `u` is an endpoint of the edge in `S` and `w` is the other endpoint.

No-instances. Let a sequence of at most `J` unions, each operand a singleton `{a}` or an earlier
result, the two disjoint or not, produce every member `{u, v, n}`. Two operands with at most one
element each have a union of at most two elements, so a union that produces `{u, v, n}` has an
operand that is an earlier result with two or three elements, a subset of `{u, v, n}`; following
back the operands equal to `{u, v, n}`, some union produces a two-element subset of `{u, v, n}`.
These two-element results differ from the `|E|` members, which have three elements, so there are at
most `J - |E|` of them, and a vertex other than `n` from each of them gives a vertex cover with at
most `J - |E|` vertices. When `k + |E|` is positive this is at most `k`; when `k = 0` and `E` is
empty the empty set is a vertex cover. Since `k ≤ n`, adding vertices gives a vertex cover of
exactly `k` vertices.

Polynomial time. The map first applies the polynomial-time map
`CliqueCorrect.cliqueToDensest`, which sends a bit string that encodes a VERTEX COVER instance
to the encoding of the tuple `(n, E, k, k.choose 2)` and every other bit string to the empty bit
string, which decodes to no tuple. It then builds the instance from the decoded tuple with the
raw polynomial-time maps of `Cslib.Complexity.PolynomialEncoding.PolyRaw` (binary addition and
comparison, maps over lists).

Source: M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of
NP-Completeness*, W. H. Freeman (1979), problem [PO9] ENSEMBLE COMPUTATION and Theorem 3.6 in
Section 3.2.2 (not read; unverified).
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.EnsembleComputation

section Helpers

open BitstringEncoding Cslib.Complexity.Karp
open Cslib.Complexity.DensestKSubgraph.Internal.CliqueCorrect
open Cslib.Complexity.DensestKSubgraph.Internal.CliqueReduction (isPolyTime_cliqueToDensest)
open Cslib.Complexity.PolynomialEncoding FrameLoop
open Verification (val side part rowOk opOk checkW checkC ok ok_sound)

/-! ### The map -/

-- The list `[u, v, n]` of an edge `(u, v)`; it is strictly increasing when `u < v < n`.
private def member (n : ℕ) (e : ℕ × ℕ) : List ℕ := [e.1, e.2, n]

-- The bound `k + l` on the number of unions, or `1` when `k + l = 0`.
private def bound (k l : ℕ) : ℕ := if 0 < k + l then k + l else 1

-- The instance built from `n`, the edge list and `k`.
private def image (n : ℕ) (es : List (ℕ × ℕ)) (k : ℕ) : EnsembleComputationInstance :=
  (n + 1, es.map (member n), bound k es.length)

-- The malformed instance (its bound is zero).
private def rejected : EnsembleComputationInstance := (0, [], 0)

-- On `(n, E, k, _)`: `image n E k` when `k < n + 1`, and `rejected` otherwise.
private def convert (g : ℕ × List (ℕ × ℕ) × ℕ × ℕ) : EnsembleComputationInstance :=
  if decide (g.2.2.1 < g.1 + 1) then image g.1 g.2.1 g.2.2.1 else rejected

private theorem polyConvert : PolyRaw convert := by
  have hn : PolyRaw (fun g : ℕ × List (ℕ × ℕ) × ℕ × ℕ => g.1) := PolyRaw.fst
  have hes : PolyRaw (fun g : ℕ × List (ℕ × ℕ) × ℕ × ℕ => g.2.1) :=
    PolyRaw.comp PolyRaw.snd PolyRaw.fst
  have hk : PolyRaw (fun g : ℕ × List (ℕ × ℕ) × ℕ × ℕ => g.2.2.1) :=
    PolyRaw.comp (PolyRaw.comp PolyRaw.snd PolyRaw.snd) PolyRaw.fst
  have hn1 : PolyRaw (fun g : ℕ × List (ℕ × ℕ) × ℕ × ℕ => g.1 + 1) :=
    PolyRaw.comp hn PolyRaw.succ
  have hsum : PolyRaw (fun g : ℕ × List (ℕ × ℕ) × ℕ × ℕ => g.2.2.1 + g.2.1.length) :=
    PolyRaw.comp (PolyRaw.pair hk (PolyRaw.comp hes PolyRaw.length))
      BinaryNatGcd.raw_natAdd
  have hbound : PolyRaw (fun g : ℕ × List (ℕ × ℕ) × ℕ × ℕ => bound g.2.2.1 g.2.1.length) :=
    (PolyRaw.ite (PolyRaw.comp (PolyRaw.pair (PolyRaw.const 0) hsum) PolyRaw.natLt) hsum
      (PolyRaw.const 1)).congr fun g => by simp [bound]
  have hmember : PolyRaw (fun p : (ℕ × List (ℕ × ℕ) × ℕ × ℕ) × (ℕ × ℕ) => member p.1.1 p.2) :=
    PolyRaw.cons (PolyRaw.comp PolyRaw.snd PolyRaw.fst)
      (PolyRaw.cons (PolyRaw.comp PolyRaw.snd PolyRaw.snd)
        (PolyRaw.singleton (PolyRaw.comp PolyRaw.fst PolyRaw.fst)))
  have hmembers : PolyRaw (fun g : ℕ × List (ℕ × ℕ) × ℕ × ℕ => g.2.1.map (member g.1)) :=
    PolyRaw.listMap (f := fun g e => member g.1 e) hes hmember
  exact PolyRaw.ite (PolyRaw.comp (PolyRaw.pair hk hn1) PolyRaw.natLt)
    (PolyRaw.pair hn1 (PolyRaw.pair hmembers hbound)) (PolyRaw.const rejected)

-- The map on bit strings, before encoding.
private def reduce (x : List Bool) : EnsembleComputationInstance :=
  (bitDecode (α := ℕ × List (ℕ × ℕ) × ℕ × ℕ) (cliqueToDensest x)).elim rejected convert

private theorem polyReduce : Cslib.Complexity.IsPolyTime (fun x => bitEncode (reduce x)) := by
  have hc := polyCanonical_prod polyCanonical_nat
    (polyCanonical_prod (polyCanonical_list (polyCanonical_prod polyCanonical_nat
      polyCanonical_nat)) (polyCanonical_prod polyCanonical_nat polyCanonical_nat))
  have hd := polyDecodable_prod polyDecodable_nat
    (polyDecodable_prod (polyDecodable_list (polyDecodable_prod polyDecodable_nat
      polyDecodable_nat)) (polyDecodable_prod polyDecodable_nat polyDecodable_nat))
  have h := PolyRaw.decodeElim hc hd polyConvert rejected
  exact (isPolyTime_cliqueToDensest.comp h).comp KeyTheorems.PHCollapse.polyEncode

/-! ### Decisions on the encoded instances -/

private theorem dec_bitEncode (i : EnsembleComputationInstance) :
    ensembleComputationDec (bitEncode i) = true ↔
      WellFormed i ∧ EnsembleComputationFeasible i := by
  simp [ensembleComputationDec, bitDecode_bitEncode]

private theorem dec_rejected : ensembleComputationDec (bitEncode rejected) = false := by
  rw [Bool.eq_false_iff, ne_eq, dec_bitEncode]
  exact fun h => absurd h.1.2.2 (by simp [rejected])

/-! ### Vertex covers of the encoded graph -/

private theorem isVertexCover_iff {n : ℕ} {bits : List Bool}
    (hl : bits.length = (pairs n).length) (s : Finset (Fin n)) :
    (toGraph n bits).IsVertexCover (s : Set (Fin n)) ↔
      ∀ e ∈ edgesOfBits n bits, e.1 ∈ s.image Fin.val ∨ e.2 ∈ s.image Fin.val := by
  constructor
  · intro h e he
    obtain ⟨h1, h2⟩ := edge_increasing he
    have hadj : (toGraph n bits).Adj ⟨e.1, h1.trans h2⟩ ⟨e.2, h2⟩ :=
      ⟨fun h => h1.ne (congrArg Fin.val h), (mem_edges hl h1 h2).mp he⟩
    rcases h hadj with h | h
    · exact Or.inl (Finset.mem_image.mpr ⟨_, h, rfl⟩)
    · exact Or.inr (Finset.mem_image.mpr ⟨_, h, rfl⟩)
  · intro h
    have key (u v : Fin n) (huv : u.val < v.val) (hadj : (toGraph n bits).Adj u v) :
        u ∈ (s : Set (Fin n)) ∨ v ∈ (s : Set (Fin n)) := by
      have he := (mem_edges hl huv v.isLt).mpr hadj.2
      rcases h _ he with h | h
      · obtain ⟨w, hw, hwu⟩ := Finset.mem_image.mp h
        exact Or.inl (by rw [Finset.mem_coe, ← Fin.ext hwu]; exact hw)
      · obtain ⟨w, hw, hwv⟩ := Finset.mem_image.mp h
        exact Or.inr (by rw [Finset.mem_coe, ← Fin.ext hwv]; exact hw)
    intro a b hab
    rcases lt_or_gt_of_ne (fun h : a.val = b.val => hab.ne (Fin.ext h)) with h | h
    · exact key a b h hab
    · exact (key b a h hab.symm).symm

/-! ### From a vertex cover to a sequence of unions -/

private theorem val_two_mul (a : ℕ) : val (2 * a) = a := by simp only [val]; omega

private theorem val_two_mul_add_one (a : ℕ) : val (2 * a + 1) = a := by simp only [val]; omega

private theorem side_two_mul (a : ℕ) : side (2 * a) = false := by simp [side]

private theorem side_two_mul_add_one (a : ℕ) : side (2 * a + 1) = true := by
  simp [side, Nat.add_mod]

-- The certificate row of the union `{v} ∪ {n}`, for `v < n`.
private def vertexRow (n v : ℕ) : List ℕ := [2 * v, 2 * n + 1]

-- The certificate row of the union `{u, n} ∪ {w}` for an edge `(a, b)`: `u = a` and `w = b`
-- when `a ∈ S`, and `u = b` and `w = a` otherwise.
private def edgeRow (S : Finset ℕ) (n : ℕ) (e : ℕ × ℕ) : List ℕ :=
  if e.1 ∈ S then [2 * e.1, 2 * e.2 + 1, 2 * n] else [2 * e.1 + 1, 2 * e.2, 2 * n]

private theorem opOk_append {b : Bool} {z : List ℕ} {B : List (List ℕ)} (A : List (List ℕ))
    (h : opOk b z B = true) : opOk b z (A ++ B) = true := by
  simp only [opOk, List.any_append, Bool.or_eq_true] at h ⊢
  tauto

private theorem checkW_append (m : ℕ) (B : List (List ℕ)) (hB : checkW m B = true) :
    ∀ A : List (List ℕ), (∀ z ∈ A, rowOk m 0 (z.map val) = true ∧ opOk false z B = true ∧
      opOk true z B = true) → checkW m (A ++ B) = true
  | [], _ => hB
  | z :: A, hA => by
    obtain ⟨h1, h2, h3⟩ := hA z (List.mem_cons_self ..)
    simp only [List.cons_append, checkW, h1, opOk_append A h2, opOk_append A h3,
      checkW_append m B hB A fun w hw => hA w (List.mem_cons_of_mem _ hw), Bool.and_self]

private theorem checkC_members (n : ℕ) (W : List (List ℕ)) :
    ∀ es : List (ℕ × ℕ), es.Nodup → (∀ e ∈ es, e.1 < e.2 ∧ e.2 < n) →
      (∀ e ∈ es, W.any (fun r => r.map val == member n e) = true) →
      checkC (n + 1) W (es.map (member n)) = true
  | [], _, _, _ => rfl
  | e :: es, hnd, hinc, hW => by
    have he := hinc e (List.mem_cons_self ..)
    have hrow : rowOk (n + 1) 0 (member n e) = true := by
      simp [member, rowOk]
      omega
    have hnot : (es.map (member n)).contains (member n e) = false := by
      rw [Bool.eq_false_iff, ne_eq, List.contains_iff_mem, List.mem_map]
      rintro ⟨f, hf, hfe⟩
      simp only [member, List.cons.injEq, and_true] at hfe
      exact (List.nodup_cons.mp hnd).1 (by rwa [← Prod.ext hfe.1 hfe.2])
    have hrest := checkC_members n W es (List.nodup_cons.mp hnd).2
      (fun f hf => hinc f (List.mem_cons_of_mem _ hf))
      (fun f hf => hW f (List.mem_cons_of_mem _ hf))
    simp only [List.map_cons, checkC, hrow, hnot, hW e (List.mem_cons_self ..), Bool.not_false,
      Bool.and_self, hrest]

private theorem feasible_of_cover {n k : ℕ} {es : List (ℕ × ℕ)} (hnd : es.Nodup)
    (hinc : ∀ e ∈ es, e.1 < e.2 ∧ e.2 < n) (s : Finset (Fin n)) (hs : s.card = k)
    (hcov : ∀ e ∈ es, e.1 ∈ s.image Fin.val ∨ e.2 ∈ s.image Fin.val) :
    WellFormed (image n es k) ∧ EnsembleComputationFeasible (image n es k) := by
  set S := s.image Fin.val with hS
  set L := S.sort (· ≤ ·) with hL
  have hSn : ∀ v ∈ S, v < n := by
    intro v hv
    obtain ⟨w, -, rfl⟩ := Finset.mem_image.mp hv
    exact w.isLt
  have hLlen : L.length = k := by
    rw [hL, Finset.length_sort, hS, Finset.card_image_of_injective _ Fin.val_injective, hs]
  have hvrow (v : ℕ) (hv : v ∈ S) :
      (L.map (vertexRow n)).any (fun r => r.map val == [v, n]) = true := by
    rw [List.any_eq_true]
    refine ⟨vertexRow n v, List.mem_map_of_mem ((Finset.mem_sort _).mpr hv), ?_⟩
    simp [vertexRow, val_two_mul, val_two_mul_add_one]
  have hvertex : checkW (n + 1) ([] ++ L.map (vertexRow n)) = true := by
    rw [← List.append_nil (L.map (vertexRow n))]
    refine checkW_append (n + 1) [] rfl _ fun z hz => ?_
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hz
    have hvn := hSn v ((Finset.mem_sort _).mp hv)
    simp [vertexRow, rowOk, opOk, part, side_two_mul, side_two_mul_add_one, val_two_mul,
      val_two_mul_add_one]
    omega
  have hedge : checkW (n + 1) (es.map (edgeRow S n) ++ L.map (vertexRow n)) = true := by
    refine checkW_append (n + 1) _ (by simpa using hvertex) _ fun z hz => ?_
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hz
    have hlt := hinc e he
    by_cases h1 : e.1 ∈ S
    · have hv := hvrow e.1 h1
      simp only [edgeRow, h1, ↓reduceIte]
      simp [rowOk, opOk, part, side_two_mul, side_two_mul_add_one, val_two_mul,
        val_two_mul_add_one, hv]
      omega
    · have h2 : e.2 ∈ S := (hcov e he).resolve_left h1
      have hv := hvrow e.2 h2
      simp only [edgeRow, h1, ↓reduceIte]
      simp [rowOk, opOk, part, side_two_mul, side_two_mul_add_one, val_two_mul,
        val_two_mul_add_one, hv]
      omega
  have hmem (e : ℕ × ℕ) (he : e ∈ es) :
      (es.map (edgeRow S n) ++ L.map (vertexRow n)).any
        (fun r => r.map val == member n e) = true := by
    rw [List.any_eq_true]
    refine ⟨edgeRow S n e, List.mem_append_left _ (List.mem_map_of_mem he), ?_⟩
    unfold edgeRow
    split_ifs <;> simp [member, val_two_mul, val_two_mul_add_one]
  apply ok_sound (W := es.map (edgeRow S n) ++ L.map (vertexRow n))
  simp only [ok, Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨⟨⟨?_, ?_⟩, checkC_members n _ es hnd hinc hmem⟩, hedge⟩
  · simp only [bound]
    split_ifs <;> omega
  · simp only [List.length_append, List.length_map, hLlen, bound]
    split_ifs <;> omega

/-! ### From a sequence of unions to a vertex cover -/

private theorem mem_toSubset_member {n : ℕ} {e : ℕ × ℕ} {w : Fin (n + 1)} :
    w ∈ toSubset (n + 1) (member n e) ↔ w.val = e.1 ∨ w.val = e.2 ∨ w.val = n := by
  simp [toSubset, member]

private theorem card_toSubset_member {n : ℕ} {e : ℕ × ℕ} (he : e.1 < e.2 ∧ e.2 < n) :
    (toSubset (n + 1) (member n e)).card = 3 := by
  rw [Finset.card_eq_three]
  refine ⟨⟨e.1, by omega⟩, ⟨e.2, by omega⟩, Fin.last n, ?_, ?_, ?_, ?_⟩
  · simp only [ne_eq, Fin.mk.injEq]; omega
  · simp only [ne_eq, Fin.ext_iff, Fin.val_last]; omega
  · simp only [ne_eq, Fin.ext_iff, Fin.val_last]; omega
  · ext w
    simp only [mem_toSubset_member, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff,
      Fin.val_last]

private theorem toSubset_member_injOn {n : ℕ} {e f : ℕ × ℕ} (he : e.1 < e.2 ∧ e.2 < n)
    (hf : f.1 < f.2 ∧ f.2 < n)
    (h : toSubset (n + 1) (member n e) = toSubset (n + 1) (member n f)) : e = f := by
  have mem (g g' : ℕ × ℕ) (hg' : g'.1 < g'.2 ∧ g'.2 < n) (hg : g.2 < n)
      (h : toSubset (n + 1) (member n g') = toSubset (n + 1) (member n g)) :
      (g'.1 = g.1 ∨ g'.1 = g.2) ∧ (g'.2 = g.1 ∨ g'.2 = g.2) := by
    have h1 := (h ▸ mem_toSubset_member.mpr (Or.inl rfl) :
      (⟨g'.1, by omega⟩ : Fin (n + 1)) ∈ toSubset (n + 1) (member n g))
    have h2 := (h ▸ mem_toSubset_member.mpr (Or.inr (Or.inl rfl)) :
      (⟨g'.2, by omega⟩ : Fin (n + 1)) ∈ toSubset (n + 1) (member n g))
    rw [mem_toSubset_member] at h1 h2
    simp only at h1 h2
    omega
  have h₁ := mem e f hf he.2 h.symm
  have h₂ := mem f e he hf.2 h
  exact Prod.ext (by omega) (by omega)

-- If some step produces a three-element set `T`, then some step produces a two-element subset
-- of `T`. The hypotheses do not include disjointness of the operands.
private theorem exists_two_subset {m j : ℕ} {z : Fin j → Finset (Fin m)}
    {x y : Fin j → Fin m ⊕ Fin j} (hx : ∀ t k, x t = .inr k → k < t)
    (hy : ∀ t k, y t = .inr k → k < t)
    (hz : ∀ t, z t = operandValue z (x t) ∪ operandValue z (y t)) {T : Finset (Fin m)}
    (hT : T.card = 3) : ∀ t, z t = T → ∃ t', (z t').card = 2 ∧ z t' ⊆ T := by
  suffices H : ∀ N, ∀ t : Fin j, t.val = N → z t = T → ∃ t', (z t').card = 2 ∧ z t' ⊆ T from
    fun t => H t.val t rfl
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro t htN ht
    have op (o : Fin m ⊕ Fin j) (ho : ∀ k, o = .inr k → k < t)
        (hsub : operandValue z o ⊆ T) :
        (operandValue z o).card ≤ 1 ∨ ∃ t', (z t').card = 2 ∧ z t' ⊆ T := by
      cases o with
      | inl a => exact Or.inl (by simp [operandValue])
      | inr k =>
        have hle := Finset.card_le_card hsub
        simp only [operandValue] at hsub hle ⊢
        rcases (show (z k).card ≤ 1 ∨ (z k).card = 2 ∨ (z k).card = 3 by omega) with h | h | h
        · exact Or.inl h
        · exact Or.inr ⟨k, h, hsub⟩
        · exact Or.inr (ih k.val (htN ▸ ho k rfl) k rfl
            (Finset.eq_of_subset_of_card_le hsub (by omega)))
    have hu : operandValue z (x t) ∪ operandValue z (y t) = T := (hz t).symm.trans ht
    rcases op (x t) (hx t) (hu ▸ Finset.subset_union_left) with h₁ | h₁
    · rcases op (y t) (hy t) (hu ▸ Finset.subset_union_right) with h₂ | h₂
      · have := Finset.card_union_le (operandValue z (x t)) (operandValue z (y t))
        rw [hu, hT] at this
        omega
      · exact h₂
    · exact h₁

private theorem cover_of_feasible {n J : ℕ} {es : List (ℕ × ℕ)} (hnd : es.Nodup)
    (hinc : ∀ e ∈ es, e.1 < e.2 ∧ e.2 < n) {j : ℕ} (hj : j ≤ J) (z : Fin j → Finset (Fin (n + 1)))
    (x y : Fin j → Fin (n + 1) ⊕ Fin j) (hx : ∀ t k, x t = .inr k → k < t)
    (hy : ∀ t k, y t = .inr k → k < t)
    (hz : ∀ t, z t = operandValue z (x t) ∪ operandValue z (y t))
    (hc : ∀ c ∈ es.map (member n), ∃ t, z t = toSubset (n + 1) c) :
    ∃ s : Finset (Fin n), s.card + es.length ≤ J ∧
      ∀ e ∈ es, e.1 ∈ s.image Fin.val ∨ e.2 ∈ s.image Fin.val := by
  classical
  set Z := Finset.univ.image z
  set D := Z.filter fun d => d.card = 2
  set M := es.toFinset.image fun e => toSubset (n + 1) (member n e)
  have hM : M.card = es.length := by
    rw [Finset.card_image_of_injOn, List.toFinset_card_of_nodup hnd]
    intro e he f hf h
    exact toSubset_member_injOn (hinc e (List.mem_toFinset.mp he))
      (hinc f (List.mem_toFinset.mp hf)) h
  have hMZ : M ⊆ Z := by
    intro c hc'
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hc'
    obtain ⟨t, ht⟩ := hc _ (List.mem_map_of_mem (List.mem_toFinset.mp he))
    exact Finset.mem_image.mpr ⟨t, Finset.mem_univ _, ht⟩
  have hdisj : Disjoint M D := by
    rw [Finset.disjoint_left]
    intro c hcM hcD
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hcM
    have h3 := card_toSubset_member (hinc e (List.mem_toFinset.mp he))
    have h2 := (Finset.mem_filter.mp hcD).2
    omega
  have hcount : es.length + D.card ≤ J := by
    have h1 : (M ∪ D).card ≤ Z.card :=
      Finset.card_le_card (Finset.union_subset hMZ (Finset.filter_subset _ _))
    have h2 : Z.card ≤ j := Finset.card_image_le.trans (by simp)
    rw [Finset.card_union_of_disjoint hdisj, hM] at h1
    omega
  have hD : ∀ d ∈ D, ∃ v : Fin n, v.castSucc ∈ d := by
    intro d hd
    obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp (Finset.mem_filter.mp hd).2
    by_cases ha : a = Fin.last n
    · have hb : b ≠ Fin.last n := fun hb => hab (ha.trans hb.symm)
      exact ⟨b.castPred hb, by simp⟩
    · exact ⟨a.castPred ha, by simp⟩
  let pick : D → Fin n := fun d => Classical.choose (hD d.1 d.2)
  refine ⟨D.attach.image pick, ?_, ?_⟩
  · have := (Finset.card_image_le (s := D.attach) (f := pick)).trans_eq (Finset.card_attach)
    omega
  · intro e he
    have hle := hinc e he
    obtain ⟨t, ht⟩ := hc _ (List.mem_map_of_mem he)
    obtain ⟨t', h2, hsub⟩ := exists_two_subset hx hy hz (card_toSubset_member hle) t ht
    have hd : z t' ∈ D :=
      Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨t', Finset.mem_univ _, rfl⟩, h2⟩
    have hv := Classical.choose_spec (hD _ hd)
    have hvs : pick ⟨_, hd⟩ ∈ D.attach.image pick :=
      Finset.mem_image.mpr ⟨⟨_, hd⟩, Finset.mem_attach _ _, rfl⟩
    have hmem := mem_toSubset_member.mp (hsub hv)
    have hlt := (Classical.choose (hD _ hd)).isLt
    simp only [Fin.val_castSucc] at hmem
    rcases hmem with h | h | h
    · exact Or.inl (Finset.mem_image.mpr ⟨_, hvs, h⟩)
    · exact Or.inr (Finset.mem_image.mpr ⟨_, hvs, h⟩)
    · omega

/-! ### Correctness -/

private theorem image_correct {k n : ℕ} {bits : List Bool} (hl : bits.length = (pairs n).length)
    (hk : k ≤ n) :
    vertexCoverDec (encodeKG k n bits) =
      ensembleComputationDec (bitEncode (image n (edgesOfBits n bits) k)) := by
  set es := edgesOfBits n bits with hes
  have hnd : es.Nodup := (pairs_nodup n).sublist (edges_sublist n bits)
  have hinc : ∀ e ∈ es, e.1 < e.2 ∧ e.2 < n := fun e he => edge_increasing he
  rw [Bool.eq_iff_iff, vertexCoverDec, kgDec_encodeKG_eq_true, and_iff_right hl, dec_bitEncode]
  constructor
  · rintro ⟨s, hs, hcov⟩
    exact feasible_of_cover hnd hinc s hs ((isVertexCover_iff hl s).mp hcov)
  · rintro ⟨-, j, hj, z, x, y, hx, hy, -, hz, hc⟩
    obtain ⟨s, hsJ, hcov⟩ := cover_of_feasible hnd hinc hj z x y hx hy hz hc
    obtain ⟨s, hsk, hcov⟩ : ∃ s : Finset (Fin n), s.card ≤ k ∧
        ∀ e ∈ es, e.1 ∈ s.image Fin.val ∨ e.2 ∈ s.image Fin.val := by
      by_cases h0 : 0 < k + es.length
      · simp only [image, bound, h0, ↓reduceIte] at hsJ
        exact ⟨s, by omega, hcov⟩
      · have he0 : es = [] := List.eq_nil_of_length_eq_zero (by omega)
        exact ⟨∅, by simp, fun e he => by simp [he0] at he⟩
    obtain ⟨u, hsu, -, hu⟩ := Finset.exists_subsuperset_card_eq (Finset.subset_univ s) hsk
      (by simpa using hk)
    refine ⟨u, hu, ((isVertexCover_iff hl s).mpr hcov).subset (Finset.coe_subset.mpr hsu)⟩

private theorem correct (x : List Bool) :
    vertexCoverDec x = ensembleComputationDec (bitEncode (reduce x)) := by
  have hnil : bitDecode (α := ℕ × List (ℕ × ℕ) × ℕ × ℕ) [] = none := rfl
  have reject (h : cliqueToDensest x = []) :
      ensembleComputationDec (bitEncode (reduce x)) = false := by
    rw [reduce, h, hnil, Option.elim_none, dec_rejected]
  match h : decodeKG x with
  | none =>
    rw [reject (by simp [cliqueToDensest, h])]
    exact kgDec_of_decodeKG_eq_none h
  | some (k, n, bits) =>
    have hx := decodeKG_eq_some_iff.mp h
    subst x
    by_cases hl : bits.length = (pairs n).length
    · have hy : cliqueToDensest (encodeKG k n bits) =
          bitEncode ((n, edgesOfBits n bits, k, k.choose 2) : ℕ × List (ℕ × ℕ) × ℕ × ℕ) := by
        simp [cliqueToDensest, hl]
      rw [reduce, hy, bitDecode_bitEncode, Option.elim_some, convert]
      by_cases hk : k ≤ n
      · have hk' : k < n + 1 := by omega
        simp only [hk', decide_true, ↓reduceIte]
        exact image_correct hl hk
      · have hk' : ¬ k < n + 1 := by omega
        simp only [hk', decide_false, Bool.false_eq_true, ↓reduceIte]
        rw [dec_rejected, Bool.eq_false_iff, ne_eq, vertexCoverDec, kgDec_encodeKG_eq_true]
        rintro ⟨-, s, hs, -⟩
        have := s.card_le_univ
        simp only [Fintype.card_fin] at this
        omega
    · rw [reject (by simp [cliqueToDensest, hl])]
      apply Bool.eq_iff_iff.mpr
      rw [vertexCoverDec, kgDec_encodeKG_eq_true]
      simp [hl]

end Helpers

/-- **VERTEX COVER reduces to ENSEMBLE COMPUTATION.** The reduction is polynomial-time and
preserves the decision on every bit string.

For the underlying NP-hardness result: Garey and Johnson (1979), [PO9] and Theorem 3.6 (Section
3.2.2). -/
public theorem vertexCoverDec_polyManyOneRed_ensembleComputation :
    Cslib.Complexity.PolyManyOneRed
      Cslib.Complexity.Karp.vertexCoverDec ensembleComputationDec :=
  ⟨fun x => BitstringEncoding.bitEncode (reduce x), polyReduce, correct⟩

end MetaMathlibExt.Complexity.NPComplete.EnsembleComputation
