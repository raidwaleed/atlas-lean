/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.PyramidSolitaireDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryNatGcd
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLoops
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds

/-!
# Generalized Pyramid Solitaire belongs to NP

The verifier checks that the instance is well formed and the list of states contains the
initial board. Each listed state must be terminal or have a legal successor on the list.
Every move strictly decreases the number of cards left, so these local checks suffice even
when the states are listed out of order. Each well-formed instance with a winning play has
an accepted list of encoded length at most $24(n+1)^3$, where $n$ is the length of the
canonical instance encoding.
-/

namespace MetaMathlibExt.Complexity.NPComplete.PyramidSolitaire

open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop
open Cslib.Complexity.PolyTimeKit

private abbrev Pos := ℕ × ℕ
private abbrev State := List Pos × ℕ

private def state (s : State) := (s.1.toFinset, s.2)

private theorem move_iff (i : PyramidSolitaireInstance) (s t : State) :
    Move i (state s) (state t) ↔ s.2 < stockSize i ∧
      ((t.2 = s.2 + 1 ∧ t.1.toFinset = s.1.toFinset) ∨
        ∃ x ∈ s.1, Exposed s.1.toFinset x ∧
          ((t.2 = s.2 + 1 ∧ t.1.toFinset = s.1.toFinset.erase x ∧
            Matches i (card i x).1 (stockCard i s.2).1) ∨
          t.2 = s.2 ∧ ((t.1.toFinset = s.1.toFinset.erase x ∧ IsKing i (card i x).1) ∨
            ∃ y ∈ s.1, x ≠ y ∧ Exposed s.1.toFinset y ∧
              Matches i (card i x).1 (card i y).1 ∧
              t.1.toFinset = (s.1.toFinset.erase x).erase y))) := by
  simp only [← List.mem_toFinset, state]
  constructor
  · generalize s.1.toFinset = R, t.1.toFinset = U, s.2 = m, t.2 = n
    intro h
    cases h with
    | pair hxy hx hy he hf hm ht =>
      exact ⟨ht, .inr ⟨_, hx, he, .inr ⟨rfl, .inr ⟨_, hy, hxy, hf, hm, rfl⟩⟩⟩⟩
    | king hx he hk ht => exact ⟨ht, .inr ⟨_, hx, he, .inr ⟨rfl, .inl ⟨rfl, hk⟩⟩⟩⟩
    | stock hx he hm ht => exact ⟨ht, .inr ⟨_, hx, he, .inl ⟨rfl, rfl, hm⟩⟩⟩
    | discard ht => exact ⟨ht, .inl ⟨rfl, rfl⟩⟩
  · rintro ⟨ht, ⟨hn, hu⟩ | ⟨x, hx, he, ⟨hn, hu, hm⟩ | ⟨hn, ⟨hu, hk⟩ |
        ⟨y, hy, hxy, hf, hm, hu⟩⟩⟩⟩ <;> rw [hu, hn]
    · exact .discard ht
    · exact .stock hx he hm ht
    · exact .king hx he hk ht
    · exact .pair hxy hx hy he hf hm ht

private def Closed (i : PyramidSolitaireInstance) (ss : List State) :=
  ∀ s ∈ ss, state s = (∅, stockSize i) ∨ ∃ t ∈ ss, Move i (state s) (state t)

private def Check (i : PyramidSolitaireInstance) (ss : List State) :=
  WellFormed i ∧ (∃ s ∈ ss, state s = (positions i, 0)) ∧ Closed i ss

attribute [local fun_prop] PolyRaw.le BinaryNatGcd.mod2

open Classical in
private theorem polyCheck :
    PolyRaw (fun q : PyramidSolitaireInstance × List State => decide (Check q.1 q.2)) := by
  have rows (i : PyramidSolitaireInstance) :
      (∀ j < layers i, (i.2.1.getD j []).length = layers i - j) ↔
      ∀ j ∈ List.range (layers i), (i.2.1.getD j []).length = layers i - j := by simp
  have layout (i : PyramidSolitaireInstance) : positions i =
      (((List.range (layers i)).flatMap fun j => (List.range (layers i)).map fun p => (j, p)).filter
        fun x => decide (x.2 < layers i - x.1)).toFinset := by
    ext ⟨j, p⟩
    simp [positions]
  simp only [Check, Closed, move_iff, WellFormed, rows, ← List.dedup_eq_self, layout]
  -- Filter out every copy of an erased position and compare the resulting sets by inclusion.
  simp only [state, Prod.mk.injEq, List.toFinset_eq_empty_iff, ← Finset.filter_ne',
    List.filter_toFinset]
  simp only [Finset.Subset.antisymm_iff, Finset.subset_iff, Exposed, List.mem_toFinset,
    Matches, IsKing, card, stockCard, stockSize, layers, ne_eq]
  simp only [List.decide_forall_mem, List.decide_exists_mem, Bool.decide_and,
    Bool.decide_or, decide_not]
  fun_prop

/-! ### Soundness and completeness of the certificate -/

private abbrev Board := Finset Pos × ℕ

private def left (i : PyramidSolitaireInstance) (s : Board) := s.1.card + (stockSize i - s.2)

private def InBounds (i : PyramidSolitaireInstance) (s : Board) :=
  s.1 ⊆ positions i ∧ s.2 ≤ stockSize i

private theorem progress {i : PyramidSolitaireInstance} {s t : Board} (h : Move i s t) :
    left i t < left i s ∧ (InBounds i s → InBounds i t) := by
  cases h with
  | @pair R t x y _ hx _ _ _ _ _ =>
    exact ⟨Nat.add_lt_add_right (lt_of_le_of_lt Finset.card_erase_le
      (Finset.card_erase_lt_of_mem hx)) _, fun h => ⟨(Finset.erase_subset _ _).trans
        ((Finset.erase_subset _ _).trans h.1), h.2⟩⟩
  | king hx _ _ _ =>
    exact ⟨Nat.add_lt_add_right (Finset.card_erase_lt_of_mem hx) _,
      fun h => ⟨(Finset.erase_subset _ _).trans h.1, h.2⟩⟩
  | stock hx _ _ ht =>
    refine ⟨?_, fun h => ⟨(Finset.erase_subset _ _).trans h.1, ht⟩⟩
    have := Finset.card_erase_lt_of_mem hx
    simp only [left]
    omega
  | discard ht =>
    refine ⟨?_, fun h => ⟨h.1, ht⟩⟩
    simp only [left]
    omega

private theorem sound {i : PyramidSolitaireInstance} {ss : List State} (h : Check i ss) :
    WellFormed i ∧ PyramidSolitaireFeasible i := by
  obtain ⟨hw, ⟨s, hs, he⟩, hc⟩ := h
  refine ⟨hw, ?_⟩
  unfold PyramidSolitaireFeasible
  rw [← he]
  clear he
  induction hl : left i (state s) using Nat.strong_induction_on generalizing s with
  | _ n ih =>
    rcases hc s hs with he | ⟨t, ht, hm⟩
    · rw [he]
    · exact .head hm (ih _ (hl ▸ (progress hm).1) t ht rfl)

private noncomputable def row (s : Board) : State := (s.1.toList, s.2)

private theorem state_row (s : Board) : state (row s) = s := by simp [state, row]

-- Record the boards along a path, including the terminal one. The length counts one
-- more than the number of moves, and every board can use the original coordinate bounds.
private theorem play {i : PyramidSolitaireInstance} {s : Board}
    (hp : Relation.ReflTransGen (Move i) s (∅, stockSize i)) (hb : InBounds i s) :
    ∃ ss : List State, row s ∈ ss ∧ Closed i ss ∧ ss.length ≤ left i s + 1 ∧
      ∀ t ∈ ss, ∃ p, InBounds i p ∧ t = row p := by
  induction hp using Relation.ReflTransGen.head_induction_on with
  | refl =>
    refine ⟨[row (∅, stockSize i)], by simp, ?_, by simp, ?_⟩
    · intro t ht
      rw [List.mem_singleton.mp ht]
      exact .inl (state_row _)
    · exact fun _ ht => ⟨_, hb, List.mem_singleton.mp ht⟩
  | @head s t hm _ ih =>
    obtain ⟨hd, ht⟩ := progress hm
    obtain ⟨ss, hmem, hc, hl, hr⟩ := ih (ht hb)
    refine ⟨row s :: ss, by simp, ?_, by rw [List.length_cons]; omega, ?_⟩
    · intro u hu
      rcases List.mem_cons.mp hu with rfl | hu
      · exact .inr ⟨_, List.mem_cons_of_mem _ hmem, by rwa [state_row, state_row]⟩
      rcases hc u hu with he | ⟨v, hv, hm⟩
      · exact .inl he
      · exact .inr ⟨v, List.mem_cons_of_mem _ hv, hm⟩
    · intro u hu
      rcases List.mem_cons.mp hu with rfl | hu
      · exact ⟨_, hb, rfl⟩
      · exact hr u hu

private theorem positions_le {i : PyramidSolitaireInstance} (h : WellFormed i) :
    (positions i).card ≤ i.2.1.flatten.length := by
  have hl (rows : List (List Pos)) : rows.flatten.length =
      ∑ j ∈ Finset.range rows.length, (rows.getD j []).length := by
    induction rows with
    | nil => simp
    | cons a l ih => simp [Finset.sum_range_succ', ih, add_comm]
  have hm : Set.MapsTo Prod.fst (positions i : Set Pos) (Finset.range (layers i)) :=
    fun _ hx => (Finset.mem_product.mp (Finset.mem_filter.mp hx).1).1
  rw [Finset.card_eq_sum_card_fiberwise hm, hl]
  refine Finset.sum_le_sum fun j hj => ?_
  rw [h.2.1 j (Finset.mem_range.mp hj), ← Finset.card_range (layers i - j)]
  apply Finset.card_le_card_of_injOn Prod.snd
  · intro x hx
    obtain ⟨hp, rfl⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_range.mpr (Finset.mem_filter.mp hp).2
  · intro x hx y hy he
    exact Prod.ext ((Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm) he

private theorem rowBits {i : PyramidSolitaireInstance} {n : ℕ} (hl : layers i ≤ n)
    (hd : (positions i).card + stockSize i ≤ n) {s : Board} (hs : InBounds i s) :
    (bitEncode (row s)).length ≤ 2 * (n * (2 * (3 * n + 1) + 1)) + 1 + n := by
  have size (j : ℕ) (hj : j ≤ n) : j.size ≤ n := (size_le_self j).trans hj
  have hp : (bitEncode s.1.toList).length ≤ n * (2 * (3 * n + 1) + 1) := by
    refine (length_bitEncode_list_le (m := 3 * n + 1) ?_).trans (Nat.mul_le_mul_right _ ?_)
    · intro x hx
      obtain ⟨hj, hk⟩ := Finset.mem_product.mp
        (Finset.mem_filter.mp (hs.1 (Finset.mem_toList.mp hx))).1
      have ha := size x.1 ((Finset.mem_range.mp hj).le.trans hl)
      have hb := size x.2 ((Finset.mem_range.mp hk).le.trans hl)
      rw [BinaryNatEncoding.bitEncode_pair_nat_length]
      omega
    · rw [Finset.length_toList]
      exact (Finset.card_le_card hs.1).trans (by omega)
  have ht := size s.2 (hs.2.trans (by omega))
  simp only [row, length_bitEncode_prod, BinaryNatEncoding.length_bitEncode]
  omega

private theorem complete {i : PyramidSolitaireInstance} (hw : WellFormed i)
    (hp : PyramidSolitaireFeasible i) :
    ∃ ss, Check i ss ∧ (bitEncode ss).length ≤ 24 * ((bitEncode i).length + 1) ^ 3 := by
  let n := (bitEncode i).length
  have bounds : layers i ≤ n ∧ (positions i).card + stockSize i ≤ n := by
    have hpos := positions_le hw
    rw [List.length_flatten] at hpos
    have := sum_le_of_decode List.length (fun _ _ h => decoded_list_length_le h)
      (bitDecode_bitEncode i.2.1)
    have hl := length_le_length_bitEncode i.2.1
    have hs := length_le_length_bitEncode i.2.2
    simp only [layers, stockSize, n, length_bitEncode_prod]
    omega
  obtain ⟨ss, hm, hc, hb, hr⟩ := play (i := i) (s := (positions i, 0)) hp
    ⟨Finset.Subset.refl _, Nat.zero_le _⟩
  refine ⟨ss, ⟨hw, ⟨_, hm, state_row _⟩, hc⟩, ?_⟩
  have hb' : ss.length ≤ n + 1 := hb.trans (by simpa [left] using bounds.2)
  have hss : (bitEncode ss).length ≤
      (n + 1) * (2 * (2 * (n * (2 * (3 * n + 1) + 1)) + 1 + n) + 1) := by
    refine (length_bitEncode_list_le ?_).trans (Nat.mul_le_mul_right _ hb')
    intro t ht
    obtain ⟨p, h, rfl⟩ := hr t ht
    exact rowBits bounds.1 bounds.2 h
  exact hss.trans (by change _ ≤ 24 * (n + 1) ^ 3; nlinarith)

/-- **GENERALIZED PYRAMID SOLITAIRE belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem pyramidSolitaire_mem_NP :
    pyramidSolitaireDec ∈ Cslib.Complexity.NP := by
  classical
  have hc := polyCanonical_list (polyCanonical_prod polyCanonical_nat polyCanonical_nat)
  have hd := polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat)
  refine mem_NP_of_polyRaw (P := fun i => WellFormed i ∧ PyramidSolitaireFeasible i)
    (polyCanonical_prod polyCanonical_nat (polyCanonical_prod (polyCanonical_list hc) hc))
    (polyDecodable_prod polyDecodable_nat (polyDecodable_prod (polyDecodable_list hd) hd))
    (polyCanonical_list (polyCanonical_prod hc polyCanonical_nat))
    (polyDecodable_list (polyDecodable_prod hd polyDecodable_nat)) (fun x => ?_) polyCheck
    (fun _ _ h => sound (of_decide_eq_true h)) (Polynomial.C 24 * (Polynomial.X + 1) ^ 3) ?_
  · cases hx : bitDecode (α := PyramidSolitaireInstance) x <;> simp [pyramidSolitaireDec, hx]
  · rintro i ⟨hw, hp⟩
    simpa using complete hw hp

end MetaMathlibExt.Complexity.NPComplete.PyramidSolitaire
