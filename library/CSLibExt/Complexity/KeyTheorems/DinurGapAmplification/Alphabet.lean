/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.KeyTheorems.DinurGapAmplification.Properties
public import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Reducing a bounded alphabet to three symbols

A chain of `B + 1` ternary variables records a label by its unique mark. States `0`, `1`, `2`
mean before, at, and after the mark. Marks beyond the input alphabet decode to zero. Each
input constraint contributes a block checking both endpoints' chains and all possible pairs
of marks. Repeating a chain check in each incident block makes the violation count work even
at unbounded degree: `block_sound` decodes every fully satisfied block using the same global
assignment, and `count_sat` counts the failed blocks with their multiplicities. The zero
alphabet case is left unchanged, since there need not be an input assignment even when
there are no constraints.

Unlike the gap factor in Dinur's composition with a fixed assignment tester (ECCC TR05-046,
16 April 2005, Lemma 3.5), the factor `1 / cost B` here depends on the alphabet bound `B`.
-/

namespace MetaMathlibExt.Complexity.KeyTheorems.DinurGapAmplification.Internal

open Cslib.Complexity.PolynomialEncoding

private abbrev Row := ℕ × ℕ × List (ℕ × ℕ)

private def slot (B u i : ℕ) := u * (B + 1) + i

private def clip (q i : ℕ) := if i < q then i else 0

private def colours := (List.range 3).product (List.range 3)

private def guardRows (B u : ℕ) : List Row :=
  [(slot B u 0, slot B u 0, [(0, 0), (1, 1)]),
   (slot B u B, slot B u B, [(1, 1), (2, 2)])] ++
    (List.range B).map fun i =>
      (slot B u i, slot B u (i + 1), [(0, 0), (0, 1), (1, 2), (2, 2)])

private def block (B q : ℕ) (r : Row) : List Row :=
  guardRows B r.1 ++ guardRows B r.2.1 ++
    ((List.range (B + 1)).product (List.range (B + 1))).map fun ij =>
      (slot B r.1 ij.1, slot B r.2.1 ij.2,
       if (clip q ij.1, clip q ij.2) ∈ r.2.2 then colours
       else colours.filter fun p => !(decide (p = (1, 1))))

private def reducePos (B : ℕ) (I : CSPInstance) : CSPInstance :=
  (I.1 * (B + 1), 3, I.2.2.flatMap (block B I.2.1))

private def reduce (B : ℕ) (I : CSPInstance) : CSPInstance :=
  if I.2.1 = 0 then I else reducePos B I

private def cost (B : ℕ) := (2 + B) + (2 + B) + (B + 1) * (B + 1)

private theorem poly_reduce (B : ℕ) : PolyRaw (reduce B) := by
  unfold reduce reducePos block guardRows slot clip
  fun_prop

private theorem length_block (B q : ℕ) (r : Row) : (block B q r).length = cost B := by
  have hp : ((List.range (B + 1)).product (List.range (B + 1))).length =
      (List.range (B + 1)).length * (List.range (B + 1)).length := List.length_product _ _
  simp only [block, guardRows, cost, List.length_append, List.length_map, hp, List.length_range,
    List.length_cons, List.length_nil]

private theorem length_blocks (B q : ℕ) (l : List Row) :
    (l.flatMap (block B q)).length = cost B * l.length := by
  induction l with
  | nil => simp
  | cons r l ih => simp [length_block, ih, Nat.mul_add, Nat.add_comm]

private theorem slot_lt {n B u i : ℕ} (hu : u < n) (hi : i ≤ B) :
    slot B u i < n * (B + 1) := by
  calc
    _ < (u + 1) * (B + 1) := by unfold slot; rw [Nat.add_mul, Nat.one_mul]; omega
    _ ≤ _ := Nat.mul_le_mul_right _ hu

private def readAt {n q : ℕ} (a : Fin n → Fin q) (u : ℕ) : ℕ :=
  if h : u < n then (a ⟨u, h⟩).val else 0

private def holds (n : ℕ) (f : ℕ → ℕ) (r : Row) : Prop :=
  r.1 < n ∧ r.2.1 < n ∧ (f r.1, f r.2.1) ∈ r.2.2

private theorem sat_iff (I : CSPInstance) (a : Fin I.1 → Fin I.2.1) (r : Row) :
    cspConstraintSat I a r ↔ holds I.1 (readAt a) r := by
  constructor
  · rintro ⟨hu, hv, h⟩
    exact ⟨hu, hv, by simpa [readAt, hu, hv] using h⟩
  · rintro ⟨hu, hv, h⟩
    exact ⟨hu, hv, by simpa [readAt, hu, hv] using h⟩

private theorem guard_mark {B n u : ℕ} {f : ℕ → ℕ}
    (h : ∀ r ∈ guardRows B u, holds (n * (B + 1)) f r) :
    u < n ∧ ∃ i, i ≤ B ∧ f (slot B u i) = 1 := by
  have hs := h (slot B u 0, slot B u 0, [(0, 0), (1, 1)]) (by simp [guardRows])
  have ht := h (slot B u B, slot B u B, [(1, 1), (2, 2)]) (by simp [guardRows])
  refine ⟨by simpa [slot] using hs.1, ?_⟩
  by_contra! hno
  have hz (i : ℕ) (hi : i ≤ B) : f (slot B u i) = 0 := by
    induction i with
    | zero =>
      simpa [hno 0 hi] using hs.2.2
    | succ i ih =>
      have hstep := (h (slot B u i, slot B u (i + 1), [(0, 0), (0, 1), (1, 2), (2, 2)])
        (List.mem_append_right _ (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩))).2.2
      have hii := ih (by omega)
      simpa [hii, hno (i + 1) hi] using hstep
  have hlast := ht.2.2
  simp [hz B le_rfl] at hlast

open Classical in
private noncomputable def mark (B : ℕ) (f : ℕ → ℕ) (u : ℕ) :=
  if h : ∃ i, i ≤ B ∧ f (slot B u i) = 1 then h.choose else 0

private theorem mark_spec {B n u : ℕ} {f : ℕ → ℕ}
    (h : ∀ r ∈ guardRows B u, holds (n * (B + 1)) f r) :
    u < n ∧ mark B f u ≤ B ∧ f (slot B u (mark B f u)) = 1 := by
  obtain ⟨hu, hex⟩ := guard_mark h
  simp only [mark, dite_eq_left hex]
  exact ⟨hu, hex.choose_spec⟩

private theorem block_sound {B n q : ℕ} {f : ℕ → ℕ} {r : Row}
    (h : ∀ t ∈ block B q r, holds (n * (B + 1)) f t) :
    holds n (fun u => clip q (mark B f u)) r := by
  obtain ⟨hu, hi, hmi⟩ := mark_spec (u := r.1) (B := B) (n := n) (f := f)
    (fun t ht => h t (List.mem_append_left _ (List.mem_append_left _ ht)))
  obtain ⟨hv, hj, hmj⟩ := mark_spec (u := r.2.1) (B := B) (n := n) (f := f)
    (fun t ht => h t (List.mem_append_left _ (List.mem_append_right _ ht)))
  refine ⟨hu, hv, ?_⟩
  have ht := (h _ (List.mem_append_right _ (List.mem_map_of_mem
    (List.mem_product.mpr ⟨List.mem_range.mpr (Nat.lt_succ_of_le hi),
      List.mem_range.mpr (Nat.lt_succ_of_le hj)⟩)))).2.2
  by_contra hn
  simp [hmi, hmj, hn] at ht

private def good (n : ℕ) (r : Row) :=
  r.1 < n ∧ r.2.1 < n ∧ ∀ p ∈ r.2.2, p.1 < 3 ∧ p.2 < 3

private theorem guard_good {B n u : ℕ} (hu : u < n) (r : Row) (hr : r ∈ guardRows B u) :
    good (n * (B + 1)) r := by
  simp only [guardRows, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
    List.mem_map, List.mem_range] at hr
  rcases hr with (rfl | rfl) | ⟨i, hi, rfl⟩
  · exact ⟨slot_lt hu (Nat.zero_le _), slot_lt hu (Nat.zero_le _), by simp⟩
  · exact ⟨slot_lt hu le_rfl, slot_lt hu le_rfl, by simp⟩
  · exact ⟨slot_lt hu hi.le, slot_lt hu hi, by simp⟩

private theorem mem_colours {a b : ℕ} : (a, b) ∈ colours ↔ a < 3 ∧ b < 3 := by
  exact List.mem_product.trans (and_congr List.mem_range List.mem_range)

private theorem reduce_wf (B : ℕ) (I : CSPInstance) (hw : CSPWellFormed I) :
    CSPWellFormed (reducePos B I) := by
  intro t ht
  change good (I.1 * (B + 1)) t
  obtain ⟨r, hr, ht⟩ := List.mem_flatMap.mp ht
  obtain ⟨hu, hv, -⟩ := hw r hr
  rcases List.mem_append.mp ht with h | h
  · rcases List.mem_append.mp h with h | h
    · exact guard_good hu t h
    · exact guard_good hv t h
  obtain ⟨⟨i, j⟩, hij, rfl⟩ := List.mem_map.mp h
  obtain ⟨hi, hj⟩ := List.mem_product.mp hij
  refine ⟨slot_lt hu (Nat.le_of_lt_succ (List.mem_range.mp hi)),
    slot_lt hv (Nat.le_of_lt_succ (List.mem_range.mp hj)), ?_⟩
  rintro ⟨a, b⟩ hab
  apply mem_colours.mp
  dsimp only at hab
  split at hab
  · exact hab
  · exact (List.mem_filter.mp hab).1

private def phase (x i : ℕ) : ℕ := if i < x then 0 else if i = x then 1 else 2

private theorem phase_lt (x i : ℕ) : phase x i < 3 := by unfold phase; split_ifs <;> decide

private theorem phase_mark {x i : ℕ} : phase x i = 1 ↔ i = x := by
  by_cases h : i = x
  · simp [phase, h]
  · by_cases hlt : i < x <;> simp [phase, h, hlt]

private def encode (B : ℕ) (g : ℕ → ℕ) (j : ℕ) := phase (g (j / (B + 1))) (j % (B + 1))

private theorem encode_slot (B : ℕ) (g : ℕ → ℕ) (u i : ℕ) (hi : i ≤ B) :
    encode B g (slot B u i) = phase (g u) i := by
  rw [encode, slot, Nat.mul_comm, Nat.mul_add_mod, Nat.mul_add_div (by omega),
    Nat.div_eq_of_lt (Nat.lt_succ_of_le hi), Nat.mod_eq_of_lt (Nat.lt_succ_of_le hi), Nat.add_zero]

private theorem guard_complete {B n u : ℕ} (g : ℕ → ℕ) (hu : u < n) (hx : g u ≤ B)
    (r : Row) (hr : r ∈ guardRows B u) : holds (n * (B + 1)) (encode B g) r := by
  simp only [guardRows, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
    List.mem_map, List.mem_range] at hr
  rcases hr with (rfl | rfl) | ⟨i, hi, rfl⟩
  · refine ⟨slot_lt hu (Nat.zero_le _), slot_lt hu (Nat.zero_le _), ?_⟩
    simp only [encode_slot B g u 0 (Nat.zero_le _), phase]
    split_ifs <;> first | omega | simp
  · refine ⟨slot_lt hu le_rfl, slot_lt hu le_rfl, ?_⟩
    simp only [encode_slot B g u B le_rfl, phase]
    split_ifs <;> first | omega | simp
  · refine ⟨slot_lt hu hi.le, slot_lt hu hi, ?_⟩
    simp only [encode_slot B g u i hi.le, encode_slot B g u (i + 1) hi, phase]
    split_ifs <;> first | omega | simp

private theorem block_complete {B n q : ℕ} (g : ℕ → ℕ) (hq : q ≤ B)
    (hg : ∀ u, u < n → g u < q) (r : Row) (hr : holds n g r) :
    ∀ t ∈ block B q r, holds (n * (B + 1)) (encode B g) t := by
  intro t ht
  obtain ⟨hu, hv, hmem⟩ := hr
  rcases List.mem_append.mp ht with h | h
  · rcases List.mem_append.mp h with h | h
    · exact guard_complete g hu ((hg _ hu).le.trans hq) _ h
    · exact guard_complete g hv ((hg _ hv).le.trans hq) _ h
  obtain ⟨⟨i, j⟩, hij, rfl⟩ := List.mem_map.mp h
  obtain ⟨hi, hj⟩ := List.mem_product.mp hij
  have hi' := Nat.le_of_lt_succ (List.mem_range.mp hi)
  have hj' := Nat.le_of_lt_succ (List.mem_range.mp hj)
  refine ⟨slot_lt hu hi', slot_lt hv hj', ?_⟩
  dsimp only
  rw [encode_slot B g _ _ hi', encode_slot B g _ _ hj']
  have hc := mem_colours.mpr (And.intro (phase_lt (g r.1) i) (phase_lt (g r.2.1) j))
  split_ifs with hm
  · exact hc
  refine List.mem_filter.mpr ⟨hc, ?_⟩
  simp only [Bool.not_eq_true', decide_eq_false_iff_not, Prod.mk.injEq, phase_mark]
  rintro ⟨rfl, rfl⟩
  apply hm
  simpa [clip, hg _ hu, hg _ hv] using hmem

private theorem reduce_complete (B : ℕ) (I : CSPInstance) (hq : I.2.1 ≤ B)
    (h : ∃ a, cspVal I a = 1) : ∃ a, cspVal (reducePos B I) a = 1 := by
  classical
  obtain ⟨a, ha⟩ := h
  let g := readAt a
  let y : Fin (reducePos B I).1 → Fin (reducePos B I).2.1 := fun j =>
    ⟨encode B g j, phase_lt _ _⟩
  refine ⟨y, ?_⟩
  by_cases hel : I.2.2 = []
  · simp [cspVal, reducePos, hel]
  have hn : (I.2.2.length : ℚ) ≠ 0 := by simpa using hel
  rw [cspVal, ite_eq_right hel, div_eq_iff hn, one_mul, Nat.cast_inj,
    List.length_filter_eq_length_iff] at ha
  have hg (u : ℕ) (hu : u < I.1) : g u < I.2.1 := by
    simp [g, readAt, hu]
  have hs (t : Row) (ht : t ∈ (reducePos B I).2.2) :
      cspConstraintSat (reducePos B I) y t := by
    obtain ⟨r, hr, ht⟩ := List.mem_flatMap.mp ht
    obtain ⟨hu, hv, he⟩ := block_complete g hq hg r
      ((sat_iff I a r).mp (of_decide_eq_true (ha r hr))) t ht
    refine (sat_iff (reducePos B I) y t).mpr ⟨hu, hv, ?_⟩
    have hu' : t.1 < (reducePos B I).1 := hu
    have hv' : t.2.1 < (reducePos B I).1 := hv
    simpa only [readAt, dite_eq_left hu', dite_eq_left hv', y] using he
  rw [cspVal]
  split_ifs with he
  · rfl
  rw [List.filter_eq_self.mpr (fun t ht => decide_eq_true (hs t ht)), div_self]
  simpa using he

private theorem count_sat {α β : Type} (p : α → Bool) (s : β → Bool)
    (b : α → List β) (h : ∀ r, (∀ t ∈ b r, s t = true) → p r = true) (l : List α) :
    ((l.flatMap b).filter s).length + l.length ≤ (l.flatMap b).length + (l.filter p).length := by
  induction l with
  | nil => simp
  | cons r l ih =>
    have hle := List.length_filter_le s (b r)
    simp only [List.flatMap_cons, List.filter_append, List.length_append, List.length_cons,
      List.filter_cons]
    split_ifs with hp
    · simp only [List.length_cons]; omega
    have hn : ((b r).filter s).length ≠ (b r).length :=
      fun he => hp (h r (List.length_filter_eq_length_iff.mp he))
    omega

private theorem reduce_sound (B : ℕ) (I : CSPInstance) (hpos : 0 < I.2.1)
    (δ : ℚ) (hδ : 0 < δ) (h : ∀ a, cspVal I a ≤ 1 - δ) :
    ∀ a, cspVal (reducePos B I) a ≤ 1 - (cost B : ℚ)⁻¹ * δ := by
  classical
  intro a
  let f := readAt a
  let g (u : ℕ) := clip I.2.1 (mark B f u)
  have hg (u : ℕ) : g u < I.2.1 := by unfold g clip; split <;> assumption
  let x : Fin I.1 → Fin I.2.1 := fun u => ⟨g u, hg u⟩
  let p (r : Row) := decide (cspConstraintSat I x r)
  let s (t : Row) := decide (cspConstraintSat (reducePos B I) a t)
  have hs (r : Row) (hr : ∀ t ∈ block B I.2.1 r, s t = true) : p r = true := by
    obtain ⟨hu, hv, hmem⟩ := block_sound (n := I.1) (f := f) (r := r) (q := I.2.1)
      (B := B) fun t ht => (sat_iff (reducePos B I) a t).mp (of_decide_eq_true (hr t ht))
    refine decide_eq_true ((sat_iff I x r).mpr ⟨hu, hv, ?_⟩)
    simpa only [readAt, dite_eq_left hu, dite_eq_left hv, x, g] using hmem
  have hx := h x
  have hl : I.2.2 ≠ [] := by
    intro he
    rw [cspVal, ite_eq_left he] at hx
    linarith
  have hcost : 0 < cost B := by unfold cost; omega
  have hlen : (reducePos B I).2.2.length = cost B * I.2.2.length := length_blocks _ _ _
  have hL : 0 < I.2.2.length := List.length_pos_iff.mpr hl
  have hL' : 0 < (reducePos B I).2.2.length := hlen.symm ▸ Nat.mul_pos hcost hL
  rw [cspVal, ite_eq_right hl, div_le_iff₀ (by positivity)] at hx
  rw [cspVal, ite_eq_right (List.length_pos_iff.mp hL'), div_le_iff₀ (by positivity)]
  have hcount : ((((reducePos B I).2.2.filter s).length : ℚ) + I.2.2.length) ≤
      ((reducePos B I).2.2.length : ℚ) + (I.2.2.filter p).length := by
    exact_mod_cast count_sat p s (block B I.2.1) hs I.2.2
  rw [hlen, Nat.cast_mul] at hcount ⊢
  have hc : (cost B : ℚ) ≠ 0 := by positivity
  rw [sub_mul, one_mul, mul_mul_mul_comm, inv_mul_cancel₀ hc, one_mul]
  change ((I.2.2.filter p).length : ℚ) ≤ _ at hx
  change (((reducePos B I).2.2.filter s).length : ℚ) ≤ _
  linarith

public theorem reduction_exists (e : ℕ) (he : 2 ≤ e) :
    ∃ (c' α' : ℚ) (d' V : ℕ) (T : CSPInstance → CSPInstance),
      PolyRaw T ∧ alphabetReduction 3 e c' α' d' V T := by
  let B := 3 ^ e
  have hcost : 1 ≤ cost B := by change 0 < cost B; unfold cost; positivity
  have hc : (1 : ℚ) ≤ cost B := by exact_mod_cast hcost
  have hc' : (cost B : ℚ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hc
  refine ⟨(cost B : ℚ)⁻¹, 1 / 2, cost B, B + 1, reduce B, poly_reduce B, by decide, he,
    inv_pos.mpr (zero_lt_one.trans_le hc), hc', by norm_num, by norm_num, hcost,
    Nat.succ_pos _, ?_⟩
  intro I hq
  by_cases h : I.2.1 = 0
  · rw [show reduce B I = I from ite_eq_left h]
    refine ⟨?_, by omega, id, Nat.le_mul_of_pos_left _ hcost, id, ?_⟩
    · exact Nat.le_trans (Nat.le_succ _) (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
    intro δ hδ _ hd a
    exact (hd a).trans (sub_le_sub_left ((min_le_right _ _).trans
      (mul_le_of_le_one_left hδ.le hc')) 1)
  rw [show reduce B I = reducePos B I from ite_eq_right h]
  refine ⟨?_, le_rfl, reduce_wf _ _, (length_blocks B I.2.1 I.2.2).le,
    reduce_complete B I hq, ?_⟩
  · change I.1 * (B + 1) ≤ _
    rw [Nat.mul_comm]
    exact Nat.mul_le_mul_left _ (Nat.le_succ _)
  intro δ hδ _ hd a
  exact (reduce_sound B I (Nat.pos_of_ne_zero h) δ hδ hd a).trans
    (sub_le_sub_left (min_le_right _ _) 1)

end MetaMathlibExt.Complexity.KeyTheorems.DinurGapAmplification.Internal
