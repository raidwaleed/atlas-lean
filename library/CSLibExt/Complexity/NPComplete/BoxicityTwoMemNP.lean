/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.BoxicityTwoDefs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds

/-!
# BOXICITY AT MOST 2 belongs to NP

This module proves `boxicityTwo_mem_NP`: the bitstring decision problem `boxicityTwoDec` belongs to
`Cslib.Complexity.NP`. The certificate, coordinate compression, and polynomial-time verifier are
derived here.

Because the vertex count `n` is binary, listing a rectangle for every isolated vertex could be
exponential in the input length. Instead, the certificate built for a yes-instance lists one entry
`(v, (x₁, y₁), (x₂, y₂))` for each active vertex `v`, that is, each endpoint of an edge in `E`, with
integer corner coordinates.

For a real rectangle representation of a well-formed graph, these coordinates replace each
`x`-coordinate by the number of distinct right-side `x`-coordinates of active vertices strictly
below it, and each `y`-coordinate by the number of distinct upper-side `y`-coordinates of active
vertices strictly below it. They are at most `2 |E|`, and they preserve every comparison of a lower
with an upper corner of active vertices and therefore all pairwise rectangle intersections. In the
soundness direction, any unlisted (hence isolated) vertex receives a fresh point rectangle strictly
past the maximum listed `x`-coordinate, disjoint from every other rectangle.

The verifier checks on the decoded instance and certificate that the input is well formed and that
the listed rectangles represent its edges.
`Cslib.Complexity.PolynomialEncoding.mem_NP_of_polyRaw` derives membership in NP from this check.

## References

* [J. Kratochvíl, *A special planar satisfiability problem and a consequence of its
  NP-completeness* (abstract, pp. 233-252)][kratochvil1994planar] (not read; unverified):
  NP-completeness of recognizing graphs of boxicity at most 2.
-/

namespace MetaMathlibExt.Complexity.NPComplete.BoxicityTwo

open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop
open Cslib.Complexity.PolyTimeKit

private abbrev Box := (ℕ × ℕ) × (ℕ × ℕ)
private abbrev Witness := List (ℕ × Box)

/-! ### Rectangle intersection and coordinate compression -/

private theorem rect_inter_nonempty_iff {a b c d : ℝ × ℝ} (hab : a ≤ b) (hcd : c ≤ d) :
    (Set.Icc a b ∩ Set.Icc c d).Nonempty ↔ a ≤ d ∧ c ≤ b := by
  simp [Set.Icc_inter_Icc, hab, hcd, and_comm]

-- Replace every real number by the number of elements of `P` strictly below it. The values are at
-- most the size of `P`, and every comparison `t ≤ p` with `p ∈ P` is preserved.
private theorem exists_rank (P : Finset ℝ) :
    ∃ r : ℝ → ℕ, (∀ t, r t ≤ P.card) ∧ ∀ t, ∀ p ∈ P, (r t ≤ r p ↔ t ≤ p) := by
  refine ⟨fun t => (P.filter (· < t)).card, fun t => Finset.card_filter_le _ _,
    fun t p hp => ⟨fun h => ?_, fun h => Finset.card_le_card
      (Finset.monotone_filter_right _ fun _ _ hq => hq.trans_le h)⟩⟩
  by_contra! hlt
  exact h.not_gt (Finset.card_lt_card ⟨Finset.monotone_filter_right _ fun _ _ hq => hq.trans hlt,
    fun hs => lt_irrefl p (Finset.mem_filter.mp (hs (Finset.mem_filter.mpr ⟨hp, hlt⟩))).2⟩)

/-! ### Decoded certificate check -/

-- Every end of an edge is listed, every listed corner pair is a rectangle, and two listed
-- rectangles of different vertices meet exactly when the vertices are joined by an edge.
private def Represents (E : List (ℕ × ℕ)) (W : Witness) : Prop :=
  (∀ e ∈ E, (∃ r ∈ W, r.1 = e.1) ∧ ∃ r ∈ W, r.1 = e.2) ∧
    ∀ r ∈ W, r.2.1 ≤ r.2.2 ∧ ∀ s ∈ W, r.1 = s.1 ∨
      ((r.2.1 ≤ s.2.2 ∧ s.2.1 ≤ r.2.2) ↔ ((r.1, s.1) ∈ E ∨ (s.1, r.1) ∈ E))

open Classical in
private theorem polyRaw_check : PolyRaw fun z : BoxicityTwoInstance × Witness =>
    decide (WellFormed z.1 ∧ Represents z.1.2 z.2) := by
  simp only [WellFormed, Represents, Prod.le_def, ← not_lt, ne_eq, ← List.dedup_eq_self,
    List.decide_forall_mem, List.decide_exists_mem, ← decide_eq_decide, Bool.decide_and,
    Bool.decide_or, decide_not]
  fun_prop

private theorem graph_adj {n : ℕ} {E : List (ℕ × ℕ)} {u v : Fin n} (huv : u ≠ v) :
    (Graph (n, E)).Adj u v ↔ (u.val, v.val) ∈ E ∨ (v.val, u.val) ∈ E :=
  (SimpleGraph.fromRel_adj _ u v).trans (and_iff_right huv)

/-! ### Soundness -/

private theorem sound {n : ℕ} {E : List (ℕ × ℕ)} {W : Witness} (h : Represents E W) :
    BoxicityTwoFeasible (n, E) := by
  obtain ⟨hcov, hrows⟩ := h
  let m : ℕ := W.toFinset.sup fun r => r.2.2.1
  -- A listed vertex takes a listed rectangle, and an unlisted one a point to the right of them all.
  have hbox (v : Fin n) : ∃ b : Box, b.1 ≤ b.2 ∧ ((v.val, b) ∈ W ∧ b.2.1 ≤ m ∨
      (∀ r ∈ W, r.1 ≠ v.val) ∧ b.1.1 = m + 1 + v.val ∧ b.2.1 = m + 1 + v.val) := by
    by_cases hv : ∃ r ∈ W, r.1 = v.val
    · obtain ⟨⟨_, b⟩, hr, rfl⟩ := hv
      exact ⟨b, (hrows _ hr).1, .inl ⟨hr,
        Finset.le_sup (f := fun r : ℕ × Box => r.2.2.1) (List.mem_toFinset.mpr hr)⟩⟩
    · exact ⟨((m + 1 + v.val, 0), (m + 1 + v.val, 0)), le_rfl,
        .inr ⟨fun r hr h => hv ⟨r, hr, h⟩, rfl, rfl⟩⟩
  choose b hb hcase using hbox
  let c : ℕ × ℕ → ℝ × ℝ := Prod.map Nat.cast Nat.cast
  have hc (p q : ℕ × ℕ) : c p ≤ c q ↔ p ≤ q := by simp [c, Prod.le_def]
  refine ⟨fun v => c (b v).1, fun v => c (b v).2, fun v => (hc _ _).mpr (hb v), fun u v huv => ?_⟩
  rw [rect_inter_nonempty_iff ((hc _ _).mpr (hb u)) ((hc _ _).mpr (hb v)), hc, hc, graph_adj huv]
  have hne : u.val ≠ v.val := Fin.val_ne_of_ne huv
  -- Both ends of an edge are listed.
  have hends (h : (u.val, v.val) ∈ E ∨ (v.val, u.val) ∈ E) :
      (∃ r ∈ W, r.1 = u.val) ∧ ∃ r ∈ W, r.1 = v.val :=
    h.elim (hcov _) fun h => (hcov _ h).symm
  rcases hcase u with ⟨hu, hum⟩ | ⟨hu, hu1, hu2⟩ <;>
    rcases hcase v with ⟨hv, hvm⟩ | ⟨hv, hv1, hv2⟩
  · exact (((hrows _ hu).2 _ hv).resolve_left hne).symm
  all_goals
    refine iff_of_false (fun h => ?_) fun h => ?_
    · obtain ⟨⟨r, hr, hru⟩, s, hs, hsv⟩ := hends h
      first | exact hu r hr hru | exact hv s hs hsv
    · have h1 := h.1.1
      have h2 := h.2.1
      omega

/-! ### Completeness and certificate size -/

private theorem complete {n : ℕ} {E : List (ℕ × ℕ)} (hw : WellFormed (n, E))
    (hf : BoxicityTwoFeasible (n, E)) :
    ∃ W : Witness, Represents E W ∧ (bitEncode W).length ≤
      2 * (bitEncode (n, E)).length * (2 * (20 * (bitEncode (n, E)).length + 5) + 1) := by
  classical
  obtain ⟨lo, hi, hvalid, hadj⟩ := hf
  let ends : List ℕ := E.map Prod.fst ++ E.map Prod.snd
  let S : Finset (Fin n) := Finset.univ.filter fun v => v.val ∈ ends
  have hS : S.card ≤ 2 * E.length :=
    (Finset.card_le_card_of_injOn (t := ends.toFinset) Fin.val (fun v hv => by simpa [S] using hv)
      Fin.val_injective.injOn).trans
      ((List.toFinset_card_le ends).trans (by simp [ends, two_mul]))
  obtain ⟨rx, hrx, hx⟩ := exists_rank (S.image fun v => (hi v).1)
  obtain ⟨ry, hry, hy⟩ := exists_rank (S.image fun v => (hi v).2)
  let row (v : Fin n) : ℕ × Box :=
    (v.val, (rx (lo v).1, ry (lo v).2), (rx (hi v).1, ry (hi v).2))
  have hrow (u : Fin n) {v : Fin n} (hv : v ∈ S) : (row u).2.1 ≤ (row v).2.2 ↔ lo u ≤ hi v :=
    and_congr (hx _ _ (Finset.mem_image_of_mem _ hv)) (hy _ _ (Finset.mem_image_of_mem _ hv))
  have hmem {v : Fin n} (hv : v.val ∈ ends) : ∃ r ∈ S.toList.map row, r.1 = v.val :=
    ⟨row v, List.mem_map_of_mem (Finset.mem_toList.mpr (by simpa [S] using hv)), rfl⟩
  refine ⟨S.toList.map row, ⟨fun e he => ?_, ?_⟩, ?_⟩
  · obtain ⟨hu, hv, -⟩ := hw.2 e he
    exact ⟨hmem (v := ⟨e.1, hu⟩) (List.mem_append_left _ (List.mem_map_of_mem he)),
      hmem (v := ⟨e.2, hv⟩) (List.mem_append_right _ (List.mem_map_of_mem he))⟩
  · simp only [List.forall_mem_map, Finset.mem_toList]
    refine fun u hu => ⟨(hrow u hu).mpr (hvalid u), fun v hv =>
      or_iff_not_imp_left.mpr fun hne => ?_⟩
    have huv : u ≠ v := fun h => hne (congrArg Fin.val h)
    rw [hrow u hv, hrow v hu, ← rect_inter_nonempty_iff (hvalid u) (hvalid v), ← hadj u v huv]
    exact graph_adj huv
  · have hm : (bitEncode (n, E)).length = 2 * n.size + 1 + (bitEncode E).length := by
      rw [length_bitEncode_prod, BinaryNatEncoding.length_bitEncode]
    have hE := length_le_length_bitEncode E
    refine (length_bitEncode_list_le (m := 20 * (bitEncode (n, E)).length + 5) ?_).trans
      (Nat.mul_le_mul_right _ ?_)
    · simp only [List.forall_mem_map]
      intro v _
      have hv := Nat.size_le_size v.isLt.le
      have hsx t := (size_le_self _).trans ((hrx t).trans Finset.card_image_le)
      have hsy t := (size_le_self _).trans ((hry t).trans Finset.card_image_le)
      have h1 := hsx (lo v).1
      have h2 := hsy (lo v).2
      have h3 := hsx (hi v).1
      have h4 := hsy (hi v).2
      simp only [row, length_bitEncode_prod, BinaryNatEncoding.length_bitEncode]
      omega
    · rw [List.length_map, Finset.length_toList]
      omega

/-! ### Membership in NP -/

/-- **BOXICITY AT MOST 2 belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem boxicityTwo_mem_NP :
    boxicityTwoDec ∈ Cslib.Complexity.NP := by
  classical
  have cn := polyCanonical_nat
  have dn := polyDecodable_nat
  have cp := polyCanonical_prod cn cn
  have dp := polyDecodable_prod dn dn
  refine mem_NP_of_polyRaw (polyCanonical_prod cn (polyCanonical_list cp))
    (polyDecodable_prod dn (polyDecodable_list dp))
    (polyCanonical_list (polyCanonical_prod cn (polyCanonical_prod cp cp)))
    (polyDecodable_list (polyDecodable_prod dn (polyDecodable_prod dp dp)))
    (P := fun i => WellFormed i ∧ BoxicityTwoFeasible i) (fun x => ?_) polyRaw_check
    (fun _ _ h => (of_decide_eq_true h).imp_right sound)
    (2 * Polynomial.X * (2 * (20 * Polynomial.X + 5) + 1)) fun i hi => ?_
  · cases hx : bitDecode (α := BoxicityTwoInstance) x <;> simp [boxicityTwoDec, hx]
  · obtain ⟨W, hW, hlen⟩ := complete hi.1 hi.2
    exact ⟨W, decide_eq_true ⟨hi.1, hW⟩, by simpa using hlen⟩

end MetaMathlibExt.Complexity.NPComplete.BoxicityTwo
