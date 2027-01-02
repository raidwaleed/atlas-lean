/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.DominatingSetCoTrapezoidGraphs
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLoops
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import Mathlib.Tactic.Linarith

/-!
# DOMINATING SET on co-trapezoid graphs belongs to NP

The certificate consists of a list of the vertices *outside* a dominating set, each joined by an
edge to a vertex inside it, and a table of trapezoids for edge endpoints. Each row gives a vertex
label and four natural-number coordinates for the two closed sides of the trapezoid. Isolated
vertices need no rows.
-/

namespace MetaMathlibExt.Complexity.NPComplete.DominatingSetCoTrapezoidGraphs

open DominatingSet (DominatingSetInstance DominatingSetFeasible Graph)
open BitstringEncoding Cslib.Complexity.PolynomialEncoding FrameLoop
open Cslib.Complexity.PolyTimeKit (length_bitEncode_list_le length_bitEncode_prod)

/-! ### Intersections, including degenerate sides and crossings between the two lines -/

private theorem cross {S T : Set (ℝ × ℝ)} (hs : Convex ℝ S) (ht : Convex ℝ T)
    {a b c d y z : ℝ} (ha : (a, y) ∈ S) (hb : (b, y) ∈ T)
    (hc : (c, z) ∈ S) (hd : (d, z) ∈ T) (hab : a ≤ b) (hdc : d ≤ c) : (S ∩ T).Nonempty := by
  obtain ⟨u, v, hu, hv, huv, he⟩ := Icc_subset_segment
    (show (0 : ℝ) ∈ Set.Icc (a - b) (c - d) from ⟨sub_nonpos.mpr hab, sub_nonneg.mpr hdc⟩)
  refine ⟨_, hs ha hc hu hv huv, ?_⟩
  convert ht hb hd hu hv huv using 1
  ext
  · change u * a + v * c = u * b + v * d
    change u * (a - b) + v * (c - d) = 0 at he
    linarith
  · rfl

-- If the first trapezoid ends strictly before the second begins on both lines, then the line
-- through `(b, 1)` and `(d, 0)` separates them.
private theorem gap {a b c d e f g h : ℝ} (hab : a ≤ b) (hcd : c ≤ d) (hef : e ≤ f)
    (hgh : g ≤ h) (ht : b < e) (hb : d < g) :
    ¬ (trapezoid a b c d ∩ trapezoid e f g h).Nonempty := by
  let φ : ℝ × ℝ →ₗ[ℝ] ℝ := .fst ℝ ℝ ℝ - (b - d) • .snd ℝ ℝ ℝ
  have h₁ : trapezoid a b c d ⊆ {p | φ p ≤ d} := by
    apply convexHull_min _ (convex_halfSpace_le φ.isLinear _)
    simp [Set.insert_subset_iff, φ, hab, hcd]
  have h₂ : trapezoid e f g h ⊆ {p | d < φ p} := by
    apply convexHull_min _ (convex_halfSpace_gt φ.isLinear _)
    simp only [Set.insert_subset_iff, Set.singleton_subset_iff, Set.mem_ofPred_eq]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [φ] <;> linarith
  rintro ⟨p, hp, hq⟩
  exact (show φ p ≤ d from h₁ hp).not_gt (h₂ hq)

private theorem separated_iff {a b c d e f g h : ℝ} (hab : a ≤ b) (hcd : c ≤ d) (hef : e ≤ f)
    (hgh : g ≤ h) : ¬ (trapezoid a b c d ∩ trapezoid e f g h).Nonempty ↔
      (b < e ∧ d < g) ∨ (f < a ∧ h < c) := by
  constructor
  · intro hn
    by_contra! hn'
    apply hn
    have side {a b c d e f g h : ℝ} (ht : f < a → c ≤ h) :
        ∃ x y z : ℝ, (x, z) ∈ trapezoid a b c d ∧ (y, z) ∈ trapezoid e f g h ∧ x ≤ y := by
      rcases le_or_gt a f with h₁ | h₁
      · exact ⟨a, f, 1, subset_convexHull ℝ _ (by simp), subset_convexHull ℝ _ (by simp), h₁⟩
      · exact ⟨c, h, 0, subset_convexHull ℝ _ (by simp), subset_convexHull ℝ _ (by simp), ht h₁⟩
    obtain ⟨_, _, _, hx, hy, hxy⟩ := side (b := b) (d := d) (e := e) (g := g) hn'.2
    obtain ⟨_, _, _, hu, hv, huv⟩ := side (b := f) (d := h) (e := a) (g := c) hn'.1
    exact cross (convex_convexHull ℝ _) (convex_convexHull ℝ _) hx hy hv hu hxy huv
  · rintro (⟨ht, hb⟩ | ⟨ht, hb⟩)
    · exact gap hab hcd hef hgh ht hb
    · rw [Set.inter_comm]
      exact gap hef hgh hab hcd ht hb

/-! ### Edges in both directions -/

private def arcs (E : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  E ++ E.map fun e => (e.2, e.1)

private theorem adj_iff {i : DominatingSetInstance} (u v : Fin i.1) :
    (Graph i).Adj u v ↔ u ≠ v ∧ (u.val, v.val) ∈ arcs i.2.1 := by
  simp [Graph, Cslib.Complexity.Karp.edgeGraph, arcs]

private theorem arc_lt {i : DominatingSetInstance} (hw : DominatingSet.WellFormed i) {e : ℕ × ℕ}
    (he : e ∈ arcs i.2.1) : e.1 < i.1 ∧ e.2 < i.1 ∧ e.1 ≠ e.2 := by
  grind [arcs, DominatingSet.WellFormed]

/-! ### Listing the vertices outside a dominating set -/

-- The entries of `L` are distinct, there are at least `n - K` of them, and each has an edge to a
-- vertex outside `L`. `DominatingSetPartialGridMemNP.lean` uses an equivalent test.
private def Omitted (i : DominatingSetInstance) (L : List ℕ) : Prop :=
  L.Nodup ∧ i.1 ≤ i.2.2 + L.length ∧ ∀ v ∈ L, ∃ e ∈ arcs i.2.1, e.1 = v ∧ e.2 ∉ L

private theorem Omitted.sound {i : DominatingSetInstance} {L : List ℕ}
    (hw : DominatingSet.WellFormed i) (h : Omitted i L) : DominatingSetFeasible i := by
  obtain ⟨hL, hc, h⟩ := h
  lift L to List (Fin i.1) using fun v hv => by
    obtain ⟨e, he, rfl, -⟩ := h v hv
    exact (arc_lt hw he).1
  refine ⟨L.toFinsetᶜ, ?_, fun v => or_iff_not_imp_left.mpr fun hv => ?_⟩
  · rw [List.length_map] at hc
    rw [Finset.card_compl, Fintype.card_fin, List.toFinset_card_of_nodup hL.of_map]
    omega
  · obtain ⟨e, he, h₁, hu⟩ := h v (List.mem_map_of_mem (by simpa using hv))
    obtain ⟨-, h₂, hn⟩ := arc_lt hw he
    refine ⟨⟨e.2, h₂⟩, by simpa using fun h => hu (List.mem_map_of_mem h), .symm ?_⟩
    exact (adj_iff _ _).mpr ⟨Fin.ne_of_val_ne (h₁ ▸ hn), h₁ ▸ he⟩

private theorem omitted {i : DominatingSetInstance} (h : DominatingSetFeasible i) :
    ∃ L, Omitted i L ∧ L.length ≤ 2 * i.2.1.length ∧ ∀ v ∈ L, v < i.1 := by
  obtain ⟨S, hk, hs⟩ := h
  let L := Sᶜ.toList.map Fin.val
  have hn : L.Nodup := Sᶜ.nodup_toList.map Fin.val_injective
  have ha : ∀ v ∈ L, ∃ e ∈ arcs i.2.1, e.1 = v ∧ e.2 ∉ L := by
    simp only [L, List.forall_mem_map, Finset.mem_toList, Finset.mem_compl]
    intro v hv
    obtain ⟨u, hu, he⟩ := (hs v).resolve_left hv
    exact ⟨_, ((adj_iff v u).mp he.symm).2, rfl, by simpa [Fin.val_inj] using hu⟩
  have hl := hn.length_le_of_subset (l₂ := (arcs i.2.1).map Prod.fst) fun v hv => by
    obtain ⟨e, he, rfl, -⟩ := ha v hv
    exact List.mem_map_of_mem he
  refine ⟨L, ⟨hn, ?_, ha⟩, by simpa [arcs, two_mul] using hl, by simp [L]⟩
  have := Finset.card_compl_add_card S
  rw [Fintype.card_fin] at this
  rw [List.length_map, Finset.length_toList]
  omega

/-! ### A table for the nonisolated vertices -/

private abbrev Sides := (ℕ × ℕ) × (ℕ × ℕ)
private abbrev Row := ℕ × Sides

private def Apart (p q : Sides) : Prop :=
  (p.1.2 < q.1.1 ∧ p.2.2 < q.2.1) ∨ (q.1.2 < p.1.1 ∧ q.2.2 < p.2.1)

private def Drawing (E : List (ℕ × ℕ)) (D : List Row) : Prop :=
  (∀ e ∈ arcs E, ∃ r ∈ D, r.1 = e.1) ∧
  ∀ r ∈ D, (r.2.1.1 ≤ r.2.1.2 ∧ r.2.2.1 ≤ r.2.2.2) ∧
    ∀ s ∈ D, r.1 = s.1 ∨ ((r.1, s.1) ∈ arcs E ↔ Apart r.2 s.2)

-- An unlisted vertex has no incident edges. Its top side spans every listed top left endpoint.
private theorem Drawing.sound {i : DominatingSetInstance} {D : List Row} (hd : Drawing i.2.1 D) :
    IsTrapezoidGraph (Graph i)ᶜ := by
  let m := D.toFinset.sup fun r => r.2.1.1
  let wide : Sides := ((0, m), (0, 0))
  have place (v : Fin i.1) : ∃ p : Sides, (p.1.1 ≤ p.1.2 ∧ p.2.1 ≤ p.2.2) ∧ p.1.1 ≤ m ∧
      ((v.val, p) ∈ D ∨ (∀ u, ¬(Graph i).Adj v u) ∧ p = wide) := by
    by_cases h : ∃ p, (v.val, p) ∈ D
    · obtain ⟨p, h⟩ := h
      exact ⟨p, (hd.2 _ h).1, Finset.le_sup (f := fun r : Row => r.2.1.1)
        (List.mem_toFinset.mpr h), .inl h⟩
    · refine ⟨wide, by simp [wide], Nat.zero_le _, .inr ⟨fun u hu => ?_, rfl⟩⟩
      obtain ⟨⟨_, q⟩, hr, rfl⟩ := hd.1 _ ((adj_iff v u).mp hu).2
      exact h ⟨q, hr⟩
  choose p hv hm hp using place
  have valid (v) : ((p v).1.1 : ℝ) ≤ (p v).1.2 ∧ ((p v).2.1 : ℝ) ≤ (p v).2.2 := by
    exact_mod_cast hv v
  refine ⟨fun v => (p v).1.1, fun v => (p v).1.2, fun v => (p v).2.1, fun v => (p v).2.2,
    valid, fun u v huv => ?_⟩
  rw [SimpleGraph.compl_adj, and_iff_right huv, ← not_iff_not, not_not,
    separated_iff (valid u).1 (valid u).2 (valid v).1 (valid v).2]
  simp only [Nat.cast_lt]
  change (Graph i).Adj u v ↔ Apart (p u) (p v)
  rcases hp u with hu | ⟨hu, eu⟩
  · rcases hp v with hv | ⟨hv, ev⟩
    · rw [adj_iff, and_iff_right huv]
      exact ((hd.2 _ hu).2 _ hv).resolve_left (mt Fin.ext huv)
    · simp [Apart, ev, wide, (hm u).not_gt, mt SimpleGraph.Adj.symm (hv u)]
  · simp [Apart, eu, wide, (hm v).not_gt, hu v]

-- Only comparisons of a left endpoint against a right endpoint matter, so count just
-- the left endpoints, with multiplicity. In particular, ties do not create gaps.
private noncomputable def rank {n : ℕ} (a : Fin n → ℝ) (x : ℝ) :=
  (Finset.univ.filter fun v => a v ≤ x).card

private theorem rank_le {n : ℕ} (a : Fin n → ℝ) (u : Fin n) (y : ℝ) :
    rank a (a u) ≤ rank a y ↔ a u ≤ y := by
  have mono : Monotone (fun x => Finset.univ.filter fun v => a v ≤ x) :=
    fun _ _ h => Finset.monotone_filter_right _ fun _ _ hv => hv.trans h
  refine ⟨fun h => le_of_not_gt fun hy => h.not_gt (Finset.card_lt_card ?_),
    fun h => Finset.card_le_card (mono h)⟩
  exact (Finset.ssubset_iff_of_subset (mono hy.le)).mpr ⟨u, by simp, by simp [hy.not_ge]⟩

private theorem drawing {i : DominatingSetInstance} (hw : DominatingSet.WellFormed i)
    (ht : IsTrapezoidGraph (Graph i)ᶜ) :
    ∃ D, Drawing i.2.1 D ∧ D.length ≤ 2 * i.2.1.length ∧ ∀ r ∈ D,
      r.1 ≤ i.1 ∧ r.2.1.1 ≤ i.1 ∧ r.2.1.2 ≤ i.1 ∧ r.2.2.1 ≤ i.1 ∧ r.2.2.2 ≤ i.1 := by
  obtain ⟨a, b, c, d, hv, ha⟩ := ht
  let row (v : Fin i.1) : Row := (v.val, (rank a (a v), rank a (b v)), rank c (c v), rank c (d v))
  obtain ⟨L, hL⟩ : ∃ L : List (Fin i.1), L.map Fin.val = (arcs i.2.1).map Prod.fst :=
    CanLift.prf _ (List.forall_mem_map.mpr fun e he => (arc_lt hw he).1)
  refine ⟨L.map row, ⟨fun e he => ?_, ?_⟩, ?_, ?_⟩
  · obtain ⟨v, hv, h⟩ := List.mem_map.mp (hL ▸ List.mem_map_of_mem he : e.1 ∈ L.map Fin.val)
    exact ⟨_, List.mem_map_of_mem hv, h⟩
  · simp only [List.forall_mem_map]
    refine fun u _ => ⟨⟨(rank_le a u _).mpr (hv u).1, (rank_le c u _).mpr (hv u).2⟩,
      fun v _ => or_iff_not_imp_left.mpr fun hne => ?_⟩
    have huv : u ≠ v := mt (congrArg Fin.val) hne
    have h := ha u v huv
    rw [SimpleGraph.compl_adj, and_iff_right huv, adj_iff u v, and_iff_right huv] at h
    have h' := not_congr h
    rw [not_not, separated_iff (hv u).1 (hv u).2 (hv v).1 (hv v).2] at h'
    simpa only [row, Apart, lt_iff_not_ge, rank_le] using h'
  · simpa [arcs, two_mul] using (congrArg List.length hL).le
  · have small (f : Fin i.1 → ℝ) (x) : rank f x ≤ i.1 := by
      simpa [rank] using (Finset.card_filter_le Finset.univ (fun v => f v ≤ x))
    simp only [List.forall_mem_map]
    exact fun v _ => ⟨v.isLt.le, small _ _, small _ _, small _ _, small _ _⟩

/-! ### The decoded certificate test -/

private abbrev Cert := List ℕ × List Row

private def Accept (i : DominatingSetInstance) (w : Cert) : Prop :=
  DominatingSet.WellFormed i ∧ 0 < i.2.2 ∧ i.2.2 ≤ i.1 ∧ Omitted i w.1 ∧ Drawing i.2.1 w.2

private instance (i : DominatingSetInstance) : DecidablePred (Accept i) := fun w => by
  unfold Accept DominatingSet.WellFormed Omitted Drawing Apart
  infer_instance

attribute [local fun_prop] PolyRaw.le in
private theorem polyAccept :
    PolyRaw fun z : DominatingSetInstance × Cert => decide (Accept z.1 z.2) := by
  simp only [Accept, DominatingSet.WellFormed, Omitted, Drawing, Apart, arcs,
    ← List.dedup_eq_self, ne_eq, Bool.decide_and, Bool.decide_or, decide_not,
    Bool.decide_iff_dist, beq_eq_decide, List.decide_forall_mem, List.decide_exists_mem]
  fun_prop

private theorem sound {i : DominatingSetInstance} {w : Cert} (h : Accept i w) :
    WellFormed i ∧ DominatingSetFeasible i :=
  ⟨⟨h.1, h.2.2.2.2.sound, h.2.1, h.2.2.1⟩, h.2.2.2.1.sound h.1⟩

private theorem complete {i : DominatingSetInstance} (hw : WellFormed i)
    (hf : DominatingSetFeasible i) :
    ∃ w : Cert, Accept i w ∧ (bitEncode w).length ≤ 26 * (bitEncode i).length ^ 2 + 1 := by
  obtain ⟨L, hL, lL, bL⟩ := omitted hf
  obtain ⟨D, hD, lD, bD⟩ := drawing hw.1 hw.2.1
  refine ⟨(L, D), ⟨hw.1, hw.2.2.1, hw.2.2.2, hL, hD⟩, ?_⟩
  have sL := length_bitEncode_list_le (l := L) (m := i.1.size) fun v hv => by
    simpa using Nat.size_le_size (bL v hv).le
  have sD := length_bitEncode_list_le (l := D) (m := 11 * i.1.size + 5) fun r hr => by
    simp only [length_bitEncode_prod, BinaryNatEncoding.length_bitEncode]
    grind [→ Nat.size_le_size]
  have hE := PolyRaw.length_le_encode_list i.2.1
  have hN := length_bitEncode_prod i
  rw [length_bitEncode_prod i.2, BinaryNatEncoding.length_bitEncode] at hN
  have h := Nat.mul_le_mul (show 2 * L.length + 11 * D.length ≤ 26 * (bitEncode i).length by omega)
    (show 2 * i.1.size + 1 ≤ (bitEncode i).length by omega)
  rw [length_bitEncode_prod]
  linarith

/-- **DOMINATING SET for co-trapezoid graphs belongs to NP.** A yes-instance has a polynomially
bounded certificate checkable in polynomial time. -/
public theorem dominatingSetCoTrapezoidGraphs_mem_NP :
    dominatingSetCoTrapezoidGraphsDec ∈ Cslib.Complexity.NP := by
  have cn := polyCanonical_nat
  have cp := polyCanonical_prod cn cn
  have dn := polyDecodable_nat
  have dp := polyDecodable_prod dn dn
  refine mem_NP_of_polyRaw
    (polyCanonical_prod cn (polyCanonical_prod (polyCanonical_list cp) cn))
    (polyDecodable_prod dn (polyDecodable_prod (polyDecodable_list dp) dn))
    (polyCanonical_prod (polyCanonical_list cn)
      (polyCanonical_list (polyCanonical_prod cn (polyCanonical_prod cp cp))))
    (polyDecodable_prod (polyDecodable_list dn)
      (polyDecodable_list (polyDecodable_prod dn (polyDecodable_prod dp dp))))
    (P := fun i => WellFormed i ∧ DominatingSetFeasible i) (fun x => ?_) polyAccept
    (fun _ _ h => sound (of_decide_eq_true h)) (26 * Polynomial.X ^ 2 + 1) fun i h => ?_
  · cases h : bitDecode (α := DominatingSetInstance) x <;>
      simp [dominatingSetCoTrapezoidGraphsDec, h]
  · simpa using complete h.1 h.2

end MetaMathlibExt.Complexity.NPComplete.DominatingSetCoTrapezoidGraphs
