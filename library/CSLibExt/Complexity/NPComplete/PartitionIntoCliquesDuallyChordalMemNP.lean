/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.PartitionIntoCliquesDuallyChordalDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.DuallyChordalRaw
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import Mathlib.Tactic.Linarith
import MathlibExt.Computability.TuringMachine.Composition

/-!
# PARTITION INTO CLIQUES on dually chordal graphs belongs to NP

This module proves `partitionIntoCliquesDuallyChordal_mem_NP`. The verifier and its proofs are
derived here.
-/

public section

namespace MetaMathlibExt.Complexity.NPComplete.PartitionIntoCliquesDuallyChordal

open MetaMathlibExt BitstringEncoding
open PartitionIntoCliques (PartitionIntoCliquesInstance PartitionIntoCliquesFeasible)
open DuallyChordalRaw (Row OrderingOK orderingRaw)
open Cslib.Complexity.PolynomialEncoding FrameLoop

/-! ### The partition into cliques -/

-- The block part of the certificate: a list `R` of links `(v, r)`, each an edge sending a vertex
-- `v` to the representative `r` of its block. A vertex with no link is the representative of its
-- block; isolated vertices never appear. There are `n - |R| = K` blocks.
private abbrev Pairs := List (ℕ × ℕ)

-- A vertex has at most one link, every link is an edge of `E` in either orientation, a
-- representative is never linked away, and two vertices linked to the same representative are
-- joined.
private def LinksOk (n K : ℕ) (E R : Pairs) : Prop :=
  (R.map (·.1)).Nodup ∧ K + R.length = n ∧ (∀ e ∈ R, (e.1, e.2) ∈ E ∨ (e.2, e.1) ∈ E) ∧
    ∀ e ∈ R, ∀ f ∈ R, e.1 ≠ f.2 ∧ (e.2 = f.2 → e.1 = f.1 ∨ (e.1, f.1) ∈ E ∨ (f.1, e.1) ∈ E)

private instance instDecidableLinksOk (n K : ℕ) (E R : Pairs) : Decidable (LinksOk n K E R) := by
  unfold LinksOk
  infer_instance

private theorem links_sound {n K : ℕ} {E R : Pairs} (hE : ∀ e ∈ E, e.1 < n ∧ e.2 < n)
    (h : LinksOk n K E R) : PartitionIntoCliquesFeasible (n, E, K) := by
  classical
  obtain ⟨hnd, hsum, hedge, hR⟩ := h
  have hb : ∀ e ∈ R, e.1 < n ∧ e.2 < n := fun e he =>
    (hedge e he).elim (hE _) fun h => (hE _ h).symm
  -- The linked vertices are distinct, so `n - |R| = K` vertices are representatives.
  let S := Finset.range n \ (R.map (·.1)).toFinset
  have hS : S.card = K := by
    rw [Finset.card_sdiff_of_subset fun v hv => ?_, List.toFinset_card_of_nodup hnd,
      Finset.card_range, List.length_map, ← hsum, Nat.add_sub_cancel]
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
    exact Finset.mem_range.mpr (hb e he).1
  have hrep (v : Fin n) : ∃ r ∈ S, r = v ∨ (v.val, r) ∈ R := by
    by_cases hv : v.val ∈ R.map (·.1)
    · obtain ⟨⟨_, r⟩, he, rfl⟩ := List.mem_map.mp hv
      refine ⟨r, Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr (hb _ he).2, fun h => ?_⟩, .inr he⟩
      obtain ⟨f, hf, hfr⟩ := List.mem_map.mp (List.mem_toFinset.mp h)
      exact (hR f hf _ he).1 hfr
    · exact ⟨v, by simpa [S] using hv, .inl rfl⟩
  choose r hrS hr using hrep
  refine ⟨S.card, hS.le, fun v => S.equivFin ⟨r v, hrS v⟩, fun j u hu v hv huv => ?_⟩
  have hruv : r u = r v := congrArg Subtype.val (S.equivFin.injective (hu.trans hv.symm))
  have hne : u.val ≠ v.val := fun h => huv (Fin.ext h)
  refine (SimpleGraph.fromRel_adj _ _ _).mpr ⟨huv, ?_⟩
  have h₁ := hr u
  have h₂ := hr v
  rw [hruv] at h₁
  rcases h₁ with h₁ | h₁ <;> rcases h₂ with h₂ | h₂
  · exact absurd (h₁.symm.trans h₂) hne
  · exact (h₁ ▸ hedge _ h₂).symm
  · exact h₂ ▸ hedge _ h₁
  · exact ((hR _ h₁ _ h₂).2 rfl).resolve_left hne

private theorem links_complete {n K : ℕ} {E : Pairs} (hK : 0 < K ∧ K ≤ n)
    (hf : PartitionIntoCliquesFeasible (n, E, K)) :
    ∃ R : Pairs, LinksOk n K E R ∧ ∀ e ∈ R, e.1 < n ∧ e.2 < n := by
  classical
  obtain ⟨k, hk, c, hc⟩ := hf
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  -- The chosen vertex of each block, and `n - K` vertices that are not chosen.
  let r : Fin k → Fin n := Function.invFun c
  have hrc (u : Fin n) : c (r (c u)) = c u := Function.invFun_eq ⟨u, rfl⟩
  have hcard : n - K ≤ (Finset.univ \ Finset.univ.image r).card := by
    have h₁ := Finset.le_card_sdiff (Finset.univ.image r) Finset.univ
    have h₂ := Finset.card_image_le (s := Finset.univ) (f := r)
    have h₃ : k ≤ K := hk
    simp only [Finset.card_univ, Fintype.card_fin] at h₁ h₂
    omega
  obtain ⟨T, hT, hTc⟩ := Finset.exists_subset_card_eq hcard
  have hTr {u : Fin n} (hu : u ∈ T) (j : Fin k) : u ≠ r j := fun h =>
    (Finset.mem_sdiff.mp (hT hu)).2 (h ▸ Finset.mem_image_of_mem r (Finset.mem_univ j))
  have adj (u v : Fin n) (h : c u = c v) (hne : u ≠ v) : (u.val, v.val) ∈ E ∨ (v.val, u.val) ∈ E :=
    ((SimpleGraph.fromRel_adj _ _ _).mp (hc (c v) h rfl hne)).2
  refine ⟨T.toList.map fun u => (u.val, (r (c u)).val), ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [List.map_map]
    exact T.nodup_toList.map Fin.val_injective
  · rw [List.length_map, Finset.length_toList, hTc]
    omega
  · simp only [List.forall_mem_map, Finset.mem_toList]
    exact fun u hu => adj u _ (hrc u).symm (hTr hu _)
  · simp only [List.forall_mem_map, Finset.mem_toList]
    refine fun u hu v _ => ⟨fun h => hTr hu _ (Fin.ext h), fun h =>
      or_iff_not_imp_left.mpr fun hne => adj u v ?_ fun h => hne (congrArg Fin.val h)⟩
    rw [← hrc u, Fin.ext h, hrc]
  · simp only [List.forall_mem_map]
    exact fun u _ => ⟨u.isLt, (r (c u)).isLt⟩

/-! ### The check on decoded certificates -/

-- Certificate: `(R, O)`: the links `R`, and the rows `O` of a maximum neighbourhood ordering of
-- the vertices on an edge (`DuallyChordalRaw.OrderingOK`).
private abbrev Cert := Pairs × List Row

private def Check (i : PartitionIntoCliquesInstance) (c : Cert) : Prop :=
  PartitionIntoCliques.WellFormed i ∧ LinksOk i.1 i.2.2 i.2.1 c.1 ∧ OrderingOK i.1 i.2.1 c.2

-- `DuallyChordalRaw.orderingRaw` decides the ordering condition on encodings.
private theorem orderingRaw_encode {n : ℕ} {E : Pairs} {O : List Row} :
    orderingRaw (bitEncode n) (bitEncode E) (bitEncode O) = true ↔ OrderingOK n E O := by
  have h : Computability.decodeNat (bitEncode n) = n := Option.some.inj (bitDecode_bitEncode n)
  simpa only [h] using DuallyChordalRaw.orderingRaw_iff (N := bitEncode n) (bitDecode_bitEncode E)
    (bitDecode_bitEncode O)

private instance instDecidableOrderingOK {n : ℕ} {E : Pairs} {O : List Row} :
    Decidable (OrderingOK n E O) :=
  decidable_of_iff _ orderingRaw_encode

private instance instDecidableCheck (i : PartitionIntoCliquesInstance) (c : Cert) :
    Decidable (Check i c) := by
  unfold Check PartitionIntoCliques.WellFormed
  infer_instance

private theorem sound {i : PartitionIntoCliquesInstance} {c : Cert} (h : Check i c) :
    WellFormed i ∧ PartitionIntoCliquesFeasible i :=
  ⟨⟨h.1, DuallyChordalRaw.duallyChordal_of_orderingOK h.1.1 h.2.2⟩,
    links_sound (fun e he => ⟨(h.1.1.2 e he).1, (h.1.1.2 e he).2.1⟩) h.2.1⟩

-- A yes-instance has an accepted certificate of encoded length at most `13 L ^ 2 + 1`, where `L`
-- is the encoded length of the instance. The links of the certificate built here are distinct
-- edges, in either orientation, so there are at most `2 |E|` of them.
private theorem complete {i : PartitionIntoCliquesInstance} (hw : WellFormed i)
    (hf : PartitionIntoCliquesFeasible i) :
    ∃ c : Cert, Check i c ∧ (bitEncode c).length ≤ 13 * (bitEncode i).length ^ 2 + 1 := by
  obtain ⟨n, E, K⟩ := i
  obtain ⟨hw, hdc⟩ := hw
  obtain ⟨R, hR, hRb⟩ := links_complete hw.2 hf
  obtain ⟨O, hO, hOl, hOb⟩ := DuallyChordalRaw.exists_orderingOK hw.1 hdc
  refine ⟨(R, O), ⟨hw, hR, hO⟩, ?_⟩
  have hRl : R.length ≤ 2 * E.length := by
    have h := hR.1.of_map.length_le_of_subset (l₂ := E ++ E.map Prod.swap) fun e he =>
      List.mem_append.mpr ((hR.2.2.1 e he).imp_right fun h => List.mem_map.mpr ⟨_, h, rfl⟩)
    simpa [two_mul] using h
  have hE := PolyRaw.length_le_encode_list E
  dsimp only at hRb hOl hOb
  have h₁ := PolyRaw.length_encode_list_le R (3 * n.size + 1) fun e he => by
    have := Nat.size_le_size (hRb e he).1.le
    have := Nat.size_le_size (hRb e he).2.le
    simp only [PolyRaw.length_encode_prod, BinaryNatEncoding.length_bitEncode]
    omega
  have h₂ := DuallyChordalRaw.length_bitEncode_rows_le hOb
  simp only [PolyRaw.length_encode_prod, BinaryNatEncoding.length_bitEncode]
  linarith [Nat.mul_le_mul_right (2 * (3 * n.size + 1) + 1) hRl,
    Nat.mul_le_mul_right (14 * n.size + 7) hOl, Nat.mul_le_mul
      (show 2 * E.length ≤ 2 * n.size + 1 + (2 * (bitEncode E).length + 1 + K.size) by omega)
      (show 2 * n.size + 1 ≤ 2 * n.size + 1 + (2 * (bitEncode E).length + 1 + K.size) by omega)]

/-! ### Membership in NP -/

private theorem polyOrdering : PolyRaw fun q : PartitionIntoCliquesInstance × Cert =>
    decide (OrderingOK q.1.1 q.1.2.1 q.2.2) :=
  ⟨fun s => [orderingRaw (firstFrame (firstFrame s)) (firstFrame (afterFrame (firstFrame s)))
      (afterFrame (afterFrame s))],
    polyBit (DuallyChordalRaw.polyOrderingRaw (polyFirstFrame.comp polyFirstFrame)
      ((polyFirstFrame.comp polyAfterFrame).comp polyFirstFrame)
      (polyAfterFrame.comp polyAfterFrame)),
    fun q => by
      rw [PolyRaw.encode_bool, List.singleton_inj, Bool.eq_iff_iff]
      simp only [PolyRaw.encode_prod, firstFrame_delimit, afterFrame_delimit, orderingRaw_encode,
        decide_eq_true_eq]⟩

attribute [local fun_prop] PolyRaw.le in
private theorem polyCheck :
    PolyRaw fun q : PartitionIntoCliquesInstance × Cert => decide (Check q.1 q.2) := by
  have h := polyOrdering
  -- `LinksOk` is unfolded after the split, so that each part is decidable by instance search.
  simp only [Check, PartitionIntoCliques.WellFormed, Bool.decide_and]
  simp only [LinksOk, ← List.dedup_eq_self, ne_eq, imp_iff_not_or, Bool.decide_and, Bool.decide_or,
    decide_not, List.decide_forall_mem]
  fun_prop

/-- **PARTITION INTO CLIQUES on dually chordal graphs belongs to NP.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem partitionIntoCliquesDuallyChordal_mem_NP :
    partitionIntoCliquesDuallyChordalDec ∈ Cslib.Complexity.NP := by
  have cn := polyCanonical_nat
  have dn := polyDecodable_nat
  have cl := polyCanonical_list (polyCanonical_prod cn cn)
  have dl := polyDecodable_list (polyDecodable_prod dn dn)
  refine mem_NP_of_polyRaw (α := PartitionIntoCliquesInstance) (β := Cert)
    (polyCanonical_prod cn (polyCanonical_prod cl cn))
    (polyDecodable_prod dn (polyDecodable_prod dl dn))
    (polyCanonical_prod cl (polyCanonical_list (polyCanonical_prod cn (polyCanonical_prod cn
      (polyCanonical_prod cn cn)))))
    (polyDecodable_prod dl (polyDecodable_list (polyDecodable_prod dn (polyDecodable_prod dn
      (polyDecodable_prod dn dn)))))
    (P := fun i => WellFormed i ∧ PartitionIntoCliquesFeasible i) (fun x => ?_) polyCheck
    (fun _ _ h => sound (of_decide_eq_true h)) (13 * Polynomial.X ^ 2 + 1) fun i h => ?_
  · cases h : bitDecode (α := PartitionIntoCliquesInstance) x <;>
      simp [partitionIntoCliquesDuallyChordalDec, h]
  · simpa using complete h.1 h.2

end MetaMathlibExt.Complexity.NPComplete.PartitionIntoCliquesDuallyChordal
