/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.BalancedBicliqueDefs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import Mathlib.Data.Finset.Fin

/-!
# BALANCED BICLIQUE belongs to NP

The certificate lists the two sides. The check `Accepts` runs on the decoded instance and the
decoded lists. It verifies that the instance is well formed, that both lists have the required
length, that their concatenation has distinct entries in range, and that every cross pair is a
listed edge in one of the two orientations.

The number of vertices is binary, so it need not be polynomial in the input length. Instead,
when the sides are nonempty every selected vertex is an endpoint of a listed edge. This bounds
the number of entries independently of the number of isolated vertices.
-/

namespace MetaMathlibExt.Complexity.NPComplete.BalancedBiclique

open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop

/-! ### Two lists as a certificate -/

private def Sides (i : BalancedBicliqueInstance) (A B : List ℕ) : Prop :=
  A.length = i.2.2 ∧ B.length = i.2.2 ∧ (∀ v ∈ A ++ B, v < i.1) ∧ (A ++ B).Nodup ∧
    ∀ a ∈ A, ∀ b ∈ B, (a, b) ∈ i.2.1 ∨ (b, a) ∈ i.2.1

private theorem feasible_iff_sides (i : BalancedBicliqueInstance) :
    BalancedBicliqueFeasible i ↔ ∃ A B, Sides i A B := by
  constructor
  · rintro ⟨S, T, hS, hT, hd, he⟩
    refine ⟨S.toList.map Fin.val, T.toList.map Fin.val, by simpa using hS, by simpa using hT,
      ?_, List.nodup_append.mpr ⟨S.nodup_toList.map Fin.val_injective,
        T.nodup_toList.map Fin.val_injective, ?_⟩, ?_⟩
    · intro v hv
      rcases List.mem_append.mp hv with hv | hv <;>
        obtain ⟨u, -, rfl⟩ := List.mem_map.mp hv <;> exact u.isLt
    · intro a ha b hb hab
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ha
      obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hb
      obtain rfl := Fin.ext hab
      exact Finset.disjoint_left.mp hd (Finset.mem_toList.mp hu) (Finset.mem_toList.mp hv)
    · intro a ha b hb
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ha
      obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hb
      exact (he u (Finset.mem_toList.mp hu) v (Finset.mem_toList.mp hv)).2
  · rintro ⟨A, B, hA, hB, hlt, hnd, he⟩
    obtain ⟨ha, hb, hd⟩ := List.nodup_append.mp hnd
    have h₁ : ∀ a ∈ A.toFinset, a < i.1 := fun a h =>
      hlt a (List.mem_append_left _ (List.mem_toFinset.mp h))
    have h₂ : ∀ b ∈ B.toFinset, b < i.1 := fun b h =>
      hlt b (List.mem_append_right _ (List.mem_toFinset.mp h))
    refine ⟨A.toFinset.attachFin h₁, B.toFinset.attachFin h₂, ?_, ?_, ?_, ?_⟩
    · rw [Finset.card_attachFin, List.toFinset_card_of_nodup ha, hA]
    · rw [Finset.card_attachFin, List.toFinset_card_of_nodup hb, hB]
    · simp only [Finset.disjoint_left, Finset.mem_attachFin, List.mem_toFinset]
      exact fun v hv hw => hd _ hv _ hw rfl
    · intro a ha b hb
      simp only [Finset.mem_attachFin, List.mem_toFinset] at ha hb
      exact ⟨fun h => hd _ ha _ hb (congrArg Fin.val h), he _ ha _ hb⟩

/-- If `Sides i A B` holds, then the encoding of `(A, B)` is no longer than the square of the length
of the encoding of `i`. -/
private theorem certificate_size {i : BalancedBicliqueInstance} {A B : List ℕ}
    (h : Sides i A B) : (bitEncode (A, B)).length ≤ (bitEncode i).length ^ 2 := by
  obtain ⟨n, E, k⟩ := i
  obtain ⟨ha, hb, hlt, hnd, he⟩ := h
  dsimp only at ha hb hlt he
  have hk : k ≤ 2 * E.length := by
    by_cases h0 : k = 0
    · simp [h0]
    obtain ⟨b, hb'⟩ := List.exists_mem_of_ne_nil (l := B) (by intro h; simp [h] at hb; omega)
    have hs : A ⊆ E.map Prod.fst ++ E.map Prod.snd := by
      intro a ha'
      rcases he a ha' b hb' with hab | hba
      · exact List.mem_append_left _ (List.mem_map_of_mem (f := Prod.fst) hab)
      · exact List.mem_append_right _ (List.mem_map_of_mem (f := Prod.snd) hba)
    simpa [ha, two_mul] using ((List.nodup_append.mp hnd).1.subperm hs).length_le
  have hA := PolyRaw.length_encode_list_le A _ fun a h =>
    PolyRaw.length_encode_nat_mono (hlt a (List.mem_append_left _ h)).le
  have hB := PolyRaw.length_encode_list_le B _ fun b h =>
    PolyRaw.length_encode_nat_mono (hlt b (List.mem_append_right _ h)).le
  have hm := Nat.mul_le_mul_right (2 * (bitEncode n).length + 1)
    (hk.trans (Nat.mul_le_mul_left 2 (PolyRaw.length_le_encode_list E)))
  rw [ha] at hA
  rw [hb] at hB
  have hs := four_mul_le_pow_two_add (2 * (bitEncode E).length) (2 * (bitEncode n).length + 1)
  have hN : 2 * (bitEncode E).length + (2 * (bitEncode n).length + 1) + 1 ≤
      (bitEncode (n, E, k)).length := by
    simp only [PolyRaw.length_encode_prod]
    omega
  refine le_trans ?_ (Nat.pow_le_pow_left hN 2)
  rw [PolyRaw.length_encode_prod]
  linarith

/-! ### Membership in NP -/

/-- The certificate `(A, B)` is accepted for `i` when `i` is well formed and `Sides i A B` holds. -/
private def Accepts (q : BalancedBicliqueInstance × List ℕ × List ℕ) : Prop :=
  WellFormed q.1 ∧ Sides q.1 q.2.1 q.2.2

private instance : DecidablePred Accepts := fun q => by
  unfold Accepts WellFormed Sides
  infer_instance

private theorem polyAccepts : PolyRaw fun q => decide (Accepts q) := by
  simp only [Accepts, WellFormed, Sides, ← List.dedup_eq_self, Bool.decide_and, Bool.decide_or,
    List.decide_forall_mem, ne_eq, decide_not]
  fun_prop

/-- **BALANCED BICLIQUE belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem balancedBiclique_mem_NP :
    balancedBicliqueDec ∈ Cslib.Complexity.NP := by
  have cn := polyCanonical_nat
  have dn := polyDecodable_nat
  have cl := polyCanonical_list cn
  have dl := polyDecodable_list dn
  refine mem_NP_of_polyRaw
    (polyCanonical_prod cn (polyCanonical_prod (polyCanonical_list (polyCanonical_prod cn cn)) cn))
    (polyDecodable_prod dn (polyDecodable_prod (polyDecodable_list (polyDecodable_prod dn dn)) dn))
    (polyCanonical_prod cl cl) (polyDecodable_prod dl dl)
    (P := fun i => WellFormed i ∧ BalancedBicliqueFeasible i) (fun x => ?_) polyAccepts
    (fun i s h => ?_) (Polynomial.X ^ 2) fun i ⟨hw, hf⟩ => ?_
  · cases h : bitDecode (α := BalancedBicliqueInstance) x <;> simp [balancedBicliqueDec, h]
  · obtain ⟨hw, hs⟩ := of_decide_eq_true h
    exact ⟨hw, (feasible_iff_sides i).mpr ⟨_, _, hs⟩⟩
  · obtain ⟨A, B, h⟩ := (feasible_iff_sides i).mp hf
    exact ⟨(A, B), decide_eq_true ⟨hw, h⟩, by simpa using certificate_size h⟩

end MetaMathlibExt.Complexity.NPComplete.BalancedBiclique
