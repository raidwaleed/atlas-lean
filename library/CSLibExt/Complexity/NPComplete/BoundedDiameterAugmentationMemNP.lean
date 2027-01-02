/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.BoundedDiameterAugmentationDefs
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import Mathlib.Data.List.ProdSigma
import Mathlib.Data.Nat.Choose.Bounds
import MathlibExt.Combinatorics.SimpleGraph.ConnectedParent

/-!
# BOUNDED DIAMETER AUGMENTATION belongs to NP

On the decoded instance the verifier checks that the unary list consists of `n` true bits,
that the original edges have distinct endpoints in range with no repeated edge in either
orientation, and that `0 < D < n` and `0 < K`. It enumerates the vertices from the length
of the unary list, not from a binary bound.

The verifier checks a proposed edge list `T` of length at most `K` and a list of distance
records. Every ordered vertex pair must have a record `(d, a, b)`. Each record must have
`b < n` and `d ≤ D`, and unless `a = b` there must be a record from `a` to a vertex linked
to `b` by an original or proposed edge at a strictly smaller level. This proves an upper
bound on distances even with repeated records.

For a well-formed feasible instance, one orientation of each augmenting edge and the actual
distances for all ordered pairs give an accepted certificate of encoded length at most
`22 * (n + 1) ^ 3`. The shared `mem_NP_of_polyRaw` theorem handles decoding.
-/

namespace MetaMathlibExt.Complexity.NPComplete.BoundedDiameterAugmentation

open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.Karp (edgeGraph)
open Cslib.Complexity.PolynomialEncoding FrameLoop
open Cslib.Complexity.PolyTimeKit

private abbrev Edges := List (ℕ × ℕ)
private abbrev Level := ℕ × ℕ × ℕ

/-- The proposed added edges and the list of distance records `(d, a, b)`. -/
private abbrev Certificate := Edges × List Level

private def linked (E : Edges) (b p : ℕ) : Bool :=
  E.any fun e => decide (e = (b, p)) || decide (e = (p, b))

private def validLevel (n D : ℕ) (E T : Edges) (R : List Level) (r : Level) : Bool :=
  decide (r.2.2 < n) && !decide (D < r.1) &&
    (decide (r.2.1 = r.2.2) || R.any fun s =>
      decide (s.2.1 = r.2.1) && decide (s.1 < r.1) &&
        (linked E r.2.2 s.2.2 || linked T r.2.2 s.2.2))

private def check (i : BoundedDiameterAugmentationInstance) (c : Certificate) : Bool :=
  let n := i.1.length
  let E := i.2.1
  let D := i.2.2.1
  let K := i.2.2.2
  let V := List.range n
  i.1.all id && (decide (E.dedup = E) && E.all fun e =>
    decide (e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2 ∧ (e.2, e.1) ∉ E)) &&
    decide (0 < D ∧ D < n ∧ 0 < K) && !decide (K < c.1.length) &&
    (V.all fun a => V.all fun b => c.2.any fun r => decide (r.2 = (a, b))) &&
    c.2.all (validLevel n D E c.1 c.2)

/-! ### Soundness -/

private theorem linked_iff {E : Edges} {b p : ℕ} :
    linked E b p = true ↔ (b, p) ∈ E ∨ (p, b) ∈ E := by
  simp [linked, List.any_eq_true, and_or_left, exists_or]

/-- A raw edge list can only lose edges when loops, repetitions and invalid pairs are ignored. -/
private theorem edge_bound (n : ℕ) (T : Edges) : (edgeGraph n T).edgeSet.ncard ≤ T.length := by
  let f : ℕ × ℕ → Sym2 ℕ := fun e => s(e.1, e.2)
  have h : Sym2.map Fin.val '' (edgeGraph n T).edgeSet ⊆ ↑(T.map f).toFinset := by
    rintro _ ⟨e, he, rfl⟩
    induction e using Sym2.ind with
    | _ u v =>
      change u ≠ v ∧ ((u.val, v.val) ∈ T ∨ (v.val, u.val) ∈ T) at he
      apply List.mem_toFinset.mpr
      rcases he.2 with h | h
      · exact List.mem_map.mpr ⟨_, h, rfl⟩
      · exact List.mem_map.mpr ⟨_, h, Sym2.eq_swap⟩
  have hb := Set.ncard_le_ncard h (Set.toFinite _)
  rw [Set.ncard_image_of_injective _ (Sym2.map.injective Fin.val_injective),
    Set.ncard_coe_finset] at hb
  simpa using hb.trans (List.toFinset_card_le _)

private theorem diameter_of_levels {n D : ℕ} {E T : Edges} {R : List Level}
    (hcov : ∀ a b : Fin n, ∃ d, (d, a.val, b.val) ∈ R)
    (hok : ∀ r ∈ R, validLevel n D E T R r = true) :
    (edgeGraph n E ⊔ edgeGraph n T).ediam ≤ (D : ℕ∞) := by
  let G := edgeGraph n E ⊔ edgeGraph n T
  simp only [validLevel, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not, not_lt, decide_eq_true_eq, List.any_eq_true, linked_iff] at hok
  have bound : ∀ d, ∀ a b : Fin n, (d, a.val, b.val) ∈ R → G.edist a b ≤ (d : ℕ∞) := by
    intro d
    induction d using Nat.strong_induction_on with
    | _ d ih =>
      intro a b hr
      by_cases hab : a = b
      · simp [hab]
      rcases (hok _ hr).2 with he | ⟨⟨k, a', p⟩, hp, ⟨ha, hk⟩, he⟩
      · exact (hab (Fin.ext he)).elim
      dsimp only at ha hk he
      subst a'
      let v : Fin n := ⟨p, (hok _ hp).1.1⟩
      have hv : G.edist v b ≤ 1 := by
        rw [SimpleGraph.edist_le_one_iff_adj_or_eq]
        by_cases h : v = b
        · exact Or.inr h
        left
        apply SimpleGraph.Adj.symm
        rcases he with hE | hT
        · exact Or.inl ⟨Ne.symm h, hE⟩
        · exact Or.inr ⟨Ne.symm h, hT⟩
      calc G.edist a b ≤ G.edist a v + G.edist v b := G.edist_triangle
        _ ≤ (k : ℕ∞) + 1 := add_le_add (ih k hk a v hp) hv
        _ ≤ d := by exact_mod_cast hk
  refine SimpleGraph.ediam_le_of_edist_le fun a b => ?_
  obtain ⟨d, hd⟩ := hcov a b
  exact (bound d a b hd).trans (Nat.cast_le.mpr (hok _ hd).1.2)

private theorem check_sound {i : BoundedDiameterAugmentationInstance} {c : Certificate}
    (h : check i c = true) : WellFormed i ∧ BoundedDiameterAugmentationFeasible i := by
  simp only [check, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, not_lt,
    decide_eq_true_eq, List.dedup_eq_self, List.all_eq_true, id_eq, List.mem_range] at h
  obtain ⟨⟨⟨⟨⟨hu, he⟩, hd⟩, ht⟩, hc⟩, hr⟩ := h
  refine ⟨⟨hu, he, hd⟩, edgeGraph i.1.length c.1, (edge_bound _ _).trans ht,
    diameter_of_levels ?_ hr⟩
  intro a b
  obtain ⟨⟨d, p⟩, hm, he⟩ := List.any_eq_true.mp (hc _ a.isLt _ b.isLt)
  have : p = (a.val, b.val) := of_decide_eq_true he
  exact ⟨d, this ▸ hm⟩

/-! ### Completeness and size -/

/-- Choose one orientation for each edge, without enumerating up to the binary budget. -/
private theorem list_of_graph {n : ℕ} (H : SimpleGraph (Fin n)) :
    ∃ T : Edges, T.length = H.edgeSet.ncard ∧ T.length ≤ n ^ 2 ∧
      (∀ e ∈ T, e.1 < n ∧ e.2 < n) ∧ ∀ u v, H.Adj u v → linked T u.val v.val = true := by
  classical
  let f : Sym2 (Fin n) → ℕ × ℕ := fun e => (e.out.1.val, e.out.2.val)
  refine ⟨H.edgeFinset.toList.map f, ?_, ?_, ?_, ?_⟩
  · rw [List.length_map, Finset.length_toList, SimpleGraph.edgeFinset_card,
      Set.fintypeCard_eq_ncard]
  · rw [List.length_map, Finset.length_toList]
    exact H.card_edgeFinset_le_card_choose_two.trans (by
      rw [Fintype.card_fin]; exact Nat.choose_le_pow _ _)
  · intro e he
    obtain ⟨p, -, rfl⟩ := List.mem_map.mp he
    exact ⟨p.out.1.isLt, p.out.2.isLt⟩
  · intro u v h
    have hm : f s(u, v) ∈ H.edgeFinset.toList.map f := List.mem_map.mpr
      ⟨_, Finset.mem_toList.mpr (SimpleGraph.mem_edgeFinset.mpr h), rfl⟩
    apply linked_iff.mpr
    dsimp only [f] at hm
    rcases Sym2.eq_iff.mp (Sym2.mk_fst_out_snd_out s(u, v)) with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · left; rwa [h₁, h₂] at hm
    · right; rwa [h₁, h₂] at hm

private theorem levels_of_diameter {n D : ℕ} {E T : Edges} {H : SimpleGraph (Fin n)}
    (hD : D < n) (hT : ∀ u v, H.Adj u v → linked T u.val v.val = true)
    (hd : (edgeGraph n E ⊔ H).ediam ≤ (D : ℕ∞)) :
    ∃ R : List Level, (∀ a b : Fin n, ∃ d, (d, a.val, b.val) ∈ R) ∧
      R.all (validLevel n D E T R) = true ∧ R.length = n ^ 2 ∧
      ∀ r ∈ R, r.1 < n ∧ r.2.1 < n ∧ r.2.2 < n := by
  let G := edgeGraph n E ⊔ H
  have : Nonempty (Fin n) := ⟨⟨D, hD⟩⟩
  have hc : G.Connected := G.connected_of_ediam_ne_top (ne_of_lt (hd.trans_lt (by simp)))
  have hb (a b : Fin n) : G.dist a b ≤ D := by
    simpa [SimpleGraph.dist] using ENat.toNat_le_toNat
      (SimpleGraph.ediam_le_iff.mp hd a b) (by simp)
  let R := (List.finRange n ×ˢ List.finRange n).map fun p =>
    (G.dist p.1 p.2, p.1.val, p.2.val)
  have hm (a b : Fin n) : (G.dist a b, a.val, b.val) ∈ R :=
    List.mem_map.mpr ⟨(a, b), by simp, rfl⟩
  refine ⟨R, fun a b => ⟨_, hm a b⟩, List.all_eq_true.mpr ?_,
    by simp [R, sq, List.length_product], ?_⟩
  · intro r hr
    obtain ⟨⟨a, b⟩, -, rfl⟩ := List.mem_map.mp hr
    simp only [validLevel, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
      decide_eq_false_iff_not, not_lt, decide_eq_true_eq, List.any_eq_true]
    refine ⟨⟨b.isLt, hb a b⟩, ?_⟩
    by_cases h : b = a
    · exact Or.inl (congrArg Fin.val h.symm)
    obtain ⟨p, hp, hlt⟩ := SimpleGraph.exists_parent hc h
    refine Or.inr ⟨_, hm a p, ⟨rfl, Nat.lt_of_succ_le hlt.le⟩, ?_⟩
    rcases hp with he | ht
    · exact Or.inl (linked_iff.mpr he.2)
    · exact Or.inr (hT _ _ ht)
  · intro r hr
    obtain ⟨⟨a, b⟩, -, rfl⟩ := List.mem_map.mp hr
    exact ⟨(hb a b).trans_lt hD, a.isLt, b.isLt⟩

private theorem certificate_size {n : ℕ} {T : Edges} {R : List Level}
    (ht : T.length ≤ n ^ 2) (hT : ∀ e ∈ T, e.1 < n ∧ e.2 < n)
    (hr : R.length = n ^ 2) (hR : ∀ r ∈ R, r.1 < n ∧ r.2.1 < n ∧ r.2.2 < n) :
    (bitEncode (T, R)).length ≤ 22 * (n + 1) ^ 3 := by
  have eT := length_bitEncode_list_le (l := T) (m := 3 * n + 1) fun e he => by
    obtain ⟨a, b⟩ := hT e he
    rw [BinaryNatEncoding.bitEncode_pair_nat_length]
    have := size_le_self e.1
    have := size_le_self e.2
    omega
  have eR := length_bitEncode_list_le (l := R) (m := 5 * n + 2) fun r h => by
    obtain ⟨a, b, c⟩ := hR r h
    rw [length_bitEncode_prod, BinaryNatEncoding.length_bitEncode,
      BinaryNatEncoding.bitEncode_pair_nat_length]
    have := size_le_self r.1
    have := size_le_self r.2.1
    have := size_le_self r.2.2
    omega
  rw [hr] at eR
  rw [length_bitEncode_prod]
  linarith only [eT.trans (Nat.mul_le_mul_right _ ht), eR, Nat.zero_le n, Nat.zero_le (n ^ 2)]

private theorem check_complete {i : BoundedDiameterAugmentationInstance}
    (hw : WellFormed i) (hf : BoundedDiameterAugmentationFeasible i) :
    ∃ c : Certificate, check i c = true ∧
      (bitEncode c).length ≤ 22 * ((bitEncode i).length + 1) ^ 3 := by
  obtain ⟨U, E, D, K⟩ := i
  obtain ⟨hu, he, hd, hdn, hk⟩ := hw
  obtain ⟨H, hK, hdiam⟩ := hf
  obtain ⟨T, ht, htl, htb, hlink⟩ := list_of_graph H
  obtain ⟨R, hcov, hr, hrl, hrb⟩ := levels_of_diameter (E := E) hdn hlink hdiam
  refine ⟨(T, R), ?_, ?_⟩
  · simp only [check, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, not_lt,
      decide_eq_true_eq, List.dedup_eq_self, List.all_eq_true, id_eq, List.mem_range] at hr ⊢
    refine ⟨⟨⟨⟨⟨hu, he⟩, hd, hdn, hk⟩, ht.trans_le hK⟩, ?_⟩, hr⟩
    intro a ha b hb
    obtain ⟨d, hm⟩ := hcov ⟨a, ha⟩ ⟨b, hb⟩
    exact List.any_eq_true.mpr ⟨_, hm, decide_eq_true rfl⟩
  · refine (certificate_size htl htb hrl hrb).trans ?_
    gcongr
    rw [length_bitEncode_prod]
    dsimp only
    have := length_le_length_bitEncode U
    omega

/-- **BOUNDED DIAMETER AUGMENTATION belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem boundedDiameterAugmentation_mem_NP :
    boundedDiameterAugmentationDec ∈ Cslib.Complexity.NP := by
  classical
  have hp := polyCanonical_prod polyCanonical_nat polyCanonical_nat
  have hp' := polyDecodable_prod polyDecodable_nat polyDecodable_nat
  refine mem_NP_of_polyRaw (P := fun i => WellFormed i ∧ BoundedDiameterAugmentationFeasible i)
    (V := fun z => check z.1 z.2)
    (polyCanonical_prod (polyCanonical_list polyCanonical_bool)
      (polyCanonical_prod (polyCanonical_list hp) hp))
    (polyDecodable_prod (polyDecodable_list polyDecodable_bool)
      (polyDecodable_prod (polyDecodable_list hp') hp'))
    (polyCanonical_prod (polyCanonical_list hp)
      (polyCanonical_list (polyCanonical_prod polyCanonical_nat hp)))
    (polyDecodable_prod (polyDecodable_list hp')
      (polyDecodable_list (polyDecodable_prod polyDecodable_nat hp')))
    ?_ ?_ (fun _ _ => check_sound) (Polynomial.C 22 * (Polynomial.X + 1) ^ 3) ?_
  · intro x
    cases hx : bitDecode (α := BoundedDiameterAugmentationInstance) x <;>
      simp [boundedDiameterAugmentationDec, hx]
  · unfold check validLevel linked id
    simp only [ne_eq, Bool.decide_and, decide_not]
    fun_prop
  · rintro i ⟨hw, hf⟩
    simpa using check_complete hw hf

end MetaMathlibExt.Complexity.NPComplete.BoundedDiameterAugmentation
