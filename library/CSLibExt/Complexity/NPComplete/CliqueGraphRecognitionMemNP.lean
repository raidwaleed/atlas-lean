/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.CliqueGraphRecognitionDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import Mathlib.Order.Preorder.Finite

/-!
# Clique graph recognition belongs to NP

For each listed edge, choose a point shared by the two corresponding maximal cliques.
Record the vertices whose cliques contain that point. These rows cover the edges, and
any pairwise intersecting collection of rows has a common vertex. We check the latter
property by testing triples of vertices, not by enumerating subfamilies. In the reverse
direction adjoining singleton rows makes the stars of distinct vertices incomparable.

The certificate is the list of rows. The vertex count is binary, so the triples range only
over the endpoints of the listed edges and one default vertex; in particular, isolated
vertices need not be enumerated.
-/

namespace MetaMathlibExt.Complexity.NPComplete.CliqueGraphRecognition

open MetaMathlibExt BitstringEncoding Cslib.Complexity.PolynomialEncoding FrameLoop

private def two (p q r : Prop) : Prop := (p ∧ q) ∨ (p ∧ r) ∨ (q ∧ r)

private def triples (D : List ℕ) (rows : List (List ℕ)) : Prop :=
  ∀ a ∈ D, ∀ b ∈ D, ∀ c ∈ D, ∃ d ∈ D, ∀ r ∈ rows, two (a ∈ r) (b ∈ r) (c ∈ r) → d ∈ r

-- The default vertex `0` and the endpoints of the listed edges.
private def ends (i : CliqueGraphRecognitionInstance) : List ℕ :=
  0 :: (i.2.map Prod.fst ++ i.2.map Prod.snd)

-- A row contains the first endpoint of a listed edge, and its entries are pairwise equal or joined
-- by a listed edge.
private def isRow (i : CliqueGraphRecognitionInstance) (r : List ℕ) : Prop :=
  (∃ e ∈ i.2, e.1 ∈ r) ∧ ∀ a ∈ r, ∀ b ∈ r, a = b ∨ (a, b) ∈ i.2 ∨ (b, a) ∈ i.2

private def valid (i : CliqueGraphRecognitionInstance) (w : List (List ℕ)) : Prop :=
  0 < i.1 ∧ (∀ r ∈ w, isRow i r) ∧ (∀ e ∈ i.2, ∃ r ∈ w, e.1 ∈ r ∧ e.2 ∈ r) ∧ triples (ends i) w

private theorem mem_ends {i : CliqueGraphRecognitionInstance} {r : List ℕ} (h : isRow i r) {a : ℕ}
    (ha : a ∈ r) : a ∈ ends i := by
  obtain ⟨⟨e, he, hr⟩, hc⟩ := h
  have := hc a ha _ hr
  grind [ends]

private theorem clique_iff {V : Type} {H : SimpleGraph V}
    {s t : {s : Set V // Maximal H.IsClique s}} :
    (cliqueGraph H).Adj s t ↔ s ≠ t ∧ ∃ x, x ∈ s.val ∧ x ∈ t.val := by
  rw [cliqueGraph, SimpleGraph.fromRel_adj, Set.inter_comm t.val, or_self]
  rfl

-- Let `G` have a vertex. Suppose that two distinct vertices are adjacent exactly when some set in
-- the list `L` contains both, that `L` consists of nonempty sets and contains every singleton, and
-- that for any three vertices some vertex lies in every set in `L` that contains two of them. Then
-- `G` is isomorphic to the clique graph of a finite graph: the intersection graph of the entries of
-- `L`. The singletons ensure that a clique containing the star of a vertex cannot be centred on any
-- other vertex.
private theorem root {V : Type} [Nonempty V] {G : SimpleGraph V} (L : List (Set V))
    (hadj : ∀ a b, G.Adj a b ↔ a ≠ b ∧ ∃ r ∈ L, a ∈ r ∧ b ∈ r) (hne : ∀ r ∈ L, r.Nonempty)
    (single : ∀ v, {v} ∈ L)
    (htwo : ∀ a b c, ∃ d, ∀ r ∈ L, two (a ∈ r) (b ∈ r) (c ∈ r) → d ∈ r) :
    ∃ m, ∃ H : SimpleGraph (Fin m), Nonempty (G ≃g cliqueGraph H) := by
  let H := SimpleGraph.fromRel fun j k : Fin L.length => ∃ a, a ∈ L[j] ∧ a ∈ L[k]
  let star (v : V) : Set (Fin L.length) := {j | v ∈ L[j]}
  have inter {s : Set (Fin L.length)} (hs : H.IsClique s) {j k : Fin L.length} (hj : j ∈ s)
      (hk : k ∈ s) : ∃ a, a ∈ L[j] ∧ a ∈ L[k] := by
    rcases eq_or_ne j k with rfl | he
    · exact (hne _ (List.getElem_mem j.isLt)).imp fun _ h => ⟨h, h⟩
    · simpa [and_comm] using ((SimpleGraph.fromRel_adj _ _ _).1 (hs hj hk he)).2
  -- A smallest clique without a common point has three distinct members. Dropping any one of them
  -- leaves a common point, and every member of the clique contains two of these three points.
  have centre (s : Set (Fin L.length)) (hs : H.IsClique s) : ∃ v, s ⊆ star v := by
    induction s using WellFoundedLT.induction with | ind s ih =>
    by_contra! h
    simp only [Set.not_subset] at h
    have drop {x : Fin L.length} (hx : x ∈ s) : ∃ a, ∀ k ∈ s, k ≠ x → a ∈ L[k] := by
      obtain ⟨a, ha⟩ := ih (s \ {x}) (Set.sdiff_singleton_ssubset.2 hx) (hs.subset Set.sdiff_subset)
      exact ⟨a, fun k hk hkx => ha ⟨hk, hkx⟩⟩
    obtain ⟨x, hx, -⟩ := h (Classical.arbitrary V)
    obtain ⟨a, ha, -⟩ := inter hs hx hx
    obtain ⟨y, hy, hya⟩ := h a
    obtain ⟨b, hbx, hby⟩ := inter hs hx hy
    obtain ⟨z, hz, hzb⟩ := h b
    obtain ⟨a', ha'⟩ := drop hx
    obtain ⟨b', hb'⟩ := drop hy
    obtain ⟨c', hc'⟩ := drop hz
    obtain ⟨d, hd⟩ := htwo a' b' c'
    obtain ⟨j, hj, hjd⟩ := h d
    exact hjd (hd _ (List.getElem_mem j.isLt) (by grind [two]))
  have sc (v : V) : H.IsClique (star v) := fun _ hj _ hk hne =>
    (SimpleGraph.fromRel_adj _ _ _).2 ⟨hne, .inl ⟨v, hj, hk⟩⟩
  have sep {u v : V} (h : star u ⊆ star v) : u = v := by
    obtain ⟨j, hj, he⟩ := List.mem_iff_getElem.1 (single u)
    have : v ∈ L[j] := h (a := ⟨j, hj⟩) (by simp [star, he])
    simpa [he, eq_comm] using this
  have sm (v : V) : Maximal H.IsClique (star v) := by
    refine ⟨sc v, fun t ht hsub => ?_⟩
    obtain ⟨u, hu⟩ := centre t ht
    rwa [sep (hsub.trans hu)]
  let f (v : V) : {s // Maximal H.IsClique s} := ⟨star v, sm v⟩
  have inj : Function.Injective f := fun _ _ he => sep (congrArg Subtype.val he).le
  refine ⟨_, H, ⟨⟨Equiv.ofBijective f ⟨inj, ?_⟩, fun {u v} => ?_⟩⟩⟩
  · rintro ⟨s, hs⟩
    obtain ⟨v, hv⟩ := centre s hs.1
    exact ⟨v, Subtype.ext (hs.eq_of_subset (sc v) hv).symm⟩
  · refine clique_iff.trans ((and_congr inj.ne_iff ?_).trans (hadj u v).symm)
    simp [List.exists_mem_iff_getElem, Fin.exists_iff, f, star]

private theorem sound {i : CliqueGraphRecognitionInstance} {w : List (List ℕ)} (hw : WellFormed i)
    (h : valid i w) : CliqueGraphRecognitionFeasible i := by
  obtain ⟨hn, hrow, hcover, ht⟩ := h
  have : Nonempty (Fin i.1) := ⟨⟨0, hn⟩⟩
  have lt {a : ℕ} (ha : a ∈ ends i) : a < i.1 := by grind [ends, WellFormed]
  have sub {r : List ℕ} (hr : r ∈ w) {a : ℕ} : a ∈ r → a ∈ ends i := mem_ends (hrow r hr)
  refine root (w.map (fun r => {v | v.val ∈ r}) ++ (List.finRange i.1).map ({·}))
    (fun u v => and_congr_right fun huv => ?_) ?_ (by simp) fun a b c => ?_
  · simp only [List.mem_append, List.mem_map, List.mem_finRange, true_and, or_and_right, exists_or,
      exists_exists_and_eq_and, exists_exists_eq_and, Set.mem_ofPred_eq, Set.mem_singleton_iff]
    grind [isRow]
  · refine List.forall_mem_append.2 ⟨List.forall_mem_map.2 fun r hr => ?_, by simp⟩
    obtain ⟨e, he, h⟩ := (hrow r hr).1
    exact ⟨⟨e.1, (hw.2 e he).1⟩, h⟩
  -- `valid` covers three distinct vertices in `ends i`. Otherwise one of the three will do.
  · simp only [List.forall_mem_append, List.forall_mem_map, Set.mem_ofPred_eq, List.mem_finRange,
      Set.mem_singleton_iff, forall_const]
    by_cases h : a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ a.val ∈ ends i ∧ b.val ∈ ends i ∧ c.val ∈ ends i
    · obtain ⟨d, hd, h'⟩ := ht a h.2.2.2.1 b h.2.2.2.2.1 c h.2.2.2.2.2
      exact ⟨⟨d, lt hd⟩, h', by grind [two]⟩
    · exact ⟨if a = b ∨ a = c then a else if b = c ∨ a.val ∉ ends i then b else a,
        by grind [two], by grind [two]⟩

-- One point per edge suffices. Even if a maximal clique containing all points
-- selected by a triple is isolated, we only need its label when it contains a
-- selected point, in which case it is not isolated.
-- The certificate built here has one row for each listed edge, and each row has at most one entry
-- more than twice the number of listed edges. So its encoded length is at most
-- `4 * s ^ 3 + 2 * s ^ 2 + s`, where `s` is the encoded length of the instance.
private theorem complete {i : CliqueGraphRecognitionInstance} (hw : WellFormed i)
    (hf : CliqueGraphRecognitionFeasible i) :
    ∃ w, valid i w ∧ w.length = i.2.length ∧
      ∀ r ∈ w, r.length ≤ 2 * i.2.length + 1 ∧ ∀ a ∈ r, a < i.1 := by
  classical
  obtain ⟨m, H, ⟨f⟩⟩ := hf
  obtain ⟨s, _, hs⟩ := Finite.exists_le_maximal (SimpleGraph.isClique_empty (G := H))
  let row (x : Fin m) : List ℕ := ((List.finRange i.1).filter fun v => x ∈ (f v).val).map Fin.val
  have mem {x : Fin m} {a : ℕ} : a ∈ row x ↔ ∃ v : Fin i.1, x ∈ (f v).val ∧ v.val = a := by
    simp [row]
  have points (e : ℕ × ℕ) (he : e ∈ i.2) : ∃ x, e.1 ∈ row x ∧ e.2 ∈ row x := by
    obtain ⟨h₁, h₂, hne, -⟩ := hw.2 e he
    have adj : (Graph i).Adj ⟨e.1, h₁⟩ ⟨e.2, h₂⟩ := ⟨by simpa using hne, .inl he⟩
    obtain ⟨-, x, hx⟩ := clique_iff.1 (f.map_rel_iff.2 adj)
    exact ⟨x, mem.2 ⟨_, hx.1, rfl⟩, mem.2 ⟨_, hx.2, rfl⟩⟩
  choose p hp using points
  have hrow (e : ℕ × ℕ) (he : e ∈ i.2) : isRow i (row (p e he)) := by
    refine ⟨⟨e, he, (hp e he).1⟩, fun a ha b hb => or_iff_not_imp_left.2 fun hne => ?_⟩
    obtain ⟨u, hu, rfl⟩ := mem.1 ha
    obtain ⟨v, hv, rfl⟩ := mem.1 hb
    exact (f.map_rel_iff.1 (clique_iff.2 ⟨f.injective.ne (hne ∘ congrArg Fin.val), _, hu, hv⟩)).2
  refine ⟨i.2.attach.map fun e => row (p e.1 e.2), ⟨(f.symm ⟨s, hs⟩).pos, ?_, fun e he => ?_, ?_⟩,
    by simp, ?_⟩
  · exact List.forall_mem_map.2 fun e _ => hrow _ e.2
  · exact ⟨_, List.mem_map_of_mem (List.mem_attach _ ⟨e, he⟩), hp e he⟩
  · intro a _ b _ c _
    have hS : H.IsClique {x | two (a ∈ row x) (b ∈ row x) (c ∈ row x)} := by
      intro x hx y hy hne
      obtain ⟨z, hz, hz'⟩ : ∃ z, z ∈ row x ∧ z ∈ row y := by
        grind [two]
      obtain ⟨u, hu, rfl⟩ := mem.1 hz
      obtain ⟨v, hv, he⟩ := mem.1 hz'
      exact (f u).property.1 hu (Fin.ext he ▸ hv) hne
    obtain ⟨t, hst, hmax⟩ := Finite.exists_le_maximal hS
    obtain ⟨d, hd⟩ := f.surjective ⟨t, hmax⟩
    have key (x : Fin m) (h : two (a ∈ row x) (b ∈ row x) (c ∈ row x)) : d.val ∈ row x :=
      mem.2 ⟨d, by rw [hd]; exact hst h, rfl⟩
    refine ⟨if d.val ∈ ends i then d.val else 0, by split <;> simp_all [ends],
      List.forall_mem_map.2 fun e _ h => ?_⟩
    rw [ite_eq_left (mem_ends (hrow _ e.2) (key _ h))]
    exact key _ h
  · refine List.forall_mem_map.2 fun e _ => ⟨?_, fun a ha => ?_⟩
    · refine ((((List.nodup_finRange _).filter _).map Fin.val_injective).length_le_of_subset
        fun a ha => mem_ends (hrow _ e.2) ha).trans ?_
      simp [ends, two_mul]
    · obtain ⟨v, -, rfl⟩ := mem.1 ha
      exact v.isLt

open Classical in
private theorem polyRaw_valid : PolyRaw fun z : CliqueGraphRecognitionInstance × List (List ℕ) =>
    decide (WellFormed z.1 ∧ valid z.1 z.2) := by
  simp only [WellFormed, valid, isRow, triples, two, ends, ne_eq, ← List.dedup_eq_self,
    List.decide_forall_mem, List.decide_exists_mem, Bool.decide_and, Bool.decide_or, decide_not]
  -- Rewrite the implication only after converting the bounded quantifiers.
  simp only [Decidable.imp_iff_not_or, Bool.decide_and, Bool.decide_or, decide_not]
  fun_prop

/-- **CLIQUE GRAPH (clique graph recognition) belongs to NP.** A yes-instance has a polynomially
bounded certificate checkable in polynomial time. -/
public theorem cliqueGraphRecognition_mem_NP :
    cliqueGraphRecognitionDec ∈ Cslib.Complexity.NP := by
  classical
  have cn := polyCanonical_nat
  have dn := polyDecodable_nat
  refine mem_NP_of_polyRaw
    (polyCanonical_prod cn (polyCanonical_list (polyCanonical_prod cn cn)))
    (polyDecodable_prod dn (polyDecodable_list (polyDecodable_prod dn dn)))
    (polyCanonical_list (polyCanonical_list cn)) (polyDecodable_list (polyDecodable_list dn))
    (P := fun i => WellFormed i ∧ CliqueGraphRecognitionFeasible i) (fun x => ?_) polyRaw_valid
    (fun _ _ h => (of_decide_eq_true h).imp_right (sound (of_decide_eq_true h).1))
    (.X * (2 * ((2 * .X + 1) * .X) + 1)) (fun i ⟨hw, hf⟩ => ?_)
  · unfold cliqueGraphRecognitionDec
    cases bitDecode (α := CliqueGraphRecognitionInstance) x <;> simp
  · obtain ⟨w, h, hl, hr⟩ := complete hw hf
    refine ⟨w, decide_eq_true ⟨hw, h⟩, ?_⟩
    have hi := PolyRaw.length_encode_prod i
    have hE := PolyRaw.length_le_encode_list i.2
    refine (PolyRaw.length_encode_list_le w _ fun r hr' => (PolyRaw.length_encode_list_le r _
      fun a ha => PolyRaw.length_encode_nat_mono ((hr r hr').2 a ha).le).trans
        (Nat.mul_le_mul_right _ (hr r hr').1)).trans ?_
    simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one,
      Polynomial.eval_ofNat, hl]
    gcongr <;> omega

end MetaMathlibExt.Complexity.NPComplete.CliqueGraphRecognition
