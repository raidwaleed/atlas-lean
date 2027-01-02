/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.FeedbackVertexSetEdgeDigraphDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLoops
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import Mathlib.Order.RelSeries

/-!
# FEEDBACK VERTEX SET on edge digraphs belongs to NP

Whether an arc list describes an edge digraph can be read off from the arcs, so the certificate
only concerns the deleted vertices. It lists one number for each vertex on an arc: zero for a
deleted vertex, and a topological rank for a remaining one. The verifier checks that the instance
is well formed, that at most `K` of these numbers are zero, and that they strictly increase along
every arc whose head has a nonzero number.

The vertex count is binary. The verifier never enumerates all vertices, and a yes-instance has an
accepted certificate with at most twice as many entries as there are arcs.
-/

namespace MetaMathlibExt.Complexity.NPComplete.FeedbackVertexSetEdgeDigraph

open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop

/-! ### Recognizing edge digraphs -/

-- The first condition completes three arcs `a → b`, `c → b`, `a → d` by `c → d`. The second one
-- forbids distinct vertices with a common predecessor and a common successor.
private def LineCondition (A : List (ℕ × ℕ)) : Prop :=
  ∀ e ∈ A, ∀ f ∈ A, ∀ g ∈ A, (¬(e.2 = f.2 ∧ e.1 = g.1) ∨ (f.1, g.2) ∈ A) ∧
    (¬(e.1 = f.1 ∧ e.2 = g.1 ∧ (f.2, g.2) ∈ A) ∨ e.2 = f.2)

/-- A list of arcs between numbers below `n` describes an edge digraph on `Fin n` exactly when it
satisfies `LineCondition`. -/
private theorem isEdgeDigraph_iff {n : ℕ} {A : List (ℕ × ℕ)} (hA : ∀ e ∈ A, e.1 < n ∧ e.2 < n) :
    IsEdgeDigraph n A ↔ LineCondition A := by
  constructor
  · rintro ⟨m, t, h, inj, adj⟩ ⟨a, b⟩ e ⟨c, b'⟩ f ⟨a', d⟩ g
    lift a to Fin n using (hA _ e).1
    lift b to Fin n using (hA _ e).2
    lift c to Fin n using (hA _ f).1
    lift b' to Fin n using (hA _ f).2
    lift a' to Fin n using (hA _ g).1
    lift d to Fin n using (hA _ g).2
    have := @inj b b'
    simp only [adj, Fin.val_inj, Prod.mk.injEq] at *
    grind
  · intro H
    classical
    -- The tail of `b` stands for `b` and the other successors of its predecessors. The head of `a`
    -- stands for the successors of `a`, or for `a` alone if there are none.
    let t (b : Fin n) : Set (Fin n) ⊕ Fin n :=
      .inl {d | d = b ∨ ∃ c : Fin n, (c.val, b.val) ∈ A ∧ (c.val, d.val) ∈ A}
    let h (a : Fin n) : Set (Fin n) ⊕ Fin n :=
      if ∃ d : Fin n, (a.val, d.val) ∈ A then .inl {d | (a.val, d.val) ∈ A} else .inr a
    obtain ⟨m, ⟨e⟩⟩ := Finite.exists_equiv_fin (Set (Fin n) ⊕ Fin n)
    refine ⟨m, e ∘ t, e ∘ h, fun a b hab => ?_, fun a b => ?_⟩
    · simp only [Function.comp_apply, Prod.mk.injEq, e.apply_eq_iff_eq, t, h] at hab
      obtain ⟨ht, hh⟩ := hab
      split_ifs at hh with h₁ h₂
      · obtain ⟨d, hd⟩ := h₁
        rcases (Set.ext_iff.mp (Sum.inl.inj ht) a).mp (.inl rfl) with rfl | ⟨c, hb, ha⟩
        · rfl
        · exact Fin.ext ((H _ ha _ hb _ hd).2.resolve_left (not_not.mpr
            ⟨rfl, rfl, (Set.ext_iff.mp (Sum.inl.inj hh) d).mp hd⟩))
      · exact Sum.inr.inj hh
    · simp only [Function.comp_apply, e.apply_eq_iff_eq, t, h]
      constructor
      · intro hab
        rw [ite_eq_left ⟨b, hab⟩]
        refine congrArg _ (Set.ext fun d => ⟨fun hd => .inr ⟨a, hab, hd⟩, ?_⟩)
        rintro (rfl | ⟨c, hc, hd⟩)
        · exact hab
        · exact (H _ hc _ hab _ hd).1.resolve_left (not_not.mpr ⟨rfl, rfl⟩)
      · intro he
        split_ifs at he
        exact (Set.ext_iff.mp (Sum.inl.inj he) b).mpr (.inl rfl)

/-! ### Topological ranks -/

/-- If `S` meets every closed directed walk of positive length, then some map on the natural numbers
with values at most `i.1` vanishes on no vertex outside `S`, and strictly increases along every arc
at whose head it is nonzero. -/
private theorem ranks {i : FeedbackVertexSetEdgeDigraphInstance} {S : Finset (Fin i.1)}
    (hit : ∀ (m : ℕ) (f : Fin (m + 2) → Fin i.1),
      SimpleGraph.IsDirectedCycle (Arc i) m f → ∃ j, f j ∈ S) :
    ∃ r : ℕ → ℕ, (∀ v, r v ≤ i.1) ∧ (∀ a : Fin i.1, r a = 0 → a ∈ S) ∧
      ∀ a b, Arc i a b → r b = 0 ∨ r a < r b := by
  classical
  let R : SetRel (Fin i.1) (Fin i.1) := {e | Arc i e.1 e.2 ∧ e.1 ∉ S ∧ e.2 ∉ S}
  let P (u : Fin i.1) (v : ℕ) := ∃ p : RelSeries R, p.head = u ∧ p.last = v ∧ p.last ∉ S
  have self (a : Fin i.1) (ha : a ∉ S) : P a a := ⟨RelSeries.singleton R a, rfl, rfl, ha⟩
  refine ⟨fun v => (Finset.univ.filter (P · v)).card, fun v => ?_, fun a ha => ?_,
    fun a b hab => ?_⟩
  · simpa using (Finset.univ.filter (P · v)).card_le_univ
  · by_contra hS
    simpa using (Finset.card_eq_zero.mp ha ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ a, self a hS⟩ :
      a ∈ (∅ : Finset (Fin i.1)))
  · by_cases hb : b ∈ S
    · left
      refine Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr ?_)
      rintro u - ⟨p, -, hl, hp⟩
      exact hp (Fin.ext hl ▸ hb)
    · right
      refine Finset.card_lt_card ⟨fun u hu => ?_, fun h => ?_⟩
      · obtain ⟨p, hu, hl, hp⟩ := (Finset.mem_filter.mp hu).2
        obtain rfl := Fin.ext hl
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, p.snoc b ⟨hab, hp, hb⟩, by simpa, by simp,
          by simpa⟩
      · obtain ⟨p, hu, hl, hp⟩ := (Finset.mem_filter.mp (h (Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, self b hb⟩))).2
        obtain rfl := Fin.ext hl
        let q := p.snoc b ⟨hab, hp, hb⟩
        obtain ⟨j, hj⟩ := hit p.length q
          ⟨(p.head_snoc b _).trans (hu.trans (p.last_snoc b _).symm), fun j => (q.step j).1⟩
        cases j using Fin.cases with
        | zero => exact (q.step (0 : Fin (p.length + 1))).2.1 hj
        | succ j => exact (q.step j).2.2 hj

/-! ### Certificates and solutions -/

private def ends (A : List (ℕ × ℕ)) : List ℕ := (A.map Prod.fst ++ A.map Prod.snd).dedup

-- The entry of the certificate `T` for the vertex `v`.
private def rank (A : List (ℕ × ℕ)) (T : List ℕ) (v : ℕ) : ℕ := T.getD ((ends A).idxOf v) 0

private def Check (i : FeedbackVertexSetEdgeDigraphInstance) (T : List ℕ) : Prop :=
  (i.2.1.Nodup ∧ ∀ e ∈ i.2.1, e.1 < i.1 ∧ e.2 < i.1 ∧ e.1 ≠ e.2) ∧ LineCondition i.2.1 ∧
    (0 < i.2.2 ∧ i.2.2 ≤ i.1) ∧
    ((ends i.2.1).filter fun v => rank i.2.1 T v = 0).length ≤ i.2.2 ∧
    ∀ e ∈ i.2.1, rank i.2.1 T e.2 = 0 ∨ rank i.2.1 T e.1 < rank i.2.1 T e.2

private theorem mem_ends {A : List (ℕ × ℕ)} {e : ℕ × ℕ} (he : e ∈ A) :
    e.1 ∈ ends A ∧ e.2 ∈ ends A := by
  simp only [ends, List.mem_dedup, List.mem_append]
  exact ⟨.inl (List.mem_map_of_mem he), .inr (List.mem_map_of_mem he)⟩

private theorem sound {i : FeedbackVertexSetEdgeDigraphInstance} {T : List ℕ} (h : Check i T) :
    WellFormed i ∧ FeedbackVertexSetEdgeDigraphFeasible i := by
  classical
  obtain ⟨hw, hA, hK, hD, hr⟩ := h
  let D := (ends i.2.1).filter fun v => rank i.2.1 T v = 0
  refine ⟨⟨hw, (isEdgeDigraph_iff fun e he => ⟨(hw.2 e he).1, (hw.2 e he).2.1⟩).mpr hA, hK⟩,
    Finset.univ.filter fun v => v.val ∈ D, ?_, fun m f cyc => ?_⟩
  · exact (Finset.card_le_card_of_injOn (t := D.toFinset) Fin.val (by simp [Set.MapsTo])
      Fin.val_injective.injOn).trans (D.toFinset_card_le.trans hD)
  · by_contra! miss
    have inc : StrictMono fun j => rank i.2.1 T (f j) := Fin.strictMono_iff_lt_succ.mpr fun j =>
      (hr _ (cyc.2 j)).resolve_left fun h => miss j.succ (by
        simpa [D] using ⟨(mem_ends (cyc.2 j)).2, h⟩)
    exact Fin.last_pos.ne (inc.injective (congrArg (fun v => rank i.2.1 T v.val) cyc.1))

private theorem complete {i : FeedbackVertexSetEdgeDigraphInstance} (hw : WellFormed i)
    (hf : FeedbackVertexSetEdgeDigraphFeasible i) :
    ∃ T, Check i T ∧ (bitEncode T).length ≤ (bitEncode i).length ^ 2 := by
  classical
  obtain ⟨hA, hE, hK⟩ := hw
  obtain ⟨S, hS, hit⟩ := hf
  obtain ⟨r, hn, h0, hr⟩ := ranks hit
  have hrank (v) (hv : v ∈ ends i.2.1) : rank i.2.1 ((ends i.2.1).map r) v = r v := by
    simp [rank, List.getElem?_idxOf hv]
  have hlt : ∀ e ∈ i.2.1, e.1 < i.1 ∧ e.2 < i.1 := fun e he => ⟨(hA.2 e he).1, (hA.2 e he).2.1⟩
  refine ⟨(ends i.2.1).map r, ⟨hA, (isEdgeDigraph_iff hlt).mp hE, hK, ?_, fun e he => ?_⟩, ?_⟩
  · have hd : (ends i.2.1).Nodup := List.nodup_dedup _
    rw [← List.toFinset_card_of_nodup (hd.filter _)]
    refine (Finset.card_le_card (t := S.image Fin.val) fun v hv => ?_).trans
      (Finset.card_image_le.trans hS)
    simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq] at hv
    have hv' : v < i.1 := by
      have := hv.1
      simp only [ends, List.mem_dedup, List.mem_append, List.mem_map] at this
      grind
    exact Finset.mem_image.mpr ⟨⟨v, hv'⟩, h0 _ (hrank v hv.1 ▸ hv.2), rfl⟩
  · rw [hrank _ (mem_ends he).1, hrank _ (mem_ends he).2]
    exact hr ⟨e.1, (hlt e he).1⟩ ⟨e.2, (hlt e he).2⟩ he
  · have h₁ := PolyRaw.length_encode_list_le ((ends i.2.1).map r) (bitEncode i.1).length
      fun x hx => by
        obtain ⟨v, -, rfl⟩ := List.mem_map.mp hx
        exact PolyRaw.length_encode_nat_mono (hn v)
    have h₂ := PolyRaw.length_le_encode_list i.2.1
    have h₃ : (ends i.2.1).length ≤ 2 * i.2.1.length :=
      (List.dedup_sublist _).length_le.trans (by simp; omega)
    have h₄ := PolyRaw.length_encode_prod i
    have h₅ := PolyRaw.length_encode_prod i.2
    rw [List.length_map] at h₁
    exact h₁.trans (sq (bitEncode i).length ▸ Nat.mul_le_mul (by omega) (by omega))

/-! ### Membership in NP -/

attribute [local fun_prop] PolyRaw.le in
open Classical in
private theorem polyCheck : PolyRaw fun q : FeedbackVertexSetEdgeDigraphInstance × List ℕ =>
    decide (Check q.1 q.2) := by
  simp only [Check, LineCondition, ends, rank, ← List.dedup_eq_self, ne_eq, Bool.decide_and,
    Bool.decide_or, decide_not, List.decide_forall_mem]
  fun_prop

/-- **FEEDBACK VERTEX SET on edge digraphs belongs to NP.** A yes-instance has a polynomially
bounded certificate checkable in polynomial time. -/
public theorem feedbackVertexSetEdgeDigraph_mem_NP :
    feedbackVertexSetEdgeDigraphDec ∈ Cslib.Complexity.NP := by
  classical
  have cn := polyCanonical_nat
  have dn := polyDecodable_nat
  refine mem_NP_of_polyRaw (α := FeedbackVertexSetEdgeDigraphInstance) (β := List ℕ)
    (polyCanonical_prod cn (polyCanonical_prod (polyCanonical_list (polyCanonical_prod cn cn)) cn))
    (polyDecodable_prod dn (polyDecodable_prod (polyDecodable_list (polyDecodable_prod dn dn)) dn))
    (polyCanonical_list cn) (polyDecodable_list dn)
    (P := fun i => WellFormed i ∧ FeedbackVertexSetEdgeDigraphFeasible i) (fun x => ?_) polyCheck
    (fun _ _ h => sound (of_decide_eq_true h)) (Polynomial.X ^ 2) fun i h => ?_
  · cases h : bitDecode (α := FeedbackVertexSetEdgeDigraphInstance) x <;>
      simp [feedbackVertexSetEdgeDigraphDec, h]
  · simpa using complete h.1 h.2

end MetaMathlibExt.Complexity.NPComplete.FeedbackVertexSetEdgeDigraph
