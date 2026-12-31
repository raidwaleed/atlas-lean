/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.ConnectedDominatingSetBipartiteDefs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import MathlibExt.Combinatorics.SimpleGraph.ConnectedParent
import Mathlib.Tactic.Linarith

/-!
# Connected dominating set on bipartite graphs belongs to NP

The certificate lists a colour for every vertex, in order, a root, and selected vertices with
ranks. Exactly one end of every edge must have colour zero. Each selected vertex other than the
root must have a neighbour of lower rank among the selected vertices. Distances to the root in the
induced graph supply such ranks. Repetitions are harmless: we charge for every row.

To check domination without looping up to a binary input `n`, the verifier compares `n` with the
length of the list of colours and loops over the positions of that list. This much space is
available on yes-instances: except possibly for the root, every vertex occurs in the input edge
list.
-/

namespace MetaMathlibExt.Complexity.NPComplete.ConnectedDominatingSetBipartite

open MetaMathlibExt ComplexityTheory BitstringEncoding
open ConnectedDominatingSet (ConnectedDominatingSetInstance ConnectedDominatingSetFeasible Graph)
open Cslib.Complexity.PolynomialEncoding FrameLoop

private abbrev Rows := List (ℕ × ℕ)

-- The colours of the vertices in order, the root and the ranked rows.
private abbrev Certificate := List ℕ × ℕ × Rows

private def Linked (E : Rows) (u v : ℕ) : Prop := (u, v) ∈ E ∨ (v, u) ∈ E

-- The verifier accepts when the edge list and the bound are well formed, the colours are proper and
-- as many as the vertices, and the ranked rows contain the root and satisfy the conditions above.
private def Check (i : ConnectedDominatingSetInstance) (c : Certificate) : Prop :=
  (ConnectedDominatingSet.WellFormed i ∧ 0 < i.2.2 ∧ i.2.2 ≤ i.1) ∧ c.1.length = i.1 ∧
    (∀ e ∈ i.2.1, c.1.getD e.1 0 = 0 ↔ c.1.getD e.2 0 ≠ 0) ∧
    c.2.2.length ≤ i.2.2 ∧ (∃ t ∈ c.2.2, t.1 = c.2.1) ∧
    (∀ v ∈ List.range c.1.length, ∃ t ∈ c.2.2, t.1 = v ∨ Linked i.2.1 t.1 v) ∧
    ∀ t ∈ c.2.2, t.1 < i.1 ∧ (t.1 = c.2.1 ∨ ∃ u ∈ c.2.2, u.2 < t.2 ∧ Linked i.2.1 t.1 u.1)

private instance instDecidableCheck (i : ConnectedDominatingSetInstance) (c : Certificate) :
    Decidable (Check i c) := by
  unfold Check ConnectedDominatingSet.WellFormed Linked
  infer_instance

private theorem linked_iff {n K : ℕ} {E : Rows} (hw : ConnectedDominatingSet.WellFormed (n, E, K))
    (u v : Fin n) : Linked E u v ↔ (Graph (n, E, K)).Adj u v :=
  ⟨fun h => ⟨by rintro rfl; exact h.elim (hw.2 _ · |>.2.2.1 rfl) (hw.2 _ · |>.2.2.1 rfl), h⟩,
    And.right⟩

private theorem sound {i : ConnectedDominatingSetInstance} {c : Certificate} (h : Check i c) :
    WellFormed i ∧ ConnectedDominatingSetFeasible i := by
  obtain ⟨n, E, K⟩ := i
  obtain ⟨C, r, R⟩ := c
  obtain ⟨⟨hw, hk⟩, hlen, hcol, hsize, ⟨t₀, ht₀, hr⟩, hcov, hdown⟩ := h
  dsimp only at hlen hcol hsize hr hcov hdown
  refine ⟨⟨hw, (SimpleGraph.Coloring.mk (fun v : Fin n => decide (C.getD v 0 = 0))
    fun {u v} h => ?_).colorable, hk⟩, ?_⟩
  · have := h.2.imp (hcol _) (hcol _)
    grind
  let S := Finset.univ.filter fun v : Fin n => v.val ∈ R.map Prod.fst
  have mem (v : Fin n) : v ∈ S ↔ ∃ t ∈ R, t.1 = v.val := by simp [S]
  have vertex (t) (ht : t ∈ R) : (⟨t.1, (hdown t ht).1⟩ : Fin n) ∈ S :=
    (mem _).mpr ⟨t, ht, rfl⟩
  refine ⟨S, ?_, ?_, ?_⟩
  · have hc : S.card ≤ (R.map Prod.fst).toFinset.card :=
      Finset.card_le_card_of_injOn Fin.val (fun _ hu =>
        List.mem_toFinset.mpr (Finset.mem_filter.mp hu).2) Fin.val_injective.injOn
    exact hc.trans ((List.toFinset_card_le _).trans (by simpa using hsize))
  · intro v
    obtain ⟨t, ht, heq | ha⟩ := hcov v (List.mem_range.mpr (hlen ▸ v.isLt))
    · exact Or.inl ((mem v).mpr ⟨t, ht, heq⟩)
    · exact Or.inr ⟨_, vertex t ht, (linked_iff hw _ _).mp ha⟩
  · let G := (Graph (n, E, K)).induce (↑S : Set (Fin n))
    let root : S := ⟨_, vertex t₀ ht₀⟩
    have reach (d : ℕ) (v : S) (hv : (v.val.val, d) ∈ R) : G.Reachable root v := by
      induction d using Nat.strong_induction_on generalizing v with
      | ind d ih =>
        rcases (hdown _ hv).2 with heq | ⟨u, hu, hlt, ha⟩
        · have eq : v = root := Subtype.ext (Fin.ext (heq.trans hr.symm))
          rw [eq]
        · let p : S := ⟨_, vertex u hu⟩
          have hadj : G.Adj v p := (linked_iff hw v.val p.val).mp ha
          exact (ih u.2 hlt p hu).trans hadj.symm.reachable
    refine (SimpleGraph.connected_iff_exists_forall_reachable G).mpr ⟨root, fun v => ?_⟩
    obtain ⟨t, ht, he⟩ := (mem v).mp v.property
    exact reach t.2 v (by rw [← he]; exact ht)

private theorem vertex_bound {n K : ℕ} {E : Rows} (hf : ConnectedDominatingSetFeasible (n, E, K)) :
    n ≤ 2 * E.length + 1 := by
  obtain ⟨S, -, hd, hc⟩ := hf
  obtain ⟨r⟩ := hc.nonempty
  let ends := r.val.val :: (E.map Prod.fst ++ E.map Prod.snd)
  have touch (v u : Fin n) (h : (Graph (n, E, K)).Adj v u) : v.val ∈ ends := by
    rcases h.2 with he | he
    · exact List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_map.mpr ⟨_, he, rfl⟩))
    · exact List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_map.mpr ⟨_, he, rfl⟩))
  have sub : Finset.range n ⊆ ends.toFinset := by
    intro i hi
    let v : Fin n := ⟨i, Finset.mem_range.mp hi⟩
    rw [List.mem_toFinset]
    rcases hd v with hv | ⟨u, -, hu⟩
    · by_cases he : (⟨v, hv⟩ : S) = r
      · exact List.mem_cons.mpr (Or.inl (congrArg (fun s : S => s.val.val) he))
      obtain ⟨p, hp, -⟩ := SimpleGraph.exists_parent hc he
      exact touch v p.val hp
    · exact touch v u hu.symm
  have h := (Finset.card_le_card sub).trans (List.toFinset_card_le _)
  simp only [Finset.card_range, ends, List.length_cons, List.length_append, List.length_map] at h
  omega

private theorem complete {i : ConnectedDominatingSetInstance} (hw : WellFormed i)
    (hf : ConnectedDominatingSetFeasible i) :
    ∃ c, Check i c ∧
      (bitEncode c).length ≤ 3 * (bitEncode i).length ^ 2 + 10 * (bitEncode i).length + 2 := by
  obtain ⟨n, E, K⟩ := i
  have hn := vertex_bound hf
  obtain ⟨hc, ⟨col⟩, hk⟩ := hw
  obtain ⟨S, hS, hdom, hconn⟩ := hf
  obtain ⟨r⟩ := hconn.nonempty
  let C := List.ofFn fun v => (col v).val
  let G := (Graph (n, E, K)).induce (↑S : Set (Fin n))
  let row (v : S) := (v.val.val, G.dist r v)
  let R := S.attach.toList.map row
  have entry (v : S) : row v ∈ R := List.mem_map.mpr
    ⟨v, Finset.mem_toList.mpr (S.mem_attach v), rfl⟩
  have lc : C.length = n := List.length_ofFn
  have lr : R.length = S.card := by simp [R]
  refine ⟨(C, r.val.val, R), ⟨⟨hc, hk⟩, lc, fun e he => ?_, lr.trans_le hS, ⟨_, entry r, rfl⟩,
    fun v hv => ?_, fun t ht => ?_⟩, ?_⟩
  · obtain ⟨h₁, h₂, -⟩ := hc.2 e he
    have hne := col.valid ((linked_iff hc ⟨e.1, h₁⟩ ⟨e.2, h₂⟩).mp (Or.inl he))
    have m₁ : C.getD e.1 0 = col ⟨e.1, h₁⟩ := by simp [C, h₁]
    have m₂ : C.getD e.2 0 = col ⟨e.2, h₂⟩ := by simp [C, h₂]
    dsimp only
    rw [m₁, m₂]
    omega
  · rcases hdom ⟨v, lc ▸ List.mem_range.mp hv⟩ with h | ⟨u, hu, ha⟩
    · exact ⟨_, entry ⟨_, h⟩, Or.inl rfl⟩
    · exact ⟨_, entry ⟨u, hu⟩, Or.inr ((linked_iff hc _ _).mpr ha)⟩
  · obtain ⟨u, -, rfl⟩ := List.mem_map.mp ht
    refine ⟨u.val.isLt, ?_⟩
    by_cases hu : u = r
    · exact Or.inl (by rw [hu])
    obtain ⟨p, hp, he⟩ := SimpleGraph.exists_parent hconn hu
    exact Or.inr ⟨_, entry p, Nat.lt_of_succ_le he.le, (linked_iff hc u.val p.val).mpr hp⟩
  · have hSn : S.card ≤ n := by simpa using S.card_le_univ
    have hE := PolyRaw.length_le_encode_list E
    have size {a : ℕ} (ha : a < n) : (bitEncode a).length ≤ n.size :=
      (BinaryNatEncoding.length_bitEncode a).trans_le (Nat.size_le_size ha.le)
    have hC := PolyRaw.length_encode_list_le C 1 fun a ha => by
      obtain ⟨v, rfl⟩ := List.mem_ofFn.mp ha
      exact (BinaryNatEncoding.length_bitEncode _).trans_le (Nat.size_le.mpr (col v).isLt)
    have hR := PolyRaw.length_encode_list_le R (3 * n.size + 1) fun t ht => by
      obtain ⟨u, -, rfl⟩ := List.mem_map.mp ht
      obtain ⟨p, hp, he⟩ := hconn.exists_path_of_dist r u
      have hp' : p.length < S.card := by simpa [Nat.card_eq_fintype_card] using hp.length_lt_natCard
      have h₁ := size u.val.isLt
      have h₂ := size (a := G.dist r u) (he.symm.trans_lt (hp'.trans_le hSn))
      rw [PolyRaw.length_encode_prod]
      dsimp only [row]
      omega
    have hr := size r.val.isLt
    rw [lc] at hC
    rw [lr] at hR
    generalize hx : (bitEncode (n, E, K)).length = x
    simp only [PolyRaw.length_encode_prod, BinaryNatEncoding.length_bitEncode] at hr hx ⊢
    have h := hR.trans (Nat.mul_le_mul (by omega : S.card ≤ x)
      (by omega : 2 * (3 * n.size + 1) + 1 ≤ 3 * x))
    linarith

attribute [local fun_prop] PolyRaw.le in
private theorem polyCheck : PolyRaw fun q : ConnectedDominatingSetInstance × Certificate =>
    decide (Check q.1 q.2) := by
  simp only [Check, ConnectedDominatingSet.WellFormed, Linked, ← List.dedup_eq_self, ne_eq,
    Bool.decide_and, Bool.decide_or, decide_not, Bool.decide_iff_dist, beq_eq_decide,
    List.decide_forall_mem, List.decide_exists_mem]
  fun_prop

/-- **CONNECTED DOMINATING SET on bipartite graphs belongs to NP.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem connectedDominatingSetBipartite_mem_NP :
    connectedDominatingSetBipartiteDec ∈ Cslib.Complexity.NP := by
  have cn := polyCanonical_nat
  have cr := polyCanonical_list (polyCanonical_prod cn cn)
  have dn := polyDecodable_nat
  have dr := polyDecodable_list (polyDecodable_prod dn dn)
  refine mem_NP_of_polyRaw (α := ConnectedDominatingSetInstance) (β := Certificate)
    (polyCanonical_prod cn (polyCanonical_prod cr cn))
    (polyDecodable_prod dn (polyDecodable_prod dr dn))
    (polyCanonical_prod (polyCanonical_list cn) (polyCanonical_prod cn cr))
    (polyDecodable_prod (polyDecodable_list dn) (polyDecodable_prod dn dr))
    (P := fun i => WellFormed i ∧ ConnectedDominatingSetFeasible i) (fun x => ?_) polyCheck
    (fun _ _ h => sound (of_decide_eq_true h)) (3 * Polynomial.X ^ 2 + 10 * Polynomial.X + 2)
    fun i h => ?_
  · cases h : bitDecode (α := ConnectedDominatingSetInstance) x <;>
      simp [connectedDominatingSetBipartiteDec, h]
  · simpa using complete h.1 h.2

end MetaMathlibExt.Complexity.NPComplete.ConnectedDominatingSetBipartite
