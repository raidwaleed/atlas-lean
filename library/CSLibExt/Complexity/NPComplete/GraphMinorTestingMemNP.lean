/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.GraphMinorTestingDefs
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import MathlibExt.Combinatorics.Graph.MinorBranchSets
import MathlibExt.Combinatorics.SimpleGraph.ConnectedParent
import Mathlib.Logic.Equiv.Fintype

/-!
# GRAPH MINOR TESTING belongs to NP

The vertex counts `n` and `k` are binary. Even listing all the isolated vertices can take
exponential space. We certify a branch-set model by listing only host vertices incident to an
edge, and only those used by the model. A row `(v, t, i, d)` gives the vertex, its slot in a
permutation of the host vertices, its branch and its depth. The first `k` slots hold the roots,
one per pattern vertex. Each remaining listed vertex has an adjacent vertex of smaller depth in
the same branch. The partial permutation extends to a permutation, so even branches not mentioned
in the table get distinct roots, without the verifier enumerating them.

The verifier checks on decoded values that the instance is well formed, that different rows have
different vertices and different slots, that each row holds a root or has a row of smaller depth
for an adjacent vertex of its branch, and that each pattern edge has a host edge between listed
vertices of its two branches. Its quantifiers range over lists, and numbers are only compared.
-/

namespace MetaMathlibExt.Complexity.NPComplete.GraphMinorTesting

open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop
open Cslib.Complexity.Karp (edgeGraph)
open Cslib.Complexity

private abbrev Pairs := List (ℕ × ℕ)
private abbrev Row := ℕ × ℕ × ℕ × ℕ

private def Linked (E : Pairs) (x y : ℕ) : Prop :=
  x ≠ y ∧ ((x, y) ∈ E ∨ (y, x) ∈ E)

private theorem linked_iff {n : ℕ} {E : Pairs} {x y : Fin n} :
    Linked E x.val y.val ↔ (edgeGraph n E).Adj x y := by
  simp [Linked, edgeGraph, Fin.ext_iff]

private def Table (n : ℕ) (E : Pairs) (k : ℕ) (F : Pairs) (C : List Row) : Prop :=
  k ≤ n ∧
  (∀ r ∈ C, r.1 < n ∧ r.2.1 < n ∧ r.2.2.1 < k ∧
    (r.2.1 = r.2.2.1 ∨ (k ≤ r.2.1 ∧ ∃ s ∈ C, s.2.2.1 = r.2.2.1 ∧
      s.2.2.2 < r.2.2.2 ∧ Linked E r.1 s.1))) ∧
  (∀ r ∈ C, ∀ s ∈ C, r = s ∨ (r.1 ≠ s.1 ∧ r.2.1 ≠ s.2.1)) ∧
  ∀ e ∈ F, ∃ r ∈ C, ∃ s ∈ C, r.2.2.1 = e.1 ∧ s.2.2.1 = e.2 ∧ Linked E r.1 s.1

/-! ### Recovering a model from a sparse table -/

private theorem table_sound {n k : ℕ} {E F : Pairs} {C : List Row} (h : Table n E k F C) :
    GraphMinorTestingFeasible (n, E, k, F) := by
  obtain ⟨hkn, hrow, hpair, hedge⟩ := h
  let R := {r // r ∈ C}
  let v (r : R) : Fin n := ⟨r.val.1, (hrow _ r.2).1⟩
  let slot (r : R) : Fin n := ⟨r.val.2.1, (hrow _ r.2).2.1⟩
  have vinj : Function.Injective v := fun r s he => Subtype.ext <|
    (hpair _ r.2 _ s.2).resolve_right fun h => h.1 (congrArg Fin.val he)
  have tinj : Function.Injective slot := fun r s he => Subtype.ext <|
    (hpair _ r.2 _ s.2).resolve_right fun h => h.2 (congrArg Fin.val he)
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair slot v tinj vinj
  let root (i : Fin k) := σ (i.castLE hkn)
  -- A listed vertex gets the branch in its row, and an unlisted one gets its slot.
  let label := Function.extend v (fun r => r.val.2.2.1) fun x => (σ.symm x).val
  have hl (r : R) : label (v r) = r.val.2.2.1 := vinj.extend_apply _ _ r
  let B (i : Fin k) : Set (Fin n) := {x | label x = i.val}
  have hroot (i : Fin k) : root i ∈ B i := by
    change label (root i) = i.val
    by_cases h : ∃ r, v r = root i
    · obtain ⟨r, hr⟩ := h
      have hs : r.val.2.1 = i.val := congrArg Fin.val (σ.injective ((hσ r).trans hr))
      rw [← hr, hl]
      rcases (hrow _ r.2).2.2.2 with h | ⟨h, -⟩ <;> omega
    · exact (Function.extend_apply' _ _ _ h).trans (by simp [root])
  refine (isMinor_iff_exists_branchSetModel _ _).mpr ⟨B, fun (i : Fin k) => ?_,
    fun (i j : Fin k) hij => Set.disjoint_left.mpr fun x hx hy =>
      hij (Fin.ext (hx.symm.trans hy)), ?_⟩
  · let G := (edgeGraph n E).induce (B i)
    have reach (r : R) (hi : v r ∈ B i) : G.Reachable ⟨root i, hroot i⟩ ⟨v r, hi⟩ := by
      have hi' : r.val.2.2.1 = i.val := (hl r).symm.trans hi
      induction hd : r.val.2.2.2 using Nat.strong_induction_on generalizing r with
      | _ d ih =>
        rcases (hrow _ r.2).2.2.2 with he | ⟨-, s, hs, hb, hlt, hadj⟩
        · have hv : v r = root i := (hσ r).symm.trans (congrArg σ (Fin.ext (he.trans hi')))
          simp only [hv, SimpleGraph.Reachable.refl]
        · have hi := hb.trans hi'
          exact (ih _ (hd ▸ hlt) ⟨s, hs⟩ ((hl _).trans hi) hi rfl).trans
            (SimpleGraph.induce_adj.mpr (linked_iff.mp hadj).symm).reachable
    refine (SimpleGraph.connected_iff_exists_forall_reachable _).mpr
      ⟨⟨root i, hroot i⟩, fun ⟨x, hx⟩ => ?_⟩
    by_cases h : ∃ r, v r = x
    · obtain ⟨r, rfl⟩ := h
      exact reach r hx
    · have hx' : x = root i := σ.symm_apply_eq.mp
        (Fin.ext ((Function.extend_apply' _ _ _ h).symm.trans hx))
      simp only [hx', SimpleGraph.Reachable.refl]
  · have lift (i j : Fin k) (he : (i.val, j.val) ∈ F) :
        ∃ x ∈ B i, ∃ y ∈ B j, (edgeGraph n E).Adj x y := by
      obtain ⟨r, hr, s, hs, hi, hj, ha⟩ := hedge _ he
      exact ⟨v ⟨r, hr⟩, (hl _).trans hi, v ⟨s, hs⟩, (hl _).trans hj, linked_iff.mp ha⟩
    intro (i : Fin k) (j : Fin k) hij
    rcases (linked_iff.mpr hij).2 with h | h
    · exact lift i j h
    · obtain ⟨y, hy, x, hx, ha⟩ := lift j i h
      exact ⟨x, hx, y, hy, ha.symm⟩

/-! ### Listing only incident vertices -/

private theorem table_complete {n k : ℕ} {E F : Pairs} (hw : WellFormed (n, E, k, F))
    (hf : GraphMinorTestingFeasible (n, E, k, F)) :
    ∃ C, Table n E k F C ∧ C.length ≤ 2 * E.length ∧ ∀ r ∈ C, r.2.2.2 < n := by
  classical
  obtain ⟨B, h⟩ := (isMinor_iff_exists_branchSetModel _ _).mp hf
  change Fin k → Set (Fin n) at B
  let G := edgeGraph n E
  have conn (i : Fin k) : (G.induce (B i)).Connected := h.connected i
  let root (i : Fin k) : B i := Classical.choice (conn i).nonempty
  let D := Σ i : Fin k, ↥(B i)
  let v (a : D) : Fin n := a.2.val
  have vinj : Function.Injective v := by
    rintro ⟨i, x⟩ ⟨j, y⟩ (he : x.val = y.val)
    obtain rfl : i = j := by_contra fun hn =>
      Set.disjoint_left.mp (h.disjoint hn) x.property (he.symm ▸ y.property)
    rw [Subtype.ext he]
  let roots (i : Fin k) : Fin n := (root i).val
  have rinj : Function.Injective roots := fun i j he =>
    congrArg (fun a : D => a.1) (vinj (a₁ := ⟨i, root i⟩) (a₂ := ⟨j, root j⟩) he)
  have hkn : k ≤ n := by simpa using Fintype.card_le_of_injective roots rinj
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair roots (Fin.castLE hkn) rinj
    (Fin.castLE_injective hkn)
  let row (a : D) : Row :=
    ((v a).val, (σ (v a)).val, a.1.val, (G.induce (B a.1)).dist (root a.1) a.2)
  let L := (E.map Prod.fst ++ E.map Prod.snd).filterMap (Function.partialInv fun a => (v a).val)
  have listed (a : D) {y} (ha : G.Adj (v a) y) : row a ∈ L.map row := by
    refine List.mem_map_of_mem (List.mem_filterMap.mpr ⟨(v a).val, List.mem_append.mpr ?_,
      Function.partialInv_left (Fin.val_injective.comp vinj) a⟩)
    exact (linked_iff.mpr ha).2.imp (List.mem_map_of_mem (f := Prod.fst))
      (List.mem_map_of_mem (f := Prod.snd))
  refine ⟨L.map row, ⟨hkn, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro r hr
    obtain ⟨⟨i, x⟩, -, rfl⟩ := List.mem_map.mp hr
    refine ⟨x.val.isLt, (σ x.val).isLt, i.isLt, ?_⟩
    by_cases hx : x = root i
    · left
      subst x
      exact congrArg Fin.val (hσ i)
    right
    obtain ⟨p, ha, hd⟩ := SimpleGraph.exists_parent (conn i) hx
    refine ⟨?_, row ⟨i, p⟩, listed ⟨i, p⟩ (SimpleGraph.induce_adj.mp ha.symm), rfl,
      Nat.lt_of_succ_le hd.le, linked_iff.mpr (SimpleGraph.induce_adj.mp ha)⟩
    change k ≤ (σ x.val).val
    by_contra! hlt
    let j : Fin k := ⟨_, hlt⟩
    have he : roots j = x.val := σ.injective ((hσ j).trans (Fin.ext rfl))
    have he' : (⟨j, root j⟩ : D) = ⟨i, x⟩ := vinj he
    have hji : j = i := congrArg (fun a : D => a.1) he'
    exact hx (Subtype.ext (he.symm.trans (congrArg roots hji)))
  · intro r hr s hs
    obtain ⟨a, -, rfl⟩ := List.mem_map.mp hr
    obtain ⟨b, -, rfl⟩ := List.mem_map.mp hs
    rcases eq_or_ne a b with rfl | hab
    · exact .inl rfl
    · exact .inr ⟨fun he => hab (vinj (Fin.ext he)),
        fun he => hab (vinj (σ.injective (Fin.ext he)))⟩
  · intro e he
    obtain ⟨hu, hv, hne, -⟩ := hw.2.2 e he
    have hij : (edgeGraph k F).Adj ⟨e.1, hu⟩ ⟨e.2, hv⟩ := linked_iff.mp ⟨hne, .inl he⟩
    obtain ⟨x, hx, y, hy, ha⟩ := h.edge hij
    let a : D := ⟨⟨e.1, hu⟩, x, hx⟩
    let b : D := ⟨⟨e.2, hv⟩, y, hy⟩
    exact ⟨row a, listed a ha, row b, listed b ha.symm, rfl, rfl, linked_iff.mpr ha⟩
  · rw [List.length_map]
    exact (List.length_filterMap_le _ _).trans (by simp [two_mul])
  · intro r hr
    obtain ⟨⟨i, x⟩, -, rfl⟩ := List.mem_map.mp hr
    obtain ⟨p, hp, hd⟩ := ((conn i).preconnected (root i) x).exists_path_of_dist
    have hc : Fintype.card (B i) ≤ n := by
      simpa using Fintype.card_le_of_injective (fun z : B i => z.val) Subtype.val_injective
    exact lt_of_eq_of_lt hd.symm (hp.length_lt.trans_le hc)

/-! ### Membership in NP -/

open Classical in
private theorem polyRaw_check : PolyRaw fun z : GraphMinorTestingInstance × List Row =>
    decide (WellFormed z.1 ∧ Table z.1.1 z.1.2.1 z.1.2.2.1 z.1.2.2.2 z.2) := by
  simp only [WellFormed, Table, Linked, ← List.dedup_eq_self, ← not_lt, ne_eq, Bool.decide_and,
    Bool.decide_or, decide_not, List.decide_forall_mem, List.decide_exists_mem]
  fun_prop

/-- **GRAPH MINOR TESTING belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem graphMinorTesting_mem_NP :
    graphMinorTestingDec ∈ Cslib.Complexity.NP := by
  classical
  have cn := polyCanonical_nat
  have dn := polyDecodable_nat
  have cl := polyCanonical_list (polyCanonical_prod cn cn)
  have dl := polyDecodable_list (polyDecodable_prod dn dn)
  refine mem_NP_of_polyRaw (α := GraphMinorTestingInstance) (β := List Row)
    (polyCanonical_prod cn (polyCanonical_prod cl (polyCanonical_prod cn cl)))
    (polyDecodable_prod dn (polyDecodable_prod dl (polyDecodable_prod dn dl)))
    (polyCanonical_list (polyCanonical_prod cn (polyCanonical_prod cn (polyCanonical_prod cn cn))))
    (polyDecodable_list (polyDecodable_prod dn (polyDecodable_prod dn (polyDecodable_prod dn dn))))
    (P := fun i => WellFormed i ∧ GraphMinorTestingFeasible i) (fun x => ?_) polyRaw_check
    (fun _ _ h => (of_decide_eq_true h).imp_right table_sound) (7 * Polynomial.X ^ 2) ?_
  · cases h : bitDecode (α := GraphMinorTestingInstance) x <;> simp [graphMinorTestingDec, h]
  · rintro ⟨n, E, k, F⟩ ⟨hw, hf⟩
    obtain ⟨C, hC, hl, hd⟩ := table_complete hw hf
    refine ⟨C, decide_eq_true ⟨hw, hC⟩, ?_⟩
    have hb := PolyTimeKit.length_bitEncode_list_le (l := C) (m := 7 * n.size + 3) fun r hr => by
      obtain ⟨hv, ht, hi, -⟩ := hC.2.1 r hr
      have := Nat.size_le_size hv.le
      have := Nat.size_le_size ht.le
      have := Nat.size_le_size (hi.le.trans hC.1)
      have := Nat.size_le_size (hd r hr).le
      simp only [PolyTimeKit.length_bitEncode_prod, BinaryNatEncoding.length_bitEncode]
      omega
    have hE := PolyTimeKit.length_le_length_bitEncode E
    refine (hb.trans (Nat.mul_le_mul hl le_rfl)).trans ?_
    simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_ofNat,
      PolyTimeKit.length_bitEncode_prod, BinaryNatEncoding.length_bitEncode]
    rw [pow_two, Nat.mul_left_comm]
    exact Nat.mul_le_mul (by omega) (by omega)

end MetaMathlibExt.Complexity.NPComplete.GraphMinorTesting
