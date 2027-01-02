/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.HeyawakeDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds
import MathlibExt.Combinatorics.SimpleGraph.ConnectedParent

/-!
# HEYAWAKE belongs to NP

The verifier reads a colour and a rank for each cell. It checks that every white cell other
than a chosen white root has a white neighbour of smaller rank. For a solution, distances
from the root give such ranks. To check the clues, the verifier counts painted cells by
scanning the grid, never iterating up to a number supplied by a clue.
-/

namespace MetaMathlibExt.Complexity.NPComplete.Heyawake

open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop
open Cslib.Complexity.PolyTimeKit (length_bitEncode_list_le length_bitEncode_prod
  length_bitEncode_bool size_le_self)

/-! ### The certificate checks -/

private abbrev Table := List (List (Bool × ℕ))
private abbrev Paint := ℕ → ℕ → Bool
private abbrev Labels := ℕ → ℕ → ℕ

private def entry (t : Table) (r c : ℕ) : Bool × ℕ := ((t.getD r []).getD c (false, 0))

private def Neighbours (r c u v : ℕ) : Prop :=
  (r + 1 = u ∨ u + 1 = r) ∧ c = v ∨ (c + 1 = v ∨ v + 1 = c) ∧ r = u

private def Tree (i : HeyawakeInstance) (p : Paint) (d : Labels) : Prop :=
  ∃ a < rows i, ∃ b < cols i, p a b = false ∧
    ∀ r < rows i, ∀ c < cols i, p r c = false → (r = a ∧ c = b) ∨
      ∃ u < rows i, ∃ v < cols i, p u v = false ∧ Neighbours r c u v ∧ d u v < d r c

private def markedCells (i : HeyawakeInstance) (p : Paint) (k : ℕ) :=
  (Finset.range (rows i) ×ˢ Finset.range (cols i)).filter
    fun x => roomOf i x.1 x.2 = k ∧ p x.1 x.2 = true

private def Line (n : ℕ) (p : ℕ → Bool) (f : ℕ → ℕ) : Prop :=
  ∀ a < n, ∀ b < n, ∀ c < n, a < b → b < c →
    (∀ t < n, a ≤ t → t ≤ c → p t = false) → f a = f b ∨ f a = f c ∨ f b = f c

private def Valid (i : HeyawakeInstance) (p : Paint) (d : Labels) : Prop :=
  WellFormed i ∧
  (∀ r < rows i, ∀ c < cols i, p r c = true →
    (r + 1 < rows i → p (r + 1) c = false) ∧ (c + 1 < cols i → p r (c + 1) = false)) ∧
  Tree i p d ∧
  (∀ k < i.2.length, (i.2.getD k (false, 0)).1 = true →
    (markedCells i p k).card = (i.2.getD k (false, 0)).2) ∧
  (∀ r < rows i, Line (cols i) (p r) (roomOf i r)) ∧
  (∀ c < cols i, Line (rows i) (fun r => p r c) (fun r => roomOf i r c))

private def Check (z : HeyawakeInstance × Table) : Prop :=
  Valid z.1 (fun r c => (entry z.2 r c).1) (fun r c => (entry z.2 r c).2)

private theorem card_marked (i : HeyawakeInstance) (p : Paint) (k : ℕ) :
    (markedCells i p k).card = (((List.range (rows i)).product (List.range (cols i))).filter
      fun x => decide (roomOf i x.1 x.2 = k ∧ p x.1 x.2 = true)).length := by
  rw [← List.toFinset_card_of_nodup]
  · congr 1
    ext ⟨r, c⟩
    simp [markedCells, List.product]
  · exact (List.nodup_range.product List.nodup_range).filter _

attribute [local fun_prop] PolyRaw.le

open Classical in
private theorem testCheck : PolyRaw (fun z => decide (Check z)) := by
  have all (n : ℕ) (P : ℕ → Prop) : (∀ x < n, P x) ↔ ∀ x ∈ List.range n, P x := by simp
  have ex (n : ℕ) (P : ℕ → Prop) : (∃ x < n, P x) ↔ ∃ x ∈ List.range n, P x := by simp
  have imp (p q : Prop) [Decidable (p → q)] [Decidable p] [Decidable q] :
      decide (p → q) = (!decide p || decide q) := by simp [imp_iff_not_or]
  simp only [Check, Valid, WellFormed, Tree, Neighbours, Line, card_marked, List.product,
    rows, cols, roomOf, entry, min_le_iff, le_max_iff, all, ex]
  simp only [↓List.decide_forall_mem, ↓List.decide_exists_mem, Bool.decide_and, Bool.decide_or, imp]
  fun_prop

variable {i : HeyawakeInstance} {p : Paint} {d : Labels}

private theorem line_iff {n : ℕ} {q : ℕ → Bool} {f : ℕ → ℕ} :
    Line n q f ↔ ∀ a b c, a < b → b < c → c < n →
      (∀ t, a ≤ t → t ≤ c → q t = false) → f a = f b ∨ f a = f c ∨ f b = f c := by
  constructor
  · intro g a b c hab hbc hc ht
    exact g a (by omega) b (by omega) c hc hab hbc fun t _ => ht t
  · intro g a _ b _ c hc hab hbc ht
    exact g a b c hab hbc hc fun t h₁ h₂ => ht t (by omega) h₁ h₂

/-! ### White cells and descending paths -/

private abbrev Cell (i : HeyawakeInstance) := Fin (rows i) × Fin (cols i)
private abbrev White (i : HeyawakeInstance) (p : Paint) := {x : Cell i | p x.1 x.2 = false}
private abbrev region (i : HeyawakeInstance) (p : Paint) :=
  (gridGraph (rows i) (cols i)).induce (White i p)

private theorem neighbours_iff (x y : White i p) :
    Neighbours x.val.1 x.val.2 y.val.1 y.val.2 ↔ (region i p).Adj x y := by
  simp only [Neighbours, region, SimpleGraph.induce_adj, gridGraph, SimpleGraph.boxProd_adj,
    SimpleGraph.pathGraph_adj, Fin.ext_iff]

private theorem tree_iff :
    Tree i p d ↔ ∃ s : White i p, ∀ x : White i p, x = s ∨
      ∃ y : White i p, (region i p).Adj x y ∧ d y.val.1 y.val.2 < d x.val.1 x.val.2 := by
  constructor
  · rintro ⟨a, ha, b, hb, hs, step⟩
    refine ⟨⟨(⟨a, ha⟩, ⟨b, hb⟩), hs⟩, fun x => ?_⟩
    rcases step _ x.val.1.isLt _ x.val.2.isLt x.property with ⟨e, f⟩ | ⟨u, hu, v, hv, hw, adj, lt⟩
    · exact Or.inl (Subtype.ext (Prod.ext (Fin.ext e) (Fin.ext f)))
    · exact Or.inr ⟨⟨(⟨u, hu⟩, ⟨v, hv⟩), hw⟩, (neighbours_iff _ _).mp adj, lt⟩
  · rintro ⟨s, step⟩
    refine ⟨_, s.val.1.isLt, _, s.val.2.isLt, s.property, fun r hr' c hc' hw => ?_⟩
    let x : White i p := ⟨(⟨r, hr'⟩, ⟨c, hc'⟩), hw⟩
    rcases step x with e | ⟨y, adj, lt⟩
    · subst s
      exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨_, y.val.1.isLt, _, y.val.2.isLt, y.property,
        (neighbours_iff x y).mpr adj, lt⟩

private theorem connected_of_tree (ht : Tree i p d) : (region i p).Connected := by
  obtain ⟨s, step⟩ := tree_iff.mp ht
  have reach (x : White i p) : (region i p).Reachable x s := by
    induction e : d x.val.1 x.val.2 using Nat.strong_induction_on generalizing x with
    | _ n ih =>
      rcases step x with rfl | ⟨y, adj, lt⟩
      · exact .refl _
      · exact adj.reachable.trans (ih _ (lt.trans_eq e) y rfl)
  have : Nonempty (White i p) := ⟨s⟩
  exact ⟨fun x y => (reach x).trans (reach y).symm⟩

private theorem sound (hv : Valid i p d) : WellFormed i ∧ HeyawakeFeasible i := by
  obtain ⟨hw, sep, tree, counts, lines⟩ := hv
  refine ⟨hw, p, sep, connected_of_tree tree, counts, ?_⟩
  simpa only [line_iff] using lines

/-! ### Constructing a short certificate -/

private theorem labels (conn : (region i p).Connected) :
    ∃ d : Labels, (∀ r c, d r c ≤ rows i * cols i) ∧ Tree i p d := by
  classical
  obtain ⟨s⟩ := conn.nonempty
  let d : Labels := fun r c =>
    if hw : r < rows i ∧ c < cols i ∧ p r c = false then
      (region i p).dist s ⟨(⟨r, hw.1⟩, ⟨c, hw.2.1⟩), hw.2.2⟩
    else 0
  have white (x : White i p) : d x.val.1 x.val.2 = (region i p).dist s x :=
    dite_eq_left (show x.val.1.val < rows i ∧ x.val.2.val < cols i ∧ p x.val.1 x.val.2 = false
      from ⟨x.val.1.isLt, x.val.2.isLt, x.property⟩)
  refine ⟨d, ?_, tree_iff.mpr ⟨s, ?_⟩⟩
  · intro r c
    unfold d
    split
    · rename_i hw
      let x : White i p := ⟨(⟨r, hw.1⟩, ⟨c, hw.2.1⟩), hw.2.2⟩
      obtain ⟨q, hq, eq⟩ := (conn s x).exists_path_of_dist
      have hcard : Fintype.card (White i p) ≤ Fintype.card (Cell i) :=
        Fintype.card_le_of_injective Subtype.val Subtype.val_injective
      exact eq ▸ hq.length_lt.le.trans (hcard.trans (by simp [Cell]))
    · exact Nat.zero_le _
  · intro x
    by_cases e : x = s
    · exact Or.inl e
    obtain ⟨y, adj, eq⟩ := SimpleGraph.exists_parent (G := region i p) conn e
    exact Or.inr ⟨y, adj, by rw [white, white, ← eq]; exact Nat.lt_succ_self _⟩

-- Passing to a finite table does not change any of the inspected entries.
private def tabulate (i : HeyawakeInstance) (p : Paint) (d : Labels) : Table :=
  List.ofFn fun r : Fin (rows i) => List.ofFn fun c : Fin (cols i) => (p r c, d r c)

private theorem check_tabulate (hv : Valid i p d) : Check (i, tabulate i p d) := by
  have e (r c : ℕ) (hr : r < rows i) (hc : c < cols i) :
      entry (tabulate i p d) r c = (p r c, d r c) := by
    simp [entry, tabulate, List.getD_eq_getElem?_getD, hr, hc]
  have m (k : ℕ) : markedCells i (fun r c => (entry (tabulate i p d) r c).1) k =
      markedCells i p k := by
    apply Finset.filter_congr
    intro x hx
    obtain ⟨hr, hc⟩ := Finset.mem_product.mp hx
    simp only [e _ _ (Finset.mem_range.mp hr) (Finset.mem_range.mp hc)]
  have ex {n : ℕ} {P : ℕ → Prop} : (∃ x < n, P x) ↔ ∃ x : Fin n, P x := by
    simp [Fin.exists_iff]
  simpa (config := {contextual := true}) only [Check, Valid, Tree, Line, m, ex, e, Fin.isLt]
    using hv

private theorem area_le (hw : WellFormed i) : rows i * cols i ≤ (bitEncode i).length := by
  have hl := sum_le_of_decode List.length (fun _ _ h => decoded_list_length_le h)
    (bitDecode_bitEncode i.1)
  have eq : i.1.map List.length = i.1.map (fun _ => cols i) :=
    List.map_congr_left hw.2.2.1
  rw [eq, List.map_const', List.sum_replicate_nat] at hl
  exact hl.trans (PolyRaw.length_encode_fst_le i)

private noncomputable def bound : Polynomial ℕ :=
  let n := Polynomial.X
  Polynomial.C 2 * (n * (Polynomial.C 2 * (n + Polynomial.C 3) + 1)) + n

private theorem complete (hw : WellFormed i) (hp : Solves i p) :
    ∃ t : Table, Check (i, t) ∧ (bitEncode t).length ≤ bound.eval (bitEncode i).length := by
  obtain ⟨sep, conn, count, lines⟩ := hp
  obtain ⟨d, hd, tree⟩ := labels (i := i) (p := p) conn
  refine ⟨tabulate i p d, check_tabulate ⟨hw, sep, tree, count, ?_⟩, ?_⟩
  · simpa only [line_iff] using lines
  let n := (bitEncode i).length
  have ha := area_le hw
  have hr : rows i ≤ n := (Nat.le_mul_of_pos_right _ hw.2.1).trans ha
  have he (b : Bool) (r c : ℕ) : (bitEncode (b, d r c)).length ≤ n + 3 := by
    simp only [length_bitEncode_prod, length_bitEncode_bool, BinaryNatEncoding.length_bitEncode]
    have hs : (d r c).size ≤ n := (size_le_self _).trans ((hd r c).trans ha)
    omega
  have ht : (bitEncode (tabulate i p d)).length ≤
      rows i * (2 * (cols i * (2 * (n + 3) + 1)) + 1) := by
    refine (length_bitEncode_list_le (m := cols i * (2 * (n + 3) + 1)) ?_).trans ?_
    · intro row hrow
      obtain ⟨r, rfl⟩ := List.mem_ofFn.mp hrow
      refine (length_bitEncode_list_le (m := n + 3) ?_).trans (by simp)
      intro e he'
      obtain ⟨c, rfl⟩ := List.mem_ofFn.mp he'
      exact he _ _ _
    · simp [tabulate]
  rw [Nat.mul_add, Nat.mul_one, Nat.mul_left_comm, ← Nat.mul_assoc (rows i)] at ht
  simpa [bound, n] using ht.trans (Nat.add_le_add (Nat.mul_le_mul_left 2
    (Nat.mul_le_mul_right _ ha)) hr)

/-- **HEYAWAKE belongs to NP.** A yes-instance has a polynomially bounded certificate checkable in
polynomial time. -/
public theorem heyawake_mem_NP : heyawakeDec ∈ Cslib.Complexity.NP := by
  classical
  have ci : PolyCanonical HeyawakeInstance := polyCanonical_prod
    (polyCanonical_list (polyCanonical_list polyCanonical_nat))
    (polyCanonical_list (polyCanonical_prod polyCanonical_bool polyCanonical_nat))
  have hi : PolyDecodable HeyawakeInstance := polyDecodable_prod
    (polyDecodable_list (polyDecodable_list polyDecodable_nat))
    (polyDecodable_list (polyDecodable_prod polyDecodable_bool polyDecodable_nat))
  have ct : PolyCanonical Table := polyCanonical_list (polyCanonical_list
    (polyCanonical_prod polyCanonical_bool polyCanonical_nat))
  have ht : PolyDecodable Table := polyDecodable_list (polyDecodable_list
    (polyDecodable_prod polyDecodable_bool polyDecodable_nat))
  refine mem_NP_of_polyRaw ci hi ct ht (P := fun i => WellFormed i ∧ HeyawakeFeasible i)
    (fun x => ?_) testCheck (fun i t h => ?_) bound (fun i hg => ?_)
  · cases hx : bitDecode (α := HeyawakeInstance) x <;> simp [heyawakeDec, hx]
  · exact sound (i := i) (p := fun r c => (entry t r c).1)
      (d := fun r c => (entry t r c).2) (of_decide_eq_true h)
  · obtain ⟨hw, p, hp⟩ := hg
    obtain ⟨t, hv, ht⟩ := complete hw hp
    exact ⟨t, decide_eq_true hv, ht⟩

end MetaMathlibExt.Complexity.NPComplete.Heyawake
