/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.GraphContractabilityDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds
import MathlibExt.Combinatorics.SimpleGraph.ConnectedParent
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Sum

/-!
# GRAPH CONTRACTABILITY belongs to NP

The vertex counts are binary. Even writing down all the isolated vertices could therefore
exceed the certificate budget. Instead, list just the non-roots of the contraction forest,
and give a row (vertex, image, depth) for each edge endpoint. A non-root must have a
neighbour of smaller depth with the same image. The roots with rows have distinct images;
the count of non-roots makes the remaining roots and the unused images equinumerous.
-/

namespace MetaMathlibExt.Complexity.NPComplete.GraphContractability

open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop
open Cslib.Complexity.PolyTimeKit (length_bitEncode_prod length_bitEncode_list_le)

private abbrev Edges := List (ℕ × ℕ)
private abbrev Row := ℕ × ℕ × ℕ
private abbrev Cert := ℕ × List ℕ × List Row

private def linked (E : Edges) (u v : ℕ) : Prop :=
  u ≠ v ∧ ((u, v) ∈ E ∨ (v, u) ∈ E)

private def rowsOk (n m : ℕ) (E : Edges) (L : List ℕ) (R : List Row) : Prop :=
  (∀ v ∈ L, ∃ a ∈ R, a.1 = v) ∧
  ∀ a ∈ R, a.1 < n ∧ a.2.1 < m ∧
    (∀ b ∈ R, (a.1 = b.1 → a.2.1 = b.2.1) ∧
      (a.1 ∉ L → b.1 ∉ L → a.2.1 = b.2.1 → a.1 = b.1)) ∧
    (a.1 ∈ L → ∃ b ∈ R, a.2.1 = b.2.1 ∧ b.2.2 < a.2.2 ∧ linked E a.1 b.1)

private def edgesOk (E F : Edges) (R : List Row) : Prop :=
  (∀ e ∈ E, ∃ a ∈ R, ∃ b ∈ R, a.1 = e.1 ∧ b.1 = e.2 ∧
    (a.2.1 = b.2.1 ∨ linked F a.2.1 b.2.1)) ∧
  ∀ e ∈ F, ∃ a ∈ R, ∃ b ∈ R, a.2.1 = e.1 ∧ b.2.1 = e.2 ∧ linked E a.1 b.1

private def check (i : GraphContractabilityInstance) (c : Cert) : Prop :=
  WellFormed i ∧ c.2.1.length = c.1 ∧ i.2.2.1 + c.1 = i.1 ∧
  (c.2.1 ++ [i.1]).Pairwise (· < ·) ∧
  rowsOk i.1 i.2.2.1 i.2.1 c.2.1 c.2.2 ∧ edgesOk i.2.1 i.2.2.2 c.2.2

open scoped Classical in
private theorem polyCheck :
    PolyRaw (fun z : GraphContractabilityInstance × Cert => decide (check z.1 z.2)) := by
  have sorted : PolyRaw (fun z : GraphContractabilityInstance × Cert =>
      decide ((z.2.2.1 ++ [z.1.1]).Pairwise (· < ·))) := by
    simpa only [decide_eq_true_eq] using PolyRaw.listPairwise
      (h := fun z : GraphContractabilityInstance × Cert => z.2.2.1 ++ [z.1.1])
      (R := fun _ x y => decide (x < y)) (by fun_prop) (by fun_prop)
  simp only [check, WellFormed, rowsOk, edgesOk, linked, ← List.dedup_eq_self, ne_eq,
    List.decide_forall_mem, List.decide_exists_mem, Bool.decide_and, Bool.decide_or,
    decide_not, decide_implies, dite_eq_ite, ite_not]
  fun_prop

/-! ### Soundness -/

open Cslib.Complexity.Karp (edgeGraph)

private abbrev Roots (n : ℕ) (L : List ℕ) := {v : Fin n // v.val ∉ L}

variable {n m : ℕ} {E F : Edges} {L : List ℕ} {R : List Row}

private theorem root_count (hs : (L ++ [n]).Pairwise (· < ·)) :
    Fintype.card (Roots n L) + L.length = n := by
  obtain ⟨hp, -, hb⟩ := List.pairwise_append.mp hs
  let e : {v : Fin n // v.val ∈ L} ≃ ↥L.toFinset :=
    { toFun := fun v => ⟨v.1.val, List.mem_toFinset.mpr v.2⟩
      invFun := fun v =>
        ⟨⟨v, hb _ (List.mem_toFinset.mp v.2) n (by simp)⟩, List.mem_toFinset.mp v.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hc := Fintype.card_congr e
  rw [Fintype.card_coe, List.toFinset_card_of_nodup (hp.imp ne_of_lt)] at hc
  have hle := Fintype.card_subtype_le (fun v : Fin n => v.val ∈ L)
  unfold Roots
  rw [Fintype.card_subtype_compl (fun v : Fin n => v.val ∈ L), ← hc, Nat.sub_add_cancel hle,
    Fintype.card_fin]

-- Extend the partial injection on the roots. This also works when the target is empty:
-- a non-root would still need a row with a valid image.
private theorem extendRows (hr : rowsOk n m E L R) (hc : Fintype.card (Roots n L) = m) :
    ∃ f : Fin n → Fin m, Function.Bijective (fun v : Roots n L => f v.1) ∧
      ∀ a ∈ R, ∀ v : Fin n, v.val = a.1 → (f v).val = a.2.1 := by
  classical
  let known := fun v : ℕ => ∃ a ∈ R, a.1 = v
  let label := fun v => if h : known v then h.choose.2.1 else 0
  have read : ∀ a ∈ R, label a.1 = a.2.1 := by
    intro a ha
    have h : known a.1 := ⟨a, ha, rfl⟩
    rw [show label a.1 = h.choose.2.1 by simp [label, h]]
    exact ((hr.2 _ h.choose_spec.1).2.2.1 a ha).1 h.choose_spec.2
  have bound : ∀ v, known v → label v < m := by
    rintro _ ⟨a, ha, rfl⟩
    rw [read a ha]
    exact (hr.2 a ha).2.1
  let S : Set (Roots n L) := {v | known v.1.val}
  let p := fun v : Roots n L => label v.1.val
  have maps : Set.MapsTo p S (Finset.range m) := fun v hv => Finset.mem_range.mpr (bound _ hv)
  have inj : Set.InjOn p S := by
    intro v hv w hw h
    obtain ⟨a, ha, ea⟩ := hv
    obtain ⟨b, hb, eb⟩ := hw
    change label v.1.val = label w.1.val at h
    rw [← ea, ← eb, read a ha, read b hb] at h
    refine Subtype.ext (Fin.ext ?_)
    rw [← ea, ← eb]
    exact ((hr.2 a ha).2.2.1 b hb).2 (ea.symm ▸ v.2) (eb.symm ▸ w.2) h
  obtain ⟨g, hg⟩ := maps.exists_equiv_extend_of_card_eq (by simpa using hc) inj
  let f : Fin n → Fin m := fun v => if h : v.val ∈ L then ⟨label v, bound v (hr.1 v h)⟩
    else ⟨(g ⟨v, h⟩).1, Finset.mem_range.mp (g ⟨v, h⟩).2⟩
  have root (v : Roots n L) : (f v.1).val = (g v).1 := by simp [f, v.2]
  refine ⟨f, ⟨?_, ?_⟩, ?_⟩
  · intro v w h
    exact g.injective (Subtype.ext ((root v).symm.trans ((congrArg Fin.val h).trans (root w))))
  · intro x
    obtain ⟨v, hv⟩ := g.surjective ⟨x.val, Finset.mem_range.mpr x.isLt⟩
    exact ⟨v, Fin.ext ((root v).trans (congrArg Subtype.val hv))⟩
  · intro a ha v hv
    rw [← read a ha, ← hv]
    by_cases h : v.val ∈ L
    · simp [f, h]
    · exact (root ⟨v, h⟩).trans (hg _ ⟨a, ha, hv.symm⟩)

private theorem adj_linked (u v : Fin n) :
    (edgeGraph n E).Adj u v ↔ linked E u v := by
  simp only [edgeGraph, SimpleGraph.fromRel_adj, linked, ne_eq, Fin.val_inj]

private theorem connectedRows (hr : rowsOk n m E L R) {f : Fin n → Fin m}
    (hb : Function.Bijective (fun v : Roots n L => f v.1))
    (hf : ∀ a ∈ R, ∀ v : Fin n, v.val = a.1 → (f v).val = a.2.1) (x : Fin m) :
    ((edgeGraph n E).induce {v | f v = x}).Connected := by
  obtain ⟨r, hrx⟩ := hb.2 x
  let V := {v : Fin n // f v = x}
  let G := (edgeGraph n E).induce {v | f v = x}
  let s : V := ⟨r.1, hrx⟩
  have base (v : V) (h : v.1.val ∉ L) : v = s :=
    Subtype.ext (congrArg (fun z : Roots n L => z.1)
      (hb.1 (a₁ := ⟨v.1, h⟩) (a₂ := r) (v.2.trans hrx.symm)))
  have step : ∀ d, ∀ a ∈ R, a.2.2 = d → ∀ v : V, v.1.val = a.1 → G.Reachable v s := by
    intro d
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro a ha hd v hv
      by_cases h : a.1 ∈ L
      · obtain ⟨b, hb, he, hl, hadj⟩ := (hr.2 a ha).2.2.2 h
        let w : Fin n := ⟨b.1, (hr.2 b hb).1⟩
        have hwx : f w = x := (Fin.ext ((hf b hb w rfl).trans
          (he.symm.trans (hf a ha v.1 hv).symm))).trans v.2
        have edge : G.Adj v ⟨w, hwx⟩ := (adj_linked v.1 w).mpr (hv.symm ▸ hadj)
        exact edge.reachable.trans (ih _ (hd ▸ hl) b hb rfl ⟨w, hwx⟩ rfl)
      · rw [base v (hv.symm ▸ h)]
  have reach (v : V) : G.Reachable v s := by
    by_cases h : v.1.val ∈ L
    · obtain ⟨a, ha, he⟩ := hr.1 _ h
      exact step _ a ha rfl v he.symm
    · rw [base v h]
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  exact ⟨s, fun v => (reach v).symm⟩

private theorem imageRows (hr : rowsOk n m E L R) (he : edgesOk E F R)
    {f : Fin n → Fin m} (hf : ∀ a ∈ R, ∀ v : Fin n, v.val = a.1 → (f v).val = a.2.1) :
    (edgeGraph n E).map f = edgeGraph m F := by
  have forward (u v : Fin n) (h : (u.val, v.val) ∈ E) (hne : f u ≠ f v) :
      (edgeGraph m F).Adj (f u) (f v) := by
    obtain ⟨a, ha, b, hb, ea, eb, h⟩ := he.1 _ h
    rw [adj_linked, hf a ha u ea.symm, hf b hb v eb.symm]
    exact h.resolve_left fun e => hne (Fin.ext ((hf a ha u ea.symm).trans
      (e.trans (hf b hb v eb.symm).symm)))
  have backward (x y : Fin m) (h : (x.val, y.val) ∈ F) (hne : x ≠ y) :
      ((edgeGraph n E).map f).Adj x y := by
    obtain ⟨a, ha, b, hb, ea, eb, h⟩ := he.2 _ h
    let u : Fin n := ⟨a.1, (hr.2 a ha).1⟩
    let v : Fin n := ⟨b.1, (hr.2 b hb).1⟩
    exact ⟨hne, u, v, (adj_linked u v).mpr h, Fin.ext ((hf a ha u rfl).trans ea),
      Fin.ext ((hf b hb v rfl).trans eb)⟩
  ext x y
  constructor
  · rintro ⟨hne, u, v, hadj, rfl, rfl⟩
    exact hadj.2.elim (fun h => forward u v h hne) (fun h => (forward v u h hne.symm).symm)
  · intro h
    exact h.2.elim (fun e => backward x y e h.ne) (fun e => (backward y x e h.ne.symm).symm)

private theorem sound {i : GraphContractabilityInstance} {c : Cert} (h : check i c) :
    WellFormed i ∧ GraphContractabilityFeasible i := by
  obtain ⟨n, E, m, F⟩ := i
  obtain ⟨k, L, R⟩ := c
  obtain ⟨hw, hl, hm, hs, hr, he⟩ := h
  have hc := root_count hs
  dsimp only at hc hl hm
  obtain ⟨f, hb, hf⟩ := extendRows hr (by dsimp only; omega)
  exact ⟨hw, f, connectedRows hr hb hf, imageRows hr he hf⟩

/-! ### Completeness -/

-- Choose a root in each fibre and use distances inside that fibre for depths.
private theorem depths {f : Fin n → Fin m}
    (hc : ∀ x, ((edgeGraph n E).induce {v | f v = x}).Connected) :
    ∃ (r : Fin m → Fin n) (d : Fin n → ℕ), (∀ x, f (r x) = x) ∧ (∀ v, d v < n) ∧
      ∀ v, v ≠ r (f v) → ∃ w, (edgeGraph n E).Adj v w ∧ f v = f w ∧ d w < d v := by
  classical
  let V := fun x => {v : Fin n // f v = x}
  let G := fun x => (edgeGraph n E).induce {v | f v = x}
  let s : ∀ x, V x := fun x => (hc x).nonempty.some
  let d := fun v => (G (f v)).dist (s (f v)) ⟨v, rfl⟩
  have hd (x) (w : V x) : d w.1 = (G x).dist (s x) w := by
    obtain ⟨w, rfl⟩ := w
    rfl
  refine ⟨fun x => (s x).1, d, fun x => (s x).2, fun v => ?_, fun v hv => ?_⟩
  · obtain ⟨p, hp, he⟩ := (hc (f v)).exists_path_of_dist (s (f v)) ⟨v, rfl⟩
    have h := hp.length_lt
    rw [he] at h
    exact lt_of_lt_of_le h ((Fintype.card_subtype_le _).trans_eq (Fintype.card_fin n))
  · have h : (⟨v, rfl⟩ : V (f v)) ≠ s (f v) := fun he => hv (congrArg Subtype.val he)
    obtain ⟨w, hadj, he⟩ := SimpleGraph.exists_parent (hc (f v)) h
    exact ⟨w.1, hadj, w.2.symm, (hd _ w).trans_lt (Nat.lt_of_succ_le he.le)⟩

private theorem endpoint_bound (S : Finset (Fin n))
    (hs : ∀ v ∈ S, ∃ w, (edgeGraph n E).Adj v w) : S.card ≤ 2 * E.length := by
  have sub : S.image Fin.val ⊆ (E.map Prod.fst ++ E.map Prod.snd).toFinset := by
    intro x hx
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨w, h⟩ := hs v hv
    rw [List.mem_toFinset, List.mem_append]
    exact h.2.elim (fun e => Or.inl (List.mem_map.mpr ⟨_, e, rfl⟩))
      (fun e => Or.inr (List.mem_map.mpr ⟨_, e, rfl⟩))
  have h := (Finset.card_le_card sub).trans (List.toFinset_card_le _)
  rw [Finset.card_image_of_injective _ Fin.val_injective, List.length_append,
    List.length_map, List.length_map, ← two_mul] at h
  exact h

private theorem recordEdges (hw : WellFormed (n, E, m, F)) {f : Fin n → Fin m}
    (he : (edgeGraph n E).map f = edgeGraph m F) (d : Fin n → ℕ)
    (hR : ∀ u v, (edgeGraph n E).Adj u v → (u.val, (f u).val, d u) ∈ R) :
    edgesOk E F R := by
  obtain ⟨-, hE, -, hF⟩ := hw
  constructor
  · intro e h
    let u : Fin n := ⟨e.1, (hE e h).1⟩
    let v : Fin n := ⟨e.2, (hE e h).2.1⟩
    have hadj : (edgeGraph n E).Adj u v := (adj_linked u v).mpr ⟨(hE e h).2.2.1, Or.inl h⟩
    refine ⟨_, hR u v hadj, _, hR v u hadj.symm, rfl, rfl, ?_⟩
    by_cases hne : f u = f v
    · exact Or.inl (congrArg Fin.val hne)
    · refine Or.inr ((adj_linked (f u) (f v)).mp ?_)
      rw [← he]
      exact SimpleGraph.map_adj_apply' hadj hne
  · intro e h
    let x : Fin m := ⟨e.1, (hF e h).1⟩
    let y : Fin m := ⟨e.2, (hF e h).2.1⟩
    have hxy : (edgeGraph m F).Adj x y := (adj_linked x y).mpr ⟨(hF e h).2.2.1, Or.inl h⟩
    rw [← he, SimpleGraph.map_adj'] at hxy
    obtain ⟨-, u, v, hadj, hu, hv⟩ := hxy
    exact ⟨_, hR u v hadj, _, hR v u hadj.symm, congrArg Fin.val hu, congrArg Fin.val hv,
      (adj_linked u v).mp hadj⟩

private theorem complete (hw : WellFormed (n, E, m, F))
    (h : GraphContractabilityFeasible (n, E, m, F)) :
    ∃ L R, check (n, E, m, F) (L.length, L, R) ∧ L.length ≤ 2 * E.length ∧
      R.length ≤ 2 * E.length ∧ ∀ a ∈ R, a.2.2 < n := by
  classical
  obtain ⟨f, hc, he⟩ := h
  change Fin n → Fin m at f
  obtain ⟨r, d, hfr, hd, parent⟩ := depths (E := E) (f := f) hc
  let S := Finset.univ.filter fun v => ∃ w, (edgeGraph n E).Adj v w
  have hs (v) : v ∈ S ↔ ∃ w, (edgeGraph n E).Adj v w := by simp [S]
  have hsize := endpoint_bound S (fun v hv => (hs v).mp hv)
  let T := S.filter fun v => v ≠ r (f v)
  let L := (T.image Fin.val).sort
  have memL (v : Fin n) : v.val ∈ L ↔ v ≠ r (f v) := by
    simp only [L, Finset.mem_sort, Finset.mem_image, Fin.val_inj, exists_eq_right, T,
      Finset.mem_filter]
    exact and_iff_right_of_imp fun h => (hs v).mpr (by
      obtain ⟨w, hw, -⟩ := parent v h
      exact ⟨w, hw⟩)
  have listed (x) (hx : x ∈ L) : ∃ v ∈ S, v.val = x := by
    rw [show L = (T.image Fin.val).sort from rfl, Finset.mem_sort] at hx
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hx
    exact ⟨v, (Finset.mem_filter.mp hv).1, rfl⟩
  have hsort : (L ++ [n]).Pairwise (· < ·) := by
    refine List.pairwise_append.mpr ⟨(T.image Fin.val).sortedLT_sort.pairwise,
      List.pairwise_singleton _ _, ?_⟩
    intro x hx y hy
    obtain ⟨v, -, rfl⟩ := listed x hx
    rw [List.mem_singleton.mp hy]
    exact v.isLt
  let e : Roots n L ≃ Fin m :=
    { toFun := fun v => f v.1
      invFun := fun x => ⟨r x, fun h => (memL _).mp h (by rw [hfr])⟩
      left_inv := fun v => Subtype.ext (not_ne_iff.mp (mt (memL _).mpr v.2)).symm
      right_inv := hfr }
  have hcount := root_count hsort
  rw [Fintype.card_congr e, Fintype.card_fin] at hcount
  let row := fun v : Fin n => (v.val, (f v).val, d v)
  let R := S.toList.map row
  have memR (v) (hv : v ∈ S) : row v ∈ R := List.mem_map.mpr ⟨v, Finset.mem_toList.mpr hv, rfl⟩
  have repr (a) (ha : a ∈ R) : ∃ v, row v = a := by
    obtain ⟨v, -, rfl⟩ := List.mem_map.mp ha
    exact ⟨v, rfl⟩
  have hedges := recordEdges hw (f := f) he d (R := R)
    (fun u v huv => memR u ((hs u).mpr ⟨v, huv⟩))
  refine ⟨L, R, ⟨hw, rfl, hcount, hsort, ⟨?_, ?_⟩, hedges⟩, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨v, hv, rfl⟩ := listed x hx
    exact ⟨_, memR v hv, rfl⟩
  · intro a ha
    obtain ⟨v, rfl⟩ := repr a ha
    refine ⟨v.isLt, (f v).isLt, ?_, ?_⟩
    · intro b hb
      obtain ⟨w, rfl⟩ := repr b hb
      dsimp only [row]
      refine ⟨fun h => congrArg (fun u => (f u).val) (Fin.ext h), fun hv hw h => ?_⟩
      have ev : v = r (f v) := not_ne_iff.mp (mt (memL v).mpr hv)
      have ew : w = r (f w) := not_ne_iff.mp (mt (memL w).mpr hw)
      exact congrArg Fin.val (ev.trans ((congrArg r (Fin.ext h)).trans ew.symm))
    · intro hv
      obtain ⟨w, hw, hfw, hlt⟩ := parent v ((memL v).mp hv)
      exact ⟨_, memR w ((hs w).mpr ⟨v, hw.symm⟩), congrArg Fin.val hfw, hlt,
        (adj_linked v w).mp hw⟩
  · rw [Finset.length_sort]
    exact Finset.card_image_le.trans ((Finset.card_filter_le _ _).trans hsize)
  · simpa [R] using hsize
  · intro a ha
    obtain ⟨v, rfl⟩ := repr a ha
    exact hd v

/-! ### Certificate size and NP membership -/

private theorem short (hc : check (n, E, m, F) (L.length, L, R)) (hl : L.length ≤ 2 * E.length)
    (hr : R.length ≤ 2 * E.length) (hd : ∀ a ∈ R, a.2.2 < n) :
    (bitEncode (L.length, L, R)).length ≤ 4 * (bitEncode (n, E, m, F)).length ^ 2 := by
  have he := PolyRaw.length_le_encode_list E
  have hm : m + L.length = n := hc.2.2.1
  have hk := Nat.size_le_size (show L.length ≤ n by omega)
  have el := list_nat_encode_length_le L n.size fun v hv =>
    Nat.size_le_size ((List.pairwise_append.mp hc.2.2.2.1).2.2 v hv n (by simp)).le
  have er : (bitEncode R).length ≤ R.length * (2 * (5 * n.size + 2) + 1) := by
    refine length_bitEncode_list_le fun a ha => ?_
    have hrows : rowsOk n m E L R := hc.2.2.2.2.1
    obtain ⟨hv, hw, -⟩ := hrows.2 a ha
    have h₁ := Nat.size_le_size hv.le
    have h₂ := Nat.size_le_size (show a.2.1 ≤ n by omega)
    have h₃ := Nat.size_le_size (hd a ha).le
    simp only [length_bitEncode_prod, BinaryNatEncoding.length_bitEncode]
    omega
  have el' := el.trans (Nat.mul_le_mul_right _ (hl.trans (Nat.mul_le_mul_left 2 he)))
  have er' := er.trans (Nat.mul_le_mul_right _ (hr.trans (Nat.mul_le_mul_left 2 he)))
  simp only [length_bitEncode_prod, BinaryNatEncoding.length_bitEncode]
  nlinarith only [hk, el', er', Nat.zero_le n.size, Nat.zero_le (bitEncode E).length,
    Nat.zero_le m.size, Nat.zero_le (bitEncode F).length]

/-- **GRAPH CONTRACTABILITY belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem graphContractability_mem_NP :
    graphContractabilityDec ∈ Cslib.Complexity.NP := by
  classical
  have cn := polyCanonical_nat
  have ce := polyCanonical_list (polyCanonical_prod cn cn)
  have dn := polyDecodable_nat
  have de := polyDecodable_list (polyDecodable_prod dn dn)
  refine mem_NP_of_polyRaw (α := GraphContractabilityInstance) (β := Cert)
    (polyCanonical_prod cn (polyCanonical_prod ce (polyCanonical_prod cn ce)))
    (polyDecodable_prod dn (polyDecodable_prod de (polyDecodable_prod dn de)))
    (polyCanonical_prod cn (polyCanonical_prod (polyCanonical_list cn)
      (polyCanonical_list (polyCanonical_prod cn (polyCanonical_prod cn cn)))))
    (polyDecodable_prod dn (polyDecodable_prod (polyDecodable_list dn)
      (polyDecodable_list (polyDecodable_prod dn (polyDecodable_prod dn dn)))))
    (P := fun i => WellFormed i ∧ GraphContractabilityFeasible i) (fun x => ?_) polyCheck
    (fun _ _ h => sound (of_decide_eq_true h)) (Polynomial.C 4 * Polynomial.X ^ 2) fun i hg => ?_
  · cases hx : bitDecode (α := GraphContractabilityInstance) x <;>
      simp [graphContractabilityDec, hx]
  · obtain ⟨n, E, m, F⟩ := i
    obtain ⟨L, R, h, hl, hr, hd⟩ := complete hg.1 hg.2
    exact ⟨(L.length, L, R), decide_eq_true h, by simpa using short h hl hr hd⟩

end MetaMathlibExt.Complexity.NPComplete.GraphContractability
