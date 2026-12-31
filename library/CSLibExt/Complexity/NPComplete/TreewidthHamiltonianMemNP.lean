/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.TreewidthHamiltonianDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.TreewidthRankedBags
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLoops
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import MathlibExt.Combinatorics.SimpleGraph.HamiltonianCycle

/-!
# TREEWIDTH on Hamiltonian graphs belongs to NP

Proves `treewidthHamiltonian_mem_NP`. Membership is derived here.
-/

namespace MetaMathlibExt.Complexity.NPComplete.TreewidthHamiltonian

open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolyTimeKit
open MetaMathlibExt.Complexity.NPComplete.Treewidth

/-! ### Unfolding the language -/

-- Unfolding `HamiltonianWellFormed`.
private theorem hamiltonianWellFormed_iff (i : TreewidthInstance) :
    HamiltonianWellFormed i ↔
      WellFormed i ∧ ∃ (a : Fin i.1) (p : (Graph i).Walk a a), p.IsHamiltonianCycle :=
  Iff.rfl

/-! ### The check on decoded data -/

-- A row `(v, r, B)`: vertex, rank, and the other vertices of its bag.
private abbrev Row := ℕ × ℕ × List ℕ

private def edge (es : List (ℕ × ℕ)) (u v : ℕ) : Prop := (u, v) ∈ es ∨ (v, u) ∈ es

-- The list `B` of the row at position `v`; empty past the end.
private def bagAt (R : List Row) (v : ℕ) : List ℕ := (R.getD v (0, 0, [])).2.2

-- Consecutive entries of `H`, and its last and first entries, are joined by edges.
private def Closed (es : List (ℕ × ℕ)) (H : List ℕ) : Prop :=
  H.length = (H.tail ++ [H.headD 0]).length ∧
    ∀ p ∈ H.zip (H.tail ++ [H.headD 0]), edge es p.1 p.2

-- A row's list has at most `k` entries, and is empty or contained in the vertex and list of a
-- row of smaller rank.
private def RowOK (R : List Row) (k : ℕ) (r : Row) : Prop :=
  r.2.2.length ≤ k ∧ (r.2.2 = [] ∨ ∃ p ∈ R, p.2.1 < r.2.1 ∧ ∀ w ∈ r.2.2, w = p.1 ∨ w ∈ p.2.2)

-- Check the row keys against the positions in the supplied list, not a range built from
-- the binary input `n`.
private def Good (n : ℕ) (es : List (ℕ × ℕ)) (k : ℕ) (H : List ℕ) (R : List Row) : Prop :=
  WellFormed (n, es, k) ∧ R.length = n ∧ R.map (·.1) = List.range R.length ∧
    (∀ r ∈ R, RowOK R k r) ∧
    (∀ e ∈ es, e.2 ∈ bagAt R e.1 ∨ e.1 ∈ bagAt R e.2) ∧
    H.length = n ∧ 3 ≤ n ∧ (∀ r ∈ R, r.1 ∈ H) ∧ Closed es H

private theorem graph_adj {n K : ℕ} {es : List (ℕ × ℕ)} (u v : Fin n) :
    (Graph (n, es, K)).Adj u v ↔ u ≠ v ∧ edge es u v :=
  Iff.rfl

-- A list of length `m` containing `0, …, m - 1` has no repetition and no larger entry.
private theorem perm_range {H : List ℕ} {m : ℕ} (hl : H.length = m) (hc : ∀ v < m, v ∈ H) :
    H.Nodup ∧ ∀ x ∈ H, x < m := by
  have hsub : Finset.range m ⊆ H.toFinset := fun v hv =>
    List.mem_toFinset.mpr (hc v (Finset.mem_range.mp hv))
  have hle : H.toFinset.card ≤ (Finset.range m).card := by
    rw [Finset.card_range, ← hl]
    exact List.toFinset_card_le H
  have heq := Finset.eq_of_subset_of_card_le hsub hle
  refine ⟨?_, fun x hx => Finset.mem_range.mp (heq ▸ List.mem_toFinset.mpr hx)⟩
  have hcard : H.toFinset.card = H.length := by rw [← heq, Finset.card_range, hl]
  exact Multiset.toFinset_card_eq_card_iff_nodup.mp hcard

private theorem closed_iff {es : List (ℕ × ℕ)} (a : ℕ) (t : List ℕ) :
    Closed es (a :: t) ↔ (a :: t ++ [a]).IsChain (edge es) := by
  rw [List.isChain_cons_append_singleton_iff_forall₂, List.forall₂_iff_zip]
  simp only [Closed, List.tail_cons, List.headD_cons]
  exact ⟨fun ⟨h₁, h₂⟩ => ⟨h₁, fun h => h₂ _ h⟩, fun ⟨h₁, h₂⟩ => ⟨h₁, fun p hp => h₂ hp⟩⟩

/-! ### Soundness -/

private theorem edge_lt {n K : ℕ} {es : List (ℕ × ℕ)} (hwf : WellFormed (n, es, K)) {u v : ℕ}
    (h : edge es u v) : u < n ∧ v < n ∧ u ≠ v := by
  rcases h with h | h
  · exact ⟨(hwf.2 _ h).1, (hwf.2 _ h).2.1, (hwf.2 _ h).2.2.1⟩
  · exact ⟨(hwf.2 _ h).2.1, (hwf.2 _ h).1, fun e => (hwf.2 _ h).2.2.1 e.symm⟩

private theorem ham_sound {n k : ℕ} {es : List (ℕ × ℕ)} (hwf : WellFormed (n, es, k))
    {H : List ℕ} (hl : H.length = n) (h3 : 3 ≤ n) (hc : ∀ v < n, v ∈ H) (hcl : Closed es H) :
    ∃ (a : Fin n) (p : (Graph (n, es, k)).Walk a a), p.IsHamiltonianCycle := by
  classical
  obtain ⟨hnd, hlt⟩ := perm_range hl hc
  have hn0 : 0 < n := by omega
  let f : ℕ → Fin n := fun v => if h : v < n then ⟨v, h⟩ else ⟨0, hn0⟩
  have hf : ∀ v (h : v < n), f v = ⟨v, h⟩ := fun v h => by simp [f, h]
  have hne : H ≠ [] := by
    intro h
    rw [h, List.length_nil] at hl
    omega
  obtain ⟨a, t, rfl⟩ := List.exists_cons_of_ne_nil hne
  have hchain := (closed_iff a t).mp hcl
  have hadj : ∀ u v, edge es u v → (Graph (n, es, k)).Adj (f u) (f v) := by
    intro u v h
    obtain ⟨hu, hv, hne⟩ := edge_lt hwf h
    rw [hf u hu, hf v hv, graph_adj]
    exact ⟨fun e => hne (congrArg Fin.val e), h⟩
  have hperm : (t ++ [a]).Perm (a :: t) := List.perm_append_singleton a t
  have hG := SimpleGraph.IsHamiltonian.of_cyclic_list (Graph (n, es, k)) ((a :: t ++ [a]).map f)
    (by simp) (by simp) ((List.isChain_map f).mpr (hchain.imp fun _ _ h => hadj _ _ h)) ?_ ?_ ?_
  · exact hG (by simp only [Fintype.card_fin]; omega)
  · rw [List.cons_append, List.map_cons, List.tail_cons]
    refine List.Nodup.map_on (fun x hx y hy hxy => ?_) (hperm.nodup_iff.mpr hnd)
    have hx' := hlt x (hperm.subset hx)
    have hy' := hlt y (hperm.subset hy)
    rw [hf x hx', hf y hy'] at hxy
    exact congrArg Fin.val hxy
  · intro v
    rw [List.cons_append, List.map_cons, List.tail_cons]
    exact List.mem_map.mpr ⟨v.val, hperm.symm.subset (hc v.val v.2), by rw [hf v.val v.2]⟩
  · simp only [List.length_map, List.length_cons, List.length_append, List.length_nil] at hl ⊢
    omega

private theorem good_sound {n k : ℕ} {es : List (ℕ × ℕ)} {H : List ℕ} {R : List Row}
    (h : Good n es k H R) : HamiltonianWellFormed (n, es, k) ∧ TreewidthFeasible (n, es, k) := by
  classical
  obtain ⟨hwf, hRl, hkeys, hrow, hedge, hHl, h3, hcov, hcl⟩ := h
  rw [hRl] at hkeys
  have hkey : ∀ v (hv : v < n), (R[v]'(hRl ▸ hv)).1 = v := fun v hv => by
    have := congrArg (·[v]?) hkeys
    simp only [List.getElem?_map, List.getElem?_eq_getElem (hRl ▸ hv : v < R.length),
      List.getElem?_range hv, Option.map_some, Option.some.injEq] at this
    exact this
  have hmemR : ∀ v (hv : v < n), R[v]'(hRl ▸ hv) ∈ R := fun v hv => List.getElem_mem _
  refine ⟨(hamiltonianWellFormed_iff _).mpr ⟨hwf, ham_sound hwf hHl h3 (fun v hv => ?_) hcl⟩, ?_⟩
  · have := hcov _ (hmemR v hv)
    rwa [hkey v hv] at this
  · let d : Fin n → ℕ := fun u => (R[u.val]'(hRl ▸ u.2)).2.1
    let B : Fin n → Finset (Fin n) := fun u =>
      Finset.univ.filter fun w => w.val ∈ (R[u.val]'(hRl ▸ u.2)).2.2
    have hB : ∀ u w, w ∈ B u ↔ w.val ∈ (R[u.val]'(hRl ▸ u.2)).2.2 := fun u w => by simp [B]
    have hbag : ∀ u : Fin n, bagAt R u.val = (R[u.val]'(hRl ▸ u.2)).2.2 := fun u => by
      rw [bagAt, List.getD_eq_getElem]
    refine treewidthAtMost_of_rankedBags d B (fun u => ?_) (fun u v huv => ?_) (fun u => ?_)
    · refine le_trans ?_ ((List.toFinset_card_le _).trans (hrow _ (hmemR u u.2)).1)
      exact Finset.card_le_card_of_injOn Fin.val
        (fun w hw => List.mem_toFinset.mpr ((hB u w).mp hw)) (fun _ _ _ _ h => Fin.ext h)
    · rw [graph_adj] at huv
      have side : ∀ x y : Fin n, (x.val, y.val) ∈ es → y ∈ B x ∨ x ∈ B y := by
        intro x y hxy
        rcases hedge _ hxy with h | h
        · exact Or.inl ((hB x y).mpr (hbag x ▸ h))
        · exact Or.inr ((hB y x).mpr (hbag y ▸ h))
      rcases huv.2 with h | h
      · exact side u v h
      · exact (side v u h).symm
    · rcases (hrow _ (hmemR u u.2)).2 with h | ⟨p, hp, hlt, hsub⟩
      · left
        ext w
        simp [hB, h]
      · right
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hp
        have hjn : j < n := hRl ▸ hj
        refine ⟨⟨j, hjn⟩, hlt, fun w hw => ?_⟩
        rcases hsub _ ((hB u w).mp hw) with h | h
        · exact Finset.mem_insert.mpr (Or.inl (Fin.ext (h.trans (hkey j hjn))))
        · exact Finset.mem_insert_of_mem ((hB _ w).mpr h)

/-! ### Completeness -/

-- The endpoints of the edges, with repetitions.
private def ends (es : List (ℕ × ℕ)) : List ℕ := es.flatMap fun e => [e.1, e.2]

private theorem length_ends (es : List (ℕ × ℕ)) : (ends es).length = 2 * es.length := by
  induction es with
  | nil => rfl
  | cons e es ih => simp [ends] at ih ⊢; omega

-- The vertices after the start of a Hamiltonian cycle, read as numbers.
private theorem ham_complete {n k : ℕ} {es : List (ℕ × ℕ)} {a : Fin n}
    {p : (Graph (n, es, k)).Walk a a} (hp : p.IsHamiltonianCycle) :
    ∃ H : List ℕ, H.length = n ∧ 3 ≤ n ∧ (∀ v : Fin n, v.val ∈ H) ∧ Closed es H ∧
      H.length ≤ 2 * es.length := by
  classical
  have hnil := hp.isCycle.not_nil
  have hlen : p.length = n := by simpa using hp.length_eq
  have h3 : 3 ≤ n := hlen ▸ hp.isCycle.three_le_length
  have hTs : p.tail.support = p.support.tail := p.support_tail_of_not_nil hnil
  have hmem : ∀ v, v ∈ p.support.tail := fun v => hTs ▸ hp.isHamiltonian_tail.mem_support v
  have hnd : p.support.tail.Nodup := hTs ▸ hp.isHamiltonian_tail.isPath.support_nodup
  have hTl : p.support.tail.length = n := by
    rw [List.length_tail, SimpleGraph.Walk.length_support, hlen, Nat.add_sub_cancel]
  have hchain : (a :: p.support.tail).IsChain (Graph (n, es, k)).Adj := by
    rw [p.cons_tail_support]
    exact p.isChain_adj_support
  have hlast : (a :: p.support.tail).getLast? = some a := by
    rw [p.cons_tail_support, List.getLast?_eq_some_getLast p.support_ne_nil, p.getLast_support]
  obtain ⟨t0, t', hT⟩ := List.exists_cons_of_ne_nil (show p.support.tail ≠ [] by
    intro h; rw [h, List.length_nil] at hTl; omega)
  rw [hT] at hchain hlast hmem hnd hTl
  -- The cycle closed at its first vertex after `a`.
  have hchain' : (t0 :: t' ++ [t0]).IsChain (Graph (n, es, k)).Adj := by
    obtain ⟨hat, ht⟩ := List.isChain_cons_cons.mp hchain
    refine List.isChain_append.mpr ⟨ht, List.isChain_singleton _, fun x hx y hy => ?_⟩
    simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
    subst hy
    have hx' : x = a := by
      rw [List.getLast?_cons_cons] at hlast
      rw [hlast] at hx
      exact (Option.some.inj hx).symm
    rw [hx']
    exact hat
  have hedge : ∀ u v : Fin n, (Graph (n, es, k)).Adj u v → edge es u.val v.val :=
    fun u v h => ((graph_adj u v).mp h).2
  refine ⟨(t0 :: t').map Fin.val, by simpa using hTl, h3, fun v => List.mem_map_of_mem (hmem v),
    ?_, ?_⟩
  · rw [List.map_cons, closed_iff]
    have := (List.isChain_map Fin.val).mpr (hchain'.imp fun _ _ h => hedge _ _ h)
    simpa using this
  · have hsub : (t0 :: t').map Fin.val ⊆ ends es := by
      intro v hv
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hv
      have hadj : ∃ w, (Graph (n, es, k)).Adj u w := by
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hu
        have hl : i + 1 < (t0 :: t' ++ [t0]).length := by
          simp only [List.length_append, List.length_cons, List.length_nil] at hi ⊢
          omega
        have := List.isChain_iff_getElem.mp hchain' i hl
        rw [List.getElem_append_left hi] at this
        exact ⟨_, this⟩
      obtain ⟨w, hw⟩ := hadj
      rcases ((graph_adj u w).mp hw).2 with h | h
      · exact List.mem_flatMap.mpr ⟨_, h, by simp⟩
      · exact List.mem_flatMap.mpr ⟨_, h, by simp⟩
    rw [← length_ends]
    exact List.Nodup.length_le_of_subset (hnd.map Fin.val_injective) hsub

-- A list of at most `n` vertices below `n` takes at most `n * (2 * n + 1)` bits.
-- Allow two more framed numbers per row for a vertex and its rank.
open Polynomial in
private noncomputable def bound : Polynomial ℕ :=
  let vertices := X * (C 2 * X + 1)
  let row := C 4 * X + C 2 + vertices
  C 2 * vertices + 1 + X * (C 2 * row + 1)

private theorem cert_size {n k : ℕ} {es : List (ℕ × ℕ)} {H : List ℕ} {R : List Row}
    (hn : n ≤ 2 * es.length) (hHl : H.length = n) (hHb : ∀ v ∈ H, v < n) (hRl : R.length = n)
    (hRb : ∀ r ∈ R, r.1 < n ∧ r.2.1 ≤ n ∧ r.2.2.length ≤ n ∧ ∀ w ∈ r.2.2, w < n) :
    (bitEncode (H, R)).length ≤ bound.eval (bitEncode (n, es, k)).length := by
  have hnL : n ≤ (bitEncode (n, es, k)).length := by
    simp only [length_bitEncode_prod]
    have := length_le_length_bitEncode es
    omega
  have hHe := bounded_nat_list_encode_length_le H n hHl.le hHb
  have hrow : ∀ r ∈ R, (bitEncode r).length ≤ 4 * n + 2 + n * (2 * n + 1) := by
    intro r hr
    obtain ⟨h1, h2, h3, h4⟩ := hRb r hr
    have hB := bounded_nat_list_encode_length_le _ n h3 h4
    rw [length_bitEncode_prod, length_bitEncode_prod, BinaryNatEncoding.length_bitEncode,
      BinaryNatEncoding.length_bitEncode]
    have := size_le_self r.1
    have := size_le_self r.2.1
    omega
  have hRe := length_bitEncode_list_le hrow
  rw [hRl] at hRe
  rw [length_bitEncode_prod]
  refine (Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hHe) 1) hRe).trans ?_
  simp only [bound, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_add,
    Polynomial.eval_X, Polynomial.eval_one]
  gcongr

private theorem good_complete {n k : ℕ} {es : List (ℕ × ℕ)}
    (hw : HamiltonianWellFormed (n, es, k)) (hf : TreewidthFeasible (n, es, k)) :
    ∃ H R, Good n es k H R ∧
      (bitEncode (H, R)).length ≤ bound.eval (bitEncode (n, es, k)).length := by
  classical
  obtain ⟨hwf, a, p, hp⟩ := (hamiltonianWellFormed_iff _).mp hw
  obtain ⟨H, hHl, h3, hHc, hcl, hHle⟩ := ham_complete hp
  obtain ⟨d, B, hd, hBk, hBe, hBp⟩ := TreewidthAtMost.rankedBags hf
  let row : Fin n → Row := fun v => (v.val, d v, (B v).toList.map Fin.val)
  let R : List Row := List.ofFn row
  have hRl : R.length = n := List.length_ofFn
  have hmemR : ∀ r ∈ R, ∃ v, r = row v := fun r hr => by
    obtain ⟨v, rfl⟩ := List.mem_ofFn.mp hr
    exact ⟨v, rfl⟩
  have hbag : ∀ v : Fin n, bagAt R v.val = (B v).toList.map Fin.val := fun v => by
    rw [bagAt, List.getD_eq_getElem _ _ (by simp [R]), List.getElem_ofFn]
  have hmemB : ∀ v w : Fin n, w.val ∈ (B v).toList.map Fin.val ↔ w ∈ B v := fun v w => by
    simp only [List.mem_map, Finset.mem_toList]
    exact ⟨fun ⟨x, hx, he⟩ => Fin.ext he ▸ hx, fun h => ⟨w, h, rfl⟩⟩
  have hHlt := (perm_range hHl fun v hv => hHc ⟨v, hv⟩).2
  refine ⟨H, R, ⟨hwf, hRl, ?_, ?_, ?_, hHl, h3, ?_, hcl⟩,
    cert_size (hHl.ge.trans hHle) hHl hHlt hRl ?_⟩
  · apply List.ext_getElem (by simp)
    intro i h₁ h₂
    simp [R, row]
  · intro r hr
    obtain ⟨v, rfl⟩ := hmemR r hr
    refine ⟨by simpa [row] using hBk v, ?_⟩
    rcases hBp v with h | ⟨q, hq, hsub⟩
    · left
      simp [row, h]
    · right
      refine ⟨row q, List.mem_ofFn.mpr ⟨q, rfl⟩, hq, fun w hw => ?_⟩
      obtain ⟨w', hw', rfl⟩ := List.mem_map.mp hw
      rcases Finset.mem_insert.mp (hsub (Finset.mem_toList.mp hw')) with h | h
      · left; rw [h]
      · right; exact (hmemB q w').mpr h
  · intro e he
    obtain ⟨h1, h2, hne, -⟩ := hwf.2 e he
    have hadj : (Graph (n, es, k)).Adj ⟨e.1, h1⟩ ⟨e.2, h2⟩ :=
      ⟨fun h => hne (congrArg Fin.val h), Or.inl he⟩
    rw [hbag ⟨e.1, h1⟩, hbag ⟨e.2, h2⟩]
    rcases hBe _ _ hadj with h | h
    · exact Or.inl ((hmemB _ ⟨e.2, h2⟩).mpr h)
    · exact Or.inr ((hmemB _ ⟨e.1, h1⟩).mpr h)
  · intro r hr
    obtain ⟨v, rfl⟩ := hmemR r hr
    exact hHc v
  · intro r hr
    obtain ⟨v, rfl⟩ := hmemR r hr
    refine ⟨v.2, hd v, ?_, ?_⟩
    · simpa [row] using Finset.card_le_univ (B v)
    · intro w hw
      obtain ⟨w', -, rfl⟩ := List.mem_map.mp hw
      exact w'.2

/-! ### Polynomial-time verification and membership -/

-- The proposed cyclic ordering and the ranked bags, one row per vertex in vertex order.
private abbrev Certificate := List ℕ × List Row

private def check (z : TreewidthInstance × Certificate) : Bool :=
  letI : Decidable (Good z.1.1 z.1.2.1 z.1.2.2 z.2.1 z.2.2) := by
    unfold Good WellFormed RowOK Closed edge
    infer_instance
  decide (Good z.1.1 z.1.2.1 z.1.2.2 z.2.1 z.2.2)

attribute [local fun_prop] PolyRaw.le PolyRaw.zip in
private theorem checkPoly : PolyRaw check := by
  unfold check
  simp only [Good, WellFormed, RowOK, Closed, edge, bagAt, ← List.dedup_eq_self, ne_eq,
    List.decide_forall_mem, List.decide_exists_mem, Bool.decide_and, Bool.decide_or, decide_not,
    ← List.drop_one]
  fun_prop

/-- **TREEWIDTH on Hamiltonian graphs belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem treewidthHamiltonian_mem_NP :
    treewidthHamiltonianDec ∈ Cslib.Complexity.NP := by
  classical
  have cn := polyCanonical_nat
  have dn := polyDecodable_nat
  have ce := polyCanonical_list (polyCanonical_prod cn cn)
  have de := polyDecodable_list (polyDecodable_prod dn dn)
  have cl := polyCanonical_list cn
  have dl := polyDecodable_list dn
  have cr := polyCanonical_prod cn (polyCanonical_prod cn cl)
  have dr := polyDecodable_prod dn (polyDecodable_prod dn dl)
  refine mem_NP_of_polyRaw (P := fun i => HamiltonianWellFormed i ∧ TreewidthFeasible i)
    (polyCanonical_prod cn (polyCanonical_prod ce cn))
    (polyDecodable_prod dn (polyDecodable_prod de dn))
    (polyCanonical_prod cl (polyCanonical_list cr))
    (polyDecodable_prod dl (polyDecodable_list dr))
    (fun x => ?_) checkPoly (fun i c h => ?_) bound (fun i hg => ?_)
  · cases hx : bitDecode (α := TreewidthInstance) x <;> simp [treewidthHamiltonianDec, hx]
  · simp only [check, decide_eq_true_eq] at h
    exact good_sound h
  · obtain ⟨n, es, k⟩ := i
    obtain ⟨H, R, hgood, hsize⟩ := good_complete hg.1 hg.2
    exact ⟨(H, R), by simpa only [check, decide_eq_true_eq] using hgood, hsize⟩

end MetaMathlibExt.Complexity.NPComplete.TreewidthHamiltonian
