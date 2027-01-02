/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MaxCutCographsWeightsOneTwoDefs
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.MaxCutSatDecPolyManyOneRedMaxCut
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import MathlibExt.Computability.TuringMachine.Composition

/-!
# SAT reduces to MAX CUT for cographs with edge weights 1 and 2

The reduction composes the reduction from SAT to MAXIMUM CUT with a map from MAXIMUM CUT.

Let a well-formed MAXIMUM CUT instance have the vertices `0, …, n - 1`, the edges `E` and the bound
`K`. Let `W` be the list of `n` and the different endpoints of the edges, and `q ≥ 1` its length.
The number `n` is not an endpoint; it only makes `q` positive. The map writes the complete graph on
the `2 q` positions `0, …, 2 q - 1`, with the bound `q ^ 2 + K`, which is positive. The edge between
two positions below `q` whose entries of `W` are joined by an edge in `E` has weight `2`, and every
other edge has weight `1`. A complete graph has no induced path on four vertices.

A set `S` of `s` positions cuts `s (2 q - s)` edges of the complete graph, so the weight of its cut
is `s (2 q - s)` plus the number of cut edges of weight `2`. The first summand is at most `q ^ 2`,
with equality for `s = q`.

* If the weight is at least `q ^ 2 + K`, then `S` cuts at least `K` edges of weight `2`. The
  vertices of the given graph at the positions in `S` below `q` cut at least `K` edges of `E`.
* From a set `T` that cuts at least `K` edges of `E`, take the positions below `q` whose entry of
  `W` is in `T`, say `s` of them, and add the first `q - s` positions from `q` on. This set has `q`
  positions, so the weight of its cut is at least `q ^ 2 + K`.

A decoded MAXIMUM CUT instance that is not well formed, and a bit string that does not decode, are
sent to the instance `rejected` with bound `0`, which is malformed.

Source: M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of
NP-Completeness*, W. H. Freeman (1979), problem [ND16] MAX CUT, p. 210; D. S. Johnson, "The
NP-completeness column: an ongoing guide", J. Algorithms 8 (1987), 438-448 (both not read;
unverified), for the NP-hardness; the map is derived here.
-/

namespace MetaMathlibExt.Complexity.NPComplete.MaxCutCographsWeightsOneTwo

open BitstringEncoding Finset
open Cslib.Complexity.PolynomialEncoding FrameLoop
open MaxCut (MaxCutInstance MaxCutFeasible)

private abbrev Inst := MaxCutCographsWeightsOneTwoInstance

/-- The positions `a` and `b` of `W`, for `a < b`, carry the endpoints of an edge in `E`. The bound
`b < W.length` leaves out the added positions. -/
private def Joined (E : List (ℕ × ℕ)) (W : List ℕ) (a b : ℕ) : Prop :=
  b < W.length ∧ ((W.getD a 0, W.getD b 0) ∈ E ∨ (W.getD b 0, W.getD a 0) ∈ E)

private instance (E : List (ℕ × ℕ)) (W : List ℕ) (a b : ℕ) : Decidable (Joined E W a b) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- The weighted edges of the complete graph on `2 * W.length` positions. -/
private def entries (E : List (ℕ × ℕ)) (W : List ℕ) : List (ℕ × ℕ × ℕ) :=
  (List.range (2 * W.length)).flatMap fun a =>
    ((List.range (2 * W.length)).filter fun b => decide (a < b)).map fun b =>
      (a, b, if Joined E W a b then 2 else 1)

/-- The instance written for the edges `E`, the vertex list `W` and the bound `K`. -/
private def build (E : List (ℕ × ℕ)) (W : List ℕ) (K : ℕ) : Inst :=
  (2 * W.length, entries E W, W.length * W.length + K)

section Build

variable {E : List (ℕ × ℕ)} {W : List ℕ} {K : ℕ}

private theorem mem_entries {e : ℕ × ℕ × ℕ} : e ∈ entries E W ↔
    e.1 < e.2.1 ∧ e.2.1 < 2 * W.length ∧ e.2.2 = if Joined E W e.1 e.2.1 then 2 else 1 := by
  obtain ⟨a, b, w⟩ := e
  simp only [entries, List.mem_flatMap, List.mem_range, List.mem_map, List.mem_filter,
    decide_eq_true_eq, Prod.mk.injEq]
  constructor
  · rintro ⟨a', ha, b', ⟨hb, hab⟩, rfl, rfl, rfl⟩
    exact ⟨hab, hb, rfl⟩
  · rintro ⟨hab, hb, hw⟩
    exact ⟨a, by omega, b, ⟨hb, hab⟩, rfl, rfl, hw.symm⟩

private theorem nodup_entries : (entries E W).Nodup := by
  refine List.nodup_flatMap.2 ⟨fun a _ => ?_, ?_⟩
  · exact (List.nodup_range.filter _).map fun b c h => (Prod.ext_iff.1 (Prod.ext_iff.1 h).2).1
  · refine List.nodup_range.pairwise_of_forall_ne fun a _ b _ hab => ?_
    intro x hx hx'
    simp only [List.mem_map] at hx hx'
    obtain ⟨v, -, rfl⟩ := hx
    obtain ⟨w, -, h⟩ := hx'
    exact hab (Prod.ext_iff.1 h).1.symm

private theorem mem_edges {a b : ℕ} : (a, b) ∈ edges (build E W K) ↔ a < b ∧ b < 2 * W.length := by
  simp only [edges, build, List.mem_map, Prod.mk.injEq]
  constructor
  · rintro ⟨e, he, rfl, rfl⟩
    exact ⟨(mem_entries.1 he).1, (mem_entries.1 he).2.1⟩
  · rintro ⟨h1, h2⟩
    exact ⟨(a, b, if Joined E W a b then 2 else 1), mem_entries.2 ⟨h1, h2, rfl⟩, rfl, rfl⟩

private theorem wellFormed_build (hW : 0 < W.length) : WellFormed (build E W K) := by
  refine ⟨⟨?_, fun e he => ?_⟩, fun e he => ?_, ?_, Nat.add_pos_left (Nat.mul_pos hW hW) _⟩
  · refine nodup_entries.map_on fun e he f hf h => ?_
    have h1 := (mem_entries.1 he).2.2
    have h2 := (mem_entries.1 hf).2.2
    simp only [Prod.mk.injEq] at h
    rw [h.1, h.2, ← h2] at h1
    exact Prod.ext h.1 (Prod.ext h.2 h1)
  · have h := mem_edges.1 he
    refine ⟨h.1.trans h.2, h.2, h.1.ne, fun h' => ?_⟩
    exact lt_asymm h.1 (mem_edges.1 h').1
  · rw [(mem_entries.1 he).2.2]
    split_ifs <;> simp
  · rintro ⟨f⟩
    have hadj : ∀ {a b : Fin (build E W K).1}, a ≠ b → (Graph (build E W K)).Adj a b := by
      intro a b hab
      refine (SimpleGraph.fromRel_adj _ _ _).2 ⟨hab, ?_⟩
      rw [mem_edges, mem_edges]
      have ha : (a : ℕ) < 2 * W.length := a.2
      have hb : (b : ℕ) < 2 * W.length := b.2
      have := Fin.val_ne_of_ne hab
      omega
    have h := f.map_rel_iff.1 (hadj (f.injective.ne (show (0 : Fin 4) ≠ 2 by decide)))
    simp [SimpleGraph.pathGraph_adj] at h

/-! ### The weight of a cut -/

/-- The pairs `a < b` below `N` with exactly one of `a` and `b` in `S`. -/
private def pairs (N : ℕ) (S : Finset ℕ) : Finset (ℕ × ℕ) :=
  {p ∈ range N ×ˢ range N | p.1 < p.2 ∧ (p.1 ∈ S ↔ p.2 ∉ S)}

private theorem card_pairs {N : ℕ} {S : Finset ℕ} (hS : S ⊆ range N) :
    #(pairs N S) = #S * (N - #S) := by
  classical
  rw [← card_range N, ← card_sdiff_of_subset hS, card_range, ← card_product]
  refine card_nbij' (fun p => if p.1 ∈ S then p else (p.2, p.1))
    (fun p => if p.1 < p.2 then p else (p.2, p.1)) ?_ ?_ ?_ ?_
  · rintro ⟨a, b⟩ h
    simp only [pairs, coe_filter, mem_product, mem_range, Set.mem_ofPred_eq] at h
    by_cases ha : a ∈ S
    · simp only [ha, ite_true, coe_product, Set.mem_prod, mem_coe, mem_sdiff, mem_range]
      exact ⟨trivial, h.1.2, h.2.2.1 ha⟩
    · have hb : b ∈ S := by
        by_contra hb
        exact ha (h.2.2.2 hb)
      simp only [ha, ite_false, coe_product, Set.mem_prod, mem_coe, mem_sdiff, mem_range]
      exact ⟨hb, h.1.1, not_false⟩
  · rintro ⟨a, b⟩ h
    simp only [coe_product, Set.mem_prod, mem_coe, mem_sdiff, mem_range] at h
    have ha := mem_range.1 (hS h.1)
    have hab : a ≠ b := fun he => h.2.2 (he ▸ h.1)
    simp only [pairs, coe_filter, mem_product, mem_range, Set.mem_ofPred_eq]
    split_ifs with hlt
    · exact ⟨⟨ha, h.2.1⟩, hlt, by simp [h.1, h.2.2]⟩
    · exact ⟨⟨h.2.1, ha⟩, by simp only at hlt ⊢; omega, by simp [h.1, h.2.2]⟩
  · rintro ⟨a, b⟩ h
    simp only [pairs, coe_filter, mem_product, mem_range, Set.mem_ofPred_eq] at h
    by_cases ha : a ∈ S
    · simp [ha, h.2.1]
    · simp [ha, h.2.1.not_gt]
  · rintro ⟨a, b⟩ h
    simp only [coe_product, Set.mem_prod, mem_coe, mem_sdiff, mem_range] at h
    by_cases hab : a < b
    · simp [hab, h.1]
    · simp [hab, h.2.2]

/-- The test that exactly one of `a` and `b` is in `S`. -/
private def crosses (S : Finset ℕ) (a b : ℕ) : Bool := decide (a ∈ S ↔ b ∉ S)

private theorem weight_eq {S : Finset ℕ} (hS : S ⊆ range (2 * W.length)) :
    (((entries E W).filter fun e => crosses S e.1 e.2.1).map fun e => e.2.2).sum =
      #S * (2 * W.length - #S) + #{p ∈ pairs (2 * W.length) S | Joined E W p.1 p.2} := by
  classical
  have himg : ((entries E W).filter fun e => crosses S e.1 e.2.1).toFinset =
      (pairs (2 * W.length) S).image fun p =>
        (p.1, p.2, if Joined E W p.1 p.2 then 2 else 1) := by
    ext ⟨a, b, w⟩
    simp only [List.mem_toFinset, List.mem_filter, mem_entries, crosses, decide_eq_true_eq, pairs,
      mem_image, mem_filter, mem_product, mem_range, Prod.mk.injEq, Prod.exists]
    constructor
    · rintro ⟨⟨h1, h2, h3⟩, h4⟩
      exact ⟨a, b, ⟨⟨h1.trans h2, h2⟩, h1, h4⟩, rfl, rfl, h3.symm⟩
    · rintro ⟨a', b', ⟨⟨h1, h2⟩, h3, h4⟩, rfl, rfl, h5⟩
      exact ⟨⟨h3, h2, h5.symm⟩, h4⟩
  rw [← List.sum_toFinset _ (nodup_entries.filter _), himg, sum_image, ← card_pairs hS,
    card_filter, card_eq_sum_ones, ← sum_add_distrib]
  · exact sum_congr rfl fun p _ => by dsimp only; split_ifs <;> rfl
  · intro p _ q _ h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext h.1 h.2.1

private theorem feasible_iff : MaxCutCographsWeightsOneTwoFeasible (build E W K) ↔
    ∃ S ⊆ range (2 * W.length), W.length * W.length + K ≤
      #S * (2 * W.length - #S) + #{p ∈ pairs (2 * W.length) S | Joined E W p.1 p.2} := by
  have hc : ∀ (S : Finset ℕ) (a b : ℕ),
      (a ∈ S ∧ b ∉ S ∨ a ∉ S ∧ b ∈ S) ↔ crosses S a b = true := fun S a b => by
    rw [crosses, decide_eq_true_eq]
    tauto
  constructor
  · rintro ⟨S, hS, cut, hsub, hK, hcut⟩
    have hS' : S ⊆ range (2 * W.length) := fun v hv => mem_range.2 (hS v hv)
    refine ⟨S, hS', hK.trans ?_⟩
    rw [← weight_eq hS']
    refine List.Sublist.sum_le_sum (List.Sublist.map _ ?_) fun _ _ => Nat.zero_le _
    have h := hsub.filter fun e => crosses S e.1 e.2.1
    rwa [List.filter_eq_self.2 fun e he => (hc S _ _).1 (hcut e he)] at h
  · rintro ⟨S, hS, hK⟩
    refine ⟨S, fun v hv => mem_range.1 (hS hv), _, List.filter_sublist, ?_, fun e he =>
      (hc S _ _).2 (List.mem_filter.1 he).2⟩
    exact hK.trans (weight_eq hS).ge

/-! ### Edges of the given graph as pairs of positions -/

private theorem card_joined {T S : Finset ℕ} (hE : E.Nodup) (hrev : ∀ e ∈ E, (e.2, e.1) ∉ E)
    (hne : ∀ e ∈ E, e.1 ≠ e.2) (hWn : W.Nodup) (hWE : ∀ e ∈ E, e.1 ∈ W ∧ e.2 ∈ W)
    (hTS : ∀ e ∈ E, ∀ a < W.length, W.getD a 0 = e.1 ∨ W.getD a 0 = e.2 →
      (W.getD a 0 ∈ T ↔ a ∈ S)) :
    #{p ∈ pairs (2 * W.length) S | Joined E W p.1 p.2} =
      (E.filter fun e => crosses T e.1 e.2).length := by
  classical
  have inj : ∀ {a b : ℕ}, a < W.length → b < W.length → W.getD a 0 = W.getD b 0 → a = b := by
    intro a b ha hb h
    rw [List.getD_eq_getElem _ _ ha, List.getD_eq_getElem _ _ hb] at h
    exact hWn.getElem_inj_iff.1 h
  have idx : ∀ {x}, x ∈ W → ∃ a < W.length, W.getD a 0 = x := fun {x} hx => by
    obtain ⟨a, ha, h⟩ := List.mem_iff_getElem.1 hx
    exact ⟨a, ha, by rw [List.getD_eq_getElem _ _ ha, h]⟩
  rw [← List.toFinset_card_of_nodup (hE.filter _)]
  refine card_bij (fun p _ => if (W.getD p.1 0, W.getD p.2 0) ∈ E then (W.getD p.1 0, W.getD p.2 0)
    else (W.getD p.2 0, W.getD p.1 0)) ?_ ?_ ?_
  · rintro ⟨a, b⟩ h
    simp only [pairs, mem_filter, mem_product, mem_range] at h
    obtain ⟨⟨-, hab, hcr⟩, hb, hj⟩ := h
    have ha := hab.trans hb
    rw [List.mem_toFinset, List.mem_filter]
    dsimp only
    split_ifs with h1
    · have h2 := hTS _ h1 a ha (Or.inl rfl)
      have h3 := hTS _ h1 b hb (Or.inr rfl)
      exact ⟨h1, by rw [crosses, decide_eq_true_eq]; dsimp only; rw [h2, h3]; exact hcr⟩
    · have h4 := hj.resolve_left h1
      have h2 := hTS _ h4 a ha (Or.inr rfl)
      have h3 := hTS _ h4 b hb (Or.inl rfl)
      exact ⟨h4, by rw [crosses, decide_eq_true_eq]; dsimp only; rw [h2, h3]; tauto⟩
  · rintro ⟨a, b⟩ h ⟨a', b'⟩ h' he
    simp only [pairs, mem_filter, mem_product, mem_range] at h h'
    have ha := h.1.2.1.trans h.2.1
    have ha' := h'.1.2.1.trans h'.2.1
    have hkey : (W.getD a 0 = W.getD a' 0 ∧ W.getD b 0 = W.getD b' 0) ∨
        (W.getD a 0 = W.getD b' 0 ∧ W.getD b 0 = W.getD a' 0) := by
      dsimp only at he
      split_ifs at he <;> simp only [Prod.mk.injEq] at he <;> tauto
    rcases hkey with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [inj ha ha' h1, inj h.2.1 h'.2.1 h2]
    · have h3 := inj ha h'.2.1 h1
      have h4 := inj h.2.1 ha' h2
      omega
  · rintro ⟨x, y⟩ h
    rw [List.mem_toFinset, List.mem_filter, crosses, decide_eq_true_eq] at h
    obtain ⟨hxy, hcr⟩ := h
    obtain ⟨a, ha, hax⟩ := idx (hWE _ hxy).1
    obtain ⟨b, hb, hby⟩ := idx (hWE _ hxy).2
    dsimp only at hax hby hcr
    have h2 := hTS _ hxy a ha (Or.inl hax)
    have h3 := hTS _ hxy b hb (Or.inr hby)
    rw [hax] at h2
    rw [hby] at h3
    rw [h2, h3] at hcr
    have hab : a ≠ b := fun he => hne _ hxy (by rw [← hax, ← hby, he])
    rcases lt_or_gt_of_ne hab with hlt | hlt
    · refine ⟨(a, b), ?_, by simp only [hax, hby, hxy, ite_true]⟩
      simp only [pairs, mem_filter, mem_product, mem_range]
      exact ⟨⟨⟨by omega, by omega⟩, hlt, hcr⟩, hb, Or.inl (by rwa [hax, hby])⟩
    · refine ⟨(b, a), ?_, by simp only [hax, hby, hrev _ hxy, ite_false]⟩
      simp only [pairs, mem_filter, mem_product, mem_range]
      exact ⟨⟨⟨by omega, by omega⟩, hlt, by tauto⟩, ha, Or.inr (by rwa [hax, hby])⟩

end Build

private theorem maxCut_iff {i : MaxCutInstance} : MaxCutFeasible i ↔
    ∃ T : Finset ℕ, (∀ v ∈ T, v < i.1) ∧
      i.2.2 ≤ (i.2.1.filter fun e => crosses T e.1 e.2).length := by
  have hc : ∀ (S : Finset ℕ) (a b : ℕ),
      (a ∈ S ∧ b ∉ S ∨ a ∉ S ∧ b ∈ S) ↔ crosses S a b = true := fun S a b => by
    rw [crosses, decide_eq_true_eq]
    tauto
  constructor
  · rintro ⟨T, hT, cut, hsub, hK, hcut⟩
    refine ⟨T, hT, hK.trans (List.Sublist.length_le ?_)⟩
    have h := hsub.filter fun e => crosses T e.1 e.2
    rwa [List.filter_eq_self.2 fun e he => (hc T _ _).1 (hcut e he)] at h
  · rintro ⟨T, hT, hK⟩
    exact ⟨T, hT, _, List.filter_sublist, hK, fun e he => (hc T _ _).2 (List.mem_filter.1 he).2⟩

/-- The number `n` of the instance, followed by the different endpoints of its edges. -/
private def vertices (i : MaxCutInstance) : List ℕ :=
  i.1 :: (i.2.1.map Prod.fst ++ i.2.1.map Prod.snd).dedup

private theorem build_correct {i : MaxCutInstance} (hw : MaxCut.WellFormed i) :
    MaxCutCographsWeightsOneTwoFeasible (build i.2.1 (vertices i) i.2.2) ↔ MaxCutFeasible i := by
  classical
  obtain ⟨n, E, K⟩ := i
  have hlt : ∀ e ∈ E, e.1 < n ∧ e.2 < n := fun e he => ⟨(hw.2 e he).1, (hw.2 e he).2.1⟩
  have hWE : ∀ e ∈ E, e.1 ∈ vertices (n, E, K) ∧ e.2 ∈ vertices (n, E, K) := fun e he => by
    simp only [vertices, List.mem_cons, List.mem_dedup, List.mem_append, List.mem_map]
    exact ⟨Or.inr (Or.inl ⟨e, he, rfl⟩), Or.inr (Or.inr ⟨e, he, rfl⟩)⟩
  have hWn : (vertices (n, E, K)).Nodup := by
    refine List.nodup_cons.2 ⟨fun h => ?_, List.nodup_dedup _⟩
    simp only [List.mem_dedup, List.mem_append, List.mem_map] at h
    rcases h with ⟨e, he, h⟩ | ⟨e, he, h⟩
    · exact (hlt e he).1.ne h
    · exact (hlt e he).2.ne h
  have hcount := fun T S => card_joined (E := E) (T := T) (S := S) hw.1
    (fun e he => (hw.2 e he).2.2.2) (fun e he => (hw.2 e he).2.2.1) hWn hWE
  rw [feasible_iff, maxCut_iff]
  dsimp only
  generalize vertices (n, E, K) = W at hWE hWn hcount ⊢
  have inj : ∀ {a b : ℕ}, a < W.length → b < W.length → W.getD a 0 = W.getD b 0 → a = b := by
    intro a b ha hb h
    rw [List.getD_eq_getElem _ _ ha, List.getD_eq_getElem _ _ hb] at h
    exact hWn.getElem_inj_iff.1 h
  constructor
  · rintro ⟨S, hS, hK⟩
    refine ⟨((S ∩ range W.length).image fun a => W.getD a 0).filter (· < n),
      fun v hv => (mem_filter.1 hv).2, ?_⟩
    rw [← hcount _ S fun e he a ha h => ?_]
    · have hs : #S ≤ 2 * W.length := by simpa using card_le_card hS
      obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le hs
      have : #S * (2 * W.length - #S) ≤ W.length * W.length := by
        rw [ht, Nat.add_sub_cancel_left]
        nlinarith [sq_nonneg ((#S : ℤ) - t)]
      omega
    · have hn : W.getD a 0 < n := by
        rcases h with h | h
        exacts [h ▸ (hlt e he).1, h ▸ (hlt e he).2]
      simp only [mem_filter, mem_image, mem_inter, mem_range]
      constructor
      · rintro ⟨⟨b, ⟨hb, hb'⟩, h'⟩, -⟩
        exact inj hb' ha h' ▸ hb
      · exact fun haS => ⟨⟨a, ⟨haS, ha⟩, rfl⟩, hn⟩
  · rintro ⟨T, hT, hK⟩
    set S₀ := {a ∈ range W.length | W.getD a 0 ∈ T} with hS₀
    have hsub : S₀ ⊆ range W.length := filter_subset _ _
    have hcard : #S₀ ≤ W.length := by simpa using card_le_card hsub
    set R := (range (W.length - #S₀)).image (W.length + ·) with hR
    have hRcard : #R = W.length - #S₀ := by
      rw [hR, card_image_of_injective _ (add_right_injective _), card_range]
    have hdisj : Disjoint S₀ R := disjoint_left.2 fun a ha ha' => by
      obtain ⟨b, -, rfl⟩ := mem_image.1 ha'
      have := mem_range.1 (hsub ha)
      omega
    refine ⟨S₀ ∪ R, union_subset (fun a ha => mem_range.2 ?_) (fun a ha => mem_range.2 ?_), ?_⟩
    · have := mem_range.1 (hsub ha)
      omega
    · obtain ⟨b, hb, rfl⟩ := mem_image.1 ha
      have := mem_range.1 hb
      omega
    · have hc : #(S₀ ∪ R) = W.length := by
        rw [card_union_of_disjoint hdisj, hRcard]
        omega
      rw [hcount T _ fun e he a ha h => ?_, hc, two_mul, Nat.add_sub_cancel]
      · exact Nat.add_le_add_left hK _
      · simp only [mem_union, hS₀, mem_filter, mem_range, ha, true_and]
        refine ⟨Or.inl, fun h' => h'.resolve_right fun haR => ?_⟩
        obtain ⟨b, -, rfl⟩ := mem_image.1 haR
        omega

/-! ### The reduction -/

/-- The test that a MAXIMUM CUT instance is well formed. -/
private def ready (i : MaxCutInstance) : Bool :=
  decide (i.2.1.dedup = i.2.1) && i.2.1.all fun e =>
    decide (e.1 < i.1) && (decide (e.2 < i.1) &&
      (!decide (e.1 = e.2) && !decide ((e.2, e.1) ∈ i.2.1)))

private theorem ready_iff (i : MaxCutInstance) : ready i = true ↔ MaxCut.WellFormed i := by
  simp [ready, MaxCut.WellFormed, List.dedup_eq_self]

/-- A malformed instance: its bound is `0`. -/
private def rejected : Inst := (0, [], 0)

/-- The image of an instance: the instance `build` if the test `ready` holds, and `rejected` if it
fails. -/
private def convert (i : MaxCutInstance) : Inst :=
  if ready i then build i.2.1 (vertices i) i.2.2 else rejected

private theorem polyConvert : PolyRaw convert := by
  have hready : PolyRaw ready := by
    unfold ready
    fun_prop
  refine PolyRaw.ite hready ?_ (PolyRaw.const rejected)
  have hE : PolyRaw fun i : MaxCutInstance => i.2.1 := PolyRaw.snd.comp PolyRaw.fst
  have hW : PolyRaw vertices := by
    refine PolyRaw.fst.cons (PolyRaw.append ?_ ?_).dedup_comp
    · exact PolyRaw.listMap hE (PolyRaw.snd.comp PolyRaw.fst)
    · exact PolyRaw.listMap hE (PolyRaw.snd.comp PolyRaw.snd)
  have hR : PolyRaw fun z : List (ℕ × ℕ) × List ℕ × ℕ => List.range (2 * z.2.1.length) := by
    have h : PolyRaw fun z : List (ℕ × ℕ) × List ℕ × ℕ => z.2.1 := PolyRaw.snd.comp PolyRaw.fst
    refine (h.append h).range_length_comp.congr fun z => ?_
    rw [List.length_append, two_mul]
  have hb : PolyRaw fun z : List (ℕ × ℕ) × List ℕ × ℕ => build z.1 z.2.1 z.2.2 := by
    have hE' : PolyRaw fun z : List (ℕ × ℕ) × List ℕ × ℕ => z.1 := PolyRaw.fst
    have hW' : PolyRaw fun z : List (ℕ × ℕ) × List ℕ × ℕ => z.2.1 := PolyRaw.snd.comp PolyRaw.fst
    have hK' : PolyRaw fun z : List (ℕ × ℕ) × List ℕ × ℕ => z.2.2 := PolyRaw.snd.comp PolyRaw.snd
    have hJ : PolyRaw fun y : ((List (ℕ × ℕ) × List ℕ × ℕ) × ℕ) × ℕ =>
        decide (y.2 < y.1.1.2.1.length) &&
          (decide ((y.1.1.2.1.getD y.1.2 0, y.1.1.2.1.getD y.2 0) ∈ y.1.1.1) ||
            decide ((y.1.1.2.1.getD y.2 0, y.1.1.2.1.getD y.1.2 0) ∈ y.1.1.1)) := by
      fun_prop
    have hent : PolyRaw fun z : List (ℕ × ℕ) × List ℕ × ℕ => entries z.1 z.2.1 := by
      have hF : PolyRaw fun y : (List (ℕ × ℕ) × List ℕ × ℕ) × ℕ =>
          (List.range (2 * y.1.2.1.length)).filter fun b => decide (y.2 < b) :=
        PolyRaw.filter_comp (PolyRaw.fst.comp hR) (by fun_prop)
      refine PolyRaw.listFlatMap hR (PolyRaw.listMap hF ?_)
      have ha : PolyRaw fun y : ((List (ℕ × ℕ) × List ℕ × ℕ) × ℕ) × ℕ => y.1.2 :=
        PolyRaw.fst.comp PolyRaw.snd
      refine ha.pair (PolyRaw.snd.pair ?_)
      refine (PolyRaw.ite hJ (PolyRaw.const 2) (PolyRaw.const 1)).congr fun y => ?_
      exact if_congr (by simp only [Joined, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq])
        rfl rfl
    have hlen := hW'.length_comp
    exact (((PolyRaw.const 2).natMul hlen).pair (hent.pair ((hlen.natMul hlen).natAdd hK')))
  exact (hE.pair (hW.pair (PolyRaw.snd.comp PolyRaw.snd))).comp hb

private theorem not_wellFormed_rejected : ¬ WellFormed rejected := fun h =>
  absurd h.2.2.2 (lt_irrefl 0)

private theorem convert_correct (i : MaxCutInstance) :
    WellFormed (convert i) ∧ MaxCutCographsWeightsOneTwoFeasible (convert i) ↔
      MaxCut.WellFormed i ∧ MaxCutFeasible i := by
  by_cases h : MaxCut.WellFormed i
  · rw [convert, ite_eq_left ((ready_iff i).2 h), build_correct h]
    exact and_congr_left fun _ => iff_of_true (wellFormed_build (Nat.succ_pos _)) h
  · have hr : ready i = false := by simpa [← ready_iff] using h
    simp [convert, hr, h, not_wellFormed_rejected]

private theorem maxCutReduction :
    Cslib.Complexity.PolyManyOneRed MaxCut.maxCutDec maxCutCographsWeightsOneTwoDec := by
  have hc := polyCanonical_prod polyCanonical_nat (polyCanonical_prod
    (polyCanonical_list (polyCanonical_prod polyCanonical_nat polyCanonical_nat)) polyCanonical_nat)
  have hd := polyDecodable_prod polyDecodable_nat (polyDecodable_prod
    (polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat)) polyDecodable_nat)
  have h := PolyRaw.decodeElim hc hd polyConvert rejected
  refine ⟨_, h.comp KeyTheorems.PHCollapse.polyEncode, fun x => ?_⟩
  have hL : ∀ j : Inst, maxCutCographsWeightsOneTwoDec (bitEncode j) = true ↔
      WellFormed j ∧ MaxCutCographsWeightsOneTwoFeasible j := fun j => by
    simp [maxCutCographsWeightsOneTwoDec, bitDecode_bitEncode]
  rw [Bool.eq_iff_iff, Function.comp_apply, hL]
  unfold MaxCut.maxCutDec
  cases hx : bitDecode (α := MaxCutInstance) x with
  | none => simp [not_wellFormed_rejected]
  | some i =>
    simp only [Option.elim_some, decide_eq_true_eq]
    exact (convert_correct i).symm

/-- **SAT reduces to MAX CUT for cographs with edge weights 1 and 2.** The reduction is
polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Garey and Johnson (1979), [ND16]; Johnson (1987), recording
Bodlaender (1987). -/
public theorem satDec_polyManyOneRed_maxCutCographsWeightsOneTwo :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec maxCutCographsWeightsOneTwoDec :=
  MaxCut.satDec_polyManyOneRed_maxCut.trans maxCutReduction

end MetaMathlibExt.Complexity.NPComplete.MaxCutCographsWeightsOneTwo
