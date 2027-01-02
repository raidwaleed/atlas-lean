/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.IndependentSetTotalGraphBipartiteDefs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLoops
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds

/-!
# INDEPENDENT SET on total graphs of bipartite graphs belongs to NP

A certificate has two lists. The first has an entry `(z, x, y)` for every edge of the root graph:
`z` is the vertex of the total graph that stands for the edge, `x` is the end of the edge in one
color class and `y` its end in the other. All vertices that are the `z` of no entry are root
vertices, so the lists need not name the isolated vertices, whose number can be exponential in the
length of the instance. The second list is a vertex cover with at most `n - K` different entries;
the vertices outside it form the independent set.

The shared theorem `mem_NP_of_polyRaw` handles decoding.
-/

namespace MetaMathlibExt.Complexity.NPComplete.IndependentSetTotalGraphBipartite

open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop
open Cslib.Complexity.PolyTimeKit

/-! ### Total graphs -/

/-- The total graph of `H`, as in `WellFormed`: its vertices are the vertices and the edges of `H`,
and two of them are adjacent when they are adjacent or incident in `H`. -/
private def total {V : Type} (H : SimpleGraph V) : SimpleGraph (V ⊕ H.edgeSet) :=
  (H ⊕g H.lineGraph) ⊔ SimpleGraph.fromRel fun u v =>
    ∃ (x : V) (e : H.edgeSet), u = .inl x ∧ v = .inr e ∧ x ∈ e.val

/-- Let every edge `e` of `H` have the ends `a e` and `b e`, and let `a e ≠ b d` for all edges `e`
and `d`. The first three parts describe adjacency in the total graph of `H`; by the last one, two
edges are equal exactly when they have the same `a` and the same `b`. -/
private theorem total_adj {V : Type} {H : SimpleGraph V} {a b : H.edgeSet → V}
    (he : ∀ e, e.val = s(a e, b e)) (hne : ∀ e d, a e ≠ b d) :
    (∀ x y, (total H).Adj (.inl x) (.inl y) ↔ H.Adj x y) ∧
    (∀ x e, (total H).Adj (.inl x) (.inr e) ↔ x = a e ∨ x = b e) ∧
    (∀ e d, (total H).Adj (.inr e) (.inr d) ↔ e ≠ d ∧ (a e = a d ∨ b e = b d)) ∧
    ∀ e d, e = d ↔ a e = a d ∧ b e = b d := by
  have hne' e d := (hne e d).symm
  refine ⟨by simp [total], fun x e => by rw [← Sym2.mem_iff, ← he]; simp [total], fun e d => ?_,
    fun e d => ⟨by simp +contextual, fun h => Subtype.ext (by rw [he, he, h.1, h.2])⟩⟩
  simp [total, SimpleGraph.lineGraph_adj_iff_exists, he, or_and_right, exists_or, hne, hne']

/-! ### The check on decoded data -/

private abbrev Instance := IndependentSetTotalGraphBipartiteInstance
private abbrev Pairs := List (ℕ × ℕ)
private abbrev Triples := List (ℕ × ℕ × ℕ)
private abbrev Cert := Triples × List ℕ

/-- `u` and `v` are the two ends of an entry of `es`. -/
private def Joined (es : Pairs) (u v : ℕ) : Prop := (u, v) ∈ es ∨ (v, u) ∈ es

/-- `es` has no repeated entry, no loop and no edge in both orientations, and its ends are below
`n`. -/
private def Legal (n : ℕ) (es : Pairs) : Prop :=
  es.Nodup ∧ ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2 ∧ (e.2, e.1) ∉ es

/-- The entries `(z, x, y)` of `T` describe `es` as the edges of a total graph. In each entry, `z`,
`x` and `y` are pairwise joined in `es`. Over all entries, no `z` is an `x` or a `y`, no `x` is a
`y`, and two entries have the same `z` exactly when they have the same `x` and `y`. The `z` of two
entries are joined exactly when they differ and the entries share `x` or share `y`. For each entry
of `es`, both ends are the `z` of some entries of `T`, or both ends lie in one entry of `T`. -/
private def Labels (es : Pairs) (T : Triples) : Prop :=
  (∀ s ∈ T, Joined es s.2.1 s.2.2 ∧ Joined es s.2.1 s.1 ∧ Joined es s.2.2 s.1 ∧
    ∀ t ∈ T, s.1 ≠ t.2.1 ∧ s.1 ≠ t.2.2 ∧ s.2.1 ≠ t.2.2 ∧ (s.1 = t.1 ↔ s.2 = t.2) ∧
      (Joined es s.1 t.1 ↔ s.1 ≠ t.1 ∧ (s.2.1 = t.2.1 ∨ s.2.2 = t.2.2))) ∧
  ∀ e ∈ es, ∃ s ∈ T, e.1 = s.1 ∧ (∃ t ∈ T, e.2 = t.1) ∨
    (e.1 = s.1 ∨ e.1 = s.2.1 ∨ e.1 = s.2.2) ∧ (e.2 = s.1 ∨ e.2 = s.2.1 ∨ e.2 = s.2.2)

/-- The verifier on a decoded instance `(n, es, K)` and certificate `(T, S)`: `es` is legal, `T`
describes it as in `Labels`, `0 < K`, the number of different entries of `S` plus `K` is at most
`n`, and `S` contains an end of every entry of `es`. -/
private def Check (i : Instance) (c : Cert) : Prop :=
  Legal i.1 i.2.1 ∧ Labels i.2.1 c.1 ∧ 0 < i.2.2 ∧ c.2.dedup.length + i.2.2 ≤ i.1 ∧
    ∀ e ∈ i.2.1, e.1 ∈ c.2 ∨ e.2 ∈ c.2

/-- For a legal edge list, two vertices are adjacent in the graph of the instance exactly when they
are the ends of an entry. -/
private theorem adj_iff {n k : ℕ} {es : Pairs} (h : Legal n es) (u v : Fin n) :
    (Graph (n, es, k)).Adj u v ↔ Joined es u v := by
  refine and_iff_right_of_imp fun h' huv => ?_
  subst huv
  rcases h' with h' | h' <;> exact (h.2 _ h').2.2.1 rfl

/-! ### Soundness -/

/-- If `es` is legal and `T` describes it as in `Labels`, then the graph of the instance is
isomorphic to the total graph of a bipartite graph `H`. The proof takes for the vertices of `H` all
vertices that are the `z` of no entry `(z, x, y)`, including those absent from `es`. -/
private theorem recover {n k : ℕ} {es : Pairs} {T : Triples} (hw : Legal n es)
    (h : Labels es T) :
    ∃ m, ∃ H : SimpleGraph (Fin m), H.IsBipartite ∧ Nonempty (Graph (n, es, k) ≃g total H) := by
  classical
  obtain ⟨hT, hE⟩ := h
  have hG := adj_iff (k := k) hw
  have lt {u v} (h : Joined es u v) : u < n ∧ v < n :=
    h.elim (fun h => ⟨(hw.2 _ h).1, (hw.2 _ h).2.1⟩) fun h => ⟨(hw.2 _ h).2.1, (hw.2 _ h).1⟩
  obtain ⟨m, r, ri, hr, rr⟩ : ∃ m, ∃ r : Fin m → Fin n, Function.Injective r ∧
      (∀ x, ∀ t ∈ T, t.1 ≠ r x) ∧ ∀ v : Fin n, (∀ t ∈ T, t.1 ≠ v) → ∃ x, r x = v := by
    let i := (Fintype.equivFin {v : Fin n // ∀ t ∈ T, t.1 ≠ v}).symm
    exact ⟨_, fun x => i x, Subtype.val_injective.comp i.injective, fun x => (i x).2,
      fun v hv => ⟨i.symm ⟨v, hv⟩, by simp⟩⟩
  have rv {x y} : (r x).val = r y ↔ x = y := Fin.val_inj.trans ri.eq_iff
  let H := (Graph (n, es, k)).comap r
  have root {x v} (h : Joined es (r x) v) : ∃ t ∈ T, ((r x).val = t.2.1 ∨ (r x).val = t.2.2) ∧
      (v = t.1 ∨ v = t.2.1 ∨ v = t.2.2) := by
    rcases h with h | h <;> obtain ⟨t, ht, ⟨h', s, hs, h⟩ | h⟩ := hE _ h
    · exact absurd h'.symm (hr x t ht)
    · exact ⟨t, ht, h.1.resolve_left (hr x t ht).symm, h.2⟩
    · exact absurd h.symm (hr x s hs)
    · exact ⟨t, ht, h.2.resolve_left (hr x t ht).symm, h.1⟩
  have pick (e : H.edgeSet) : ∃ t ∈ T, ∃ a b, e.val = s(a, b) ∧ r a = t.2.1 ∧ r b = t.2.2 := by
    obtain ⟨⟨a, b⟩, h⟩ := e
    have hab : (r a).val ≠ r b := mt rv.1 (H.ne_of_adj h)
    obtain ⟨t, ht, ha, hb⟩ := root ((hG (r a) (r b)).1 h)
    have := hr b t ht
    by_cases ha' : (r a).val = t.2.1
    · exact ⟨t, ht, a, b, rfl, ha', by omega⟩
    · exact ⟨t, ht, b, a, Sym2.eq_swap, by omega, by omega⟩
  choose t ht a b he ha hb using pick
  have two e d := (hT _ (ht e)).2.2.2 _ (ht d)
  have hne e d : a e ≠ b d := fun h => (two e d).2.2.1 (by rw [← ha, ← hb, h])
  obtain ⟨Hr, Hi, Hl, ext⟩ := total_adj he hne
  have tz e d : (t e).1 = (t d).1 ↔ e = d := by
    rw [(two e d).2.2.2.1, Prod.ext_iff, ← ha, ← hb, ← ha, ← hb, rv, rv, ext]
  let g : Fin m ⊕ H.edgeSet → Fin n := Sum.elim r fun e => ⟨(t e).1, (lt (hT _ (ht e)).2.1).2⟩
  have hg : Function.Bijective g := by
    constructor
    · rintro (x | e) (y | d) h
      · exact congrArg _ (ri h)
      · exact absurd (congrArg Fin.val h).symm (hr x _ (ht d))
      · exact absurd (congrArg Fin.val h) (hr y _ (ht e))
      · exact congrArg _ ((tz e d).1 (congrArg Fin.val h))
    · intro v
      by_cases hv : ∀ s ∈ T, s.1 ≠ v
      · exact (rr v hv).imp' .inl fun _ h => h
      · push Not at hv
        obtain ⟨s, hs, hv⟩ := hv
        have h := hT s hs
        obtain ⟨x, hx⟩ := rr ⟨s.2.1, (lt h.1).1⟩ fun t ht => ((hT t ht).2.2.2 s hs).1
        obtain ⟨y, hy⟩ := rr ⟨s.2.2, (lt h.1).2⟩ fun t ht => ((hT t ht).2.2.2 s hs).2.1
        let e : H.edgeSet := ⟨s(x, y), (hG _ _).2 (by rw [hx, hy]; exact h.1)⟩
        have h := h.2.2.2 _ (ht e)
        rw [Fin.ext_iff] at hx hy
        rcases Sym2.eq_iff.1 (he e) with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;> rw [h₁] at hx <;> rw [h₂] at hy
        · have h' : s.2 = (t e).2 := Prod.ext (hx.symm.trans (ha e)) (hy.symm.trans (hb e))
          exact ⟨.inr e, Fin.ext ((h.2.2.2.1.2 h').symm.trans hv)⟩
        · exact absurd (hx.symm.trans (hb e)) h.2.2.1
  refine ⟨m, H, (SimpleGraph.Coloring.mk (fun x => decide (∃ e, x = a e)) ?_).colorable,
    ⟨((RelIso.mk (Equiv.ofBijective g hg) ?_ : total H ≃g Graph (n, es, k))).symm⟩⟩
  · intro x y h
    rw [ne_eq, decide_eq_decide]
    rcases Sym2.eq_iff.1 (he ⟨s(x, y), h⟩) with ⟨hx, hy⟩ | ⟨hx, hy⟩ <;> intro h
    · exact (h.1 ⟨_, hx⟩).elim fun d hd => hne d _ (hd.symm.trans hy)
    · exact (h.2 ⟨_, hy⟩).elim fun d hd => hne d _ (hd.symm.trans hx)
  · have hi x e : (Graph (n, es, k)).Adj (g (.inl x)) (g (.inr e)) ↔
        (total H).Adj (.inl x) (.inr e) := by
      rw [hG, Hi, ← rv, ← rv, ha, hb]
      have h := hT _ (ht e)
      refine ⟨fun hx => ?_, fun hx => hx.elim (· ▸ h.2.1) (· ▸ h.2.2.1)⟩
      obtain ⟨s, hs, hx, hz | hz | hz⟩ := root hx
      · exact (h.2.2.2 s hs).2.2.2.1.1 hz ▸ hx
      · exact absurd hz (h.2.2.2 s hs).1
      · exact absurd hz (h.2.2.2 s hs).2.1
    rintro (x | e) (y | d)
    · exact (Hr x y).symm
    · exact hi x d
    · rw [SimpleGraph.adj_comm, SimpleGraph.adj_comm (G := total H)]
      exact hi y e
    · refine (hG _ _).trans ((two e d).2.2.2.2.trans ?_)
      rw [Hl, ne_eq, tz, ← ha, ← hb, ← ha, ← hb, rv, rv]

/-- An instance with an accepted certificate is well formed and has an independent set of at least
`K` vertices. -/
private theorem sound {i : Instance} {c : Cert} (h : Check i c) :
    WellFormed i ∧ IndependentSetTotalGraphBipartiteFeasible i := by
  classical
  obtain ⟨n, es, k⟩ := i
  obtain ⟨hw, hl, hk, hS, hc⟩ := h
  dsimp only at hw hl hk hS hc
  let U := Finset.univ.filter fun v : Fin n => v.val ∈ c.2
  have hU : U.card ≤ c.2.toFinset.card := Finset.card_le_card_of_injOn Fin.val
    (fun v hv => by simpa [U] using hv) Fin.val_injective.injOn
  have := U.card_add_card_compl
  rw [Fintype.card_fin, List.card_toFinset] at *
  refine ⟨⟨hw, recover hw hl, hk, by dsimp only; omega⟩, Uᶜ, by dsimp only; omega, ?_⟩
  intro u hu v hv _ h
  simp only [U, Finset.coe_compl, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_compl_iff,
    Set.mem_ofPred_eq] at hu hv
  rcases h.2 with h | h <;> have := hc _ h <;> tauto

/-! ### Completeness -/

/-- A well-formed instance with an independent set of at least `K` vertices has an accepted
certificate whose encoded length is at most quadratic in that of the instance. -/
private theorem complete {i : Instance} (hw : WellFormed i)
    (hf : IndependentSetTotalGraphBipartiteFeasible i) :
    ∃ c, Check i c ∧
      (bitEncode c).length ≤ 22 * (bitEncode i).length ^ 2 + 11 * (bitEncode i).length + 1 := by
  classical
  obtain ⟨n, es, k⟩ := i
  obtain ⟨hw, ⟨m, H, ⟨C⟩, ⟨f⟩⟩, hk, -⟩ := hw
  obtain ⟨s, hs, hind⟩ := hf
  change Graph (n, es, k) ≃g total H at f
  dsimp only at hw hk hs
  have hp x y : Joined es (f.symm x) (f.symm y) ↔ (total H).Adj x y :=
    (adj_iff (k := k) hw _ _).symm.trans f.symm.map_adj_iff
  have hi {x y} : (f.symm x).val = f.symm y ↔ x = y := Fin.val_inj.trans f.symm.injective.eq_iff
  have pick (e : H.edgeSet) : ∃ a b, e.val = s(a, b) ∧ C a = 0 ∧ C b = 1 := by
    obtain ⟨⟨a, b⟩, h⟩ := e
    have : C a ≠ C b := C.valid h
    by_cases ha : C a = 0
    · exact ⟨a, b, rfl, ha, by omega⟩
    · exact ⟨b, a, Sym2.eq_swap, by omega, by omega⟩
  choose a b he ha hb using pick
  have hne e d : a e ≠ b d := fun h => by have := ha e; simp [h, hb] at this
  obtain ⟨Hr, Hi, Hl, ext⟩ := total_adj he hne
  have hE e (h : e ∈ es) : ∃ x y, (f.symm x).val = e.1 ∧ (f.symm y).val = e.2 ∧
      (total H).Adj x y :=
    have h' := hw.2 e h
    ⟨f ⟨e.1, h'.1⟩, f ⟨e.2, h'.2.1⟩, by simp, by simp, (hp _ _).1 (by simpa using .inl h)⟩
  have cover e (h : e ∈ es) : ∃ v, (e.1 = v ∨ e.2 = v) ∧ ∃ w ∉ s, w.val = v := by
    obtain ⟨x, y, hx, hy, h⟩ := hE e h
    by_cases hs : f.symm x ∈ s
    · have h := f.symm.map_adj_iff.2 h
      exact ⟨_, .inr hy.symm, _, fun h' => hind hs h' h.ne h, rfl⟩
    · exact ⟨_, .inl hx.symm, _, hs, rfl⟩
  choose! c hc using cover
  let T : Triples := (Finset.univ : Finset H.edgeSet).toList.map fun e =>
    (f.symm (.inr e), f.symm (.inl (a e)), f.symm (.inl (b e)))
  have hT : Labels es T := by
    simp only [Labels, T, List.mem_map, Finset.mem_toList, Finset.mem_univ, true_and,
      forall_exists_index, forall_apply_eq_imp_iff, exists_exists_eq_and, hp, hi, Prod.mk.injEq,
      Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, Hr, Hi, Hl, ext, ne_eq]
    refine ⟨fun e => ⟨by simpa [he] using e.2, by simp, by simp, fun d => by simp [hne]⟩,
      fun e h => ?_⟩
    obtain ⟨x, y, hx, hy, h⟩ := hE e h
    simp only [← hx, ← hy, hi]
    rcases x with x | x <;> rcases y with y | y
    · have := Sym2.eq_iff.1 (he ⟨s(x, y), (Hr x y).1 h⟩)
      exact ⟨⟨s(x, y), (Hr x y).1 h⟩, by grind⟩
    · exact ⟨y, by simp [(Hi x y).1 h]⟩
    · exact ⟨x, by simp [(Hi y x).1 h.symm]⟩
    · exact ⟨x, .inl ⟨rfl, y, rfl⟩⟩
  refine ⟨(T, es.map c), ⟨hw, hT, hk, ?_, fun e h => ?_⟩, ?_⟩
  · have h : (es.map c).toFinset ⊆ sᶜ.map Fin.valEmbedding := by
      intro v hv
      obtain ⟨e, h, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hv)
      simpa using (hc e h).2
    have h := Finset.card_le_card h
    have := s.card_add_card_compl
    rw [List.card_toFinset, Finset.card_map] at h
    rw [Fintype.card_fin] at this
    dsimp only at this ⊢
    omega
  · have := List.mem_map_of_mem (f := c) h
    exact (hc e h).1.imp (fun h => by rwa [h]) fun h => by rwa [h]
  · have hl : T.length ≤ 2 * es.length := by
      have h := (Finset.card_le_card_of_injOn (s := Finset.univ)
        (t := (es.map Prod.fst ++ es.map Prod.snd).toFinset)
        (fun e : H.edgeSet => (f.symm (.inr e)).val) (fun e _ => ?_)
        fun e _ d _ h => Sum.inr_injective (hi.1 h)).trans (List.toFinset_card_le _)
      · simpa [T, two_mul] using h
      · have h := (hp (.inl (a e)) (.inr e)).2 ((Hi _ e).2 (.inl rfl))
        exact List.mem_toFinset.2 (List.mem_append.2 (h.symm.imp List.mem_map_of_mem
          List.mem_map_of_mem))
    have hes := length_le_length_bitEncode es
    rw [length_bitEncode_prod, length_bitEncode_prod (_, _), length_bitEncode_prod (_, _)]
    dsimp only
    generalize hL : 2 * (bitEncode n).length + 1 + _ = L
    have hv (v : Fin n) : (bitEncode v.val).length ≤ L := by
      have := Nat.size_le_size v.isLt.le
      rw [BinaryNatEncoding.length_bitEncode] at hL ⊢
      omega
    have hTb := length_bitEncode_list_le (l := T) (m := 5 * L + 2) fun t ht => by
      obtain ⟨e, -, rfl⟩ := List.mem_map.1 ht
      have := hv (f.symm (.inr e))
      have := hv (f.symm (.inl (a e)))
      have := hv (f.symm (.inl (b e)))
      simp only [length_bitEncode_prod]
      omega
    have hSb := length_bitEncode_list_le (l := es.map c) (m := L) fun v hv' => by
      obtain ⟨e, h, rfl⟩ := List.mem_map.1 hv'
      obtain ⟨w, -, h⟩ := (hc e h).2
      exact h ▸ hv w
    have := Nat.mul_le_mul_right (2 * (5 * L + 2) + 1) (show T.length ≤ L by omega)
    have := Nat.mul_le_mul_right (2 * L + 1) (show (es.map c).length ≤ L by simp; omega)
    rw [show 22 * L ^ 2 + 11 * L + 1 =
      2 * (L * (2 * (5 * L + 2) + 1)) + 1 + L * (2 * L + 1) by ring]
    omega

/-! ### Membership in NP -/

open Classical in
attribute [local fun_prop] PolyRaw.le in
private theorem polyCheck : PolyRaw fun q : Instance × Cert => decide (Check q.1 q.2) := by
  simp only [Check, Legal, Labels, Joined, ← List.dedup_eq_self, ne_eq, Bool.decide_and,
    Bool.decide_or, decide_not, Bool.decide_iff_dist, beq_eq_decide, List.decide_forall_mem,
    List.decide_exists_mem]
  fun_prop

/-- **INDEPENDENT SET on total graphs of bipartite graphs belongs to NP.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem independentSetTotalGraphBipartite_mem_NP :
    independentSetTotalGraphBipartiteDec ∈ Cslib.Complexity.NP := by
  classical
  have cn := polyCanonical_nat
  have dn := polyDecodable_nat
  refine mem_NP_of_polyRaw (α := Instance) (β := Cert)
    (polyCanonical_prod cn (polyCanonical_prod (polyCanonical_list (polyCanonical_prod cn cn)) cn))
    (polyDecodable_prod dn (polyDecodable_prod (polyDecodable_list (polyDecodable_prod dn dn)) dn))
    (polyCanonical_prod (polyCanonical_list (polyCanonical_prod cn (polyCanonical_prod cn cn)))
      (polyCanonical_list cn))
    (polyDecodable_prod (polyDecodable_list (polyDecodable_prod dn (polyDecodable_prod dn dn)))
      (polyDecodable_list dn))
    (P := fun i => WellFormed i ∧ IndependentSetTotalGraphBipartiteFeasible i) (fun x => ?_)
    polyCheck (fun _ _ h => sound (of_decide_eq_true h))
    (22 * Polynomial.X ^ 2 + 11 * Polynomial.X + 1) fun i h => ?_
  · cases h : bitDecode (α := Instance) x <;> simp [independentSetTotalGraphBipartiteDec, h]
  · simpa using complete h.1 h.2

end MetaMathlibExt.Complexity.NPComplete.IndependentSetTotalGraphBipartite
