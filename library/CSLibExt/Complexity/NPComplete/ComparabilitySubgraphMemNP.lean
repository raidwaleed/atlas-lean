/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.ComparabilitySubgraphDefs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier

/-!
# COMPARABILITY SUBGRAPH belongs to NP

A certificate for an instance `(n, E, K)` is a list `D` of directed pairs: each pair is a listed
edge as it is or reversed, no pair occurs twice, the pairs are closed under composition (when
`(a, b)` and `(b, c)` are in `D`, so is `(a, c)`), and `D` has at least `K` pairs.

On a simple edge list such a list gives a transitive orientation of exactly the edges it orients.
No pair of `D` is a loop, since no listed edge is one, so `D` never holds a pair together with its
reverse: composing the two would give a loop. Each pair of `D` thus orients its own listed edge,
and distinct pairs orient distinct edges, so at least `K` listed edges are oriented. They form a
sublist of the edge list, and the pairs of `D`, read as a relation on the vertices, are a strict
partial order whose comparable pairs are exactly those edges. Conversely, the edges of a sublist
spanning a comparability graph, each directed from the smaller endpoint to the larger one in the
strict partial order, form such a list.

The verifier checks the decoded instance (distinct edges with distinct endpoints below `n`, no
edge listed in both directions, `0 < K`) and the directed pairs. It compares vertices without
enumerating them. For a well-formed feasible instance of canonical encoding length `L`, the list
constructed above has at most `|E|` pairs with endpoints below `n` and takes at most `3 L²` bits.
`mem_NP_of_polyRaw` handles decoding and the passage to a verifier on bit strings.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.ComparabilitySubgraph

open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop

/-! ### Certificates on decoded instances -/

-- Each pair of `D` is a listed edge, as it is or reversed.
private abbrev Oriented (E D : List (ℕ × ℕ)) : Prop :=
  ∀ o ∈ D, o ∈ E ∨ (o.2, o.1) ∈ E

-- The pairs of `D` are closed under composition.
private abbrev CompClosed (D : List (ℕ × ℕ)) : Prop :=
  ∀ p ∈ D, ∀ q ∈ D, p.2 = q.1 → (p.1, q.2) ∈ D

-- No pair oriented along a loopless edge list is a loop.
private theorem not_loop {n : ℕ} {E D : List (ℕ × ℕ)}
    (harc : ∀ e ∈ E, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) (hor : Oriented E D) (a : ℕ) :
    (a, a) ∉ D := fun h => by
  rcases hor _ h with h' | h' <;> exact (harc _ h').2.2 rfl

-- A closed list of such pairs never holds a pair together with its reverse: composing the two
-- would give a loop.
private theorem not_reverse {n : ℕ} {E D : List (ℕ × ℕ)}
    (harc : ∀ e ∈ E, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) (hor : Oriented E D) (hcl : CompClosed D)
    {a b : ℕ} (h : (a, b) ∈ D) : (b, a) ∉ D :=
  fun h' => not_loop harc hor a (hcl _ h _ h' rfl)

-- Soundness: a certificate on a simple edge list gives a well-formed feasible instance. The
-- chosen sublist holds the listed edges that some pair of `D` orients; each pair orients one of
-- them, and distinct pairs orient distinct edges, so there are at least `K` of them.
private theorem feasible_of_certificate {n k : ℕ} {E D : List (ℕ × ℕ)} (hE : E.Nodup)
    (harc : ∀ e ∈ E, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) (hrev : ∀ e ∈ E, (e.2, e.1) ∉ E)
    (hk0 : 0 < k) (hD : D.Nodup) (hor : Oriented E D) (hcl : CompClosed D) (hk : k ≤ D.length) :
    WellFormed (n, E, k) ∧ ComparabilitySubgraphFeasible (n, E, k) := by
  classical
  have hloop := not_loop harc hor
  set E' := E.filter fun e => decide (e ∈ D ∨ (e.2, e.1) ∈ D) with hE'
  -- The listed edge that a pair orients.
  let g : ℕ × ℕ → ℕ × ℕ := fun o => if o ∈ E then o else (o.2, o.1)
  have hg₁ (o : ℕ × ℕ) (h : o ∈ E) : g o = o := ite_eq_left h
  have hg₂ (o : ℕ × ℕ) (h : o ∉ E) : g o = (o.2, o.1) := ite_eq_right h
  have hgE : ∀ o ∈ D, g o ∈ E' := by
    rintro ⟨a, b⟩ ho
    rw [hE', List.mem_filter, decide_eq_true_iff]
    by_cases h : (a, b) ∈ E
    · rw [hg₁ _ h]
      exact ⟨h, Or.inl ho⟩
    · rw [hg₂ _ h]
      exact ⟨(hor _ ho).resolve_left h, Or.inr ho⟩
  have hginj : ∀ o₁ ∈ D, ∀ o₂ ∈ D, g o₁ = g o₂ → o₁ = o₂ := by
    rintro ⟨a, b⟩ h₁ ⟨c, d⟩ h₂ h
    by_cases ha : (a, b) ∈ E <;> by_cases hc : (c, d) ∈ E
    · rwa [hg₁ _ ha, hg₁ _ hc] at h
    · simp only [hg₁ _ ha, hg₂ _ hc, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact absurd h₂ (not_reverse harc hor hcl h₁)
    · simp only [hg₂ _ ha, hg₁ _ hc, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact absurd h₂ (not_reverse harc hor hcl h₁)
    · simp only [hg₂ _ ha, hg₂ _ hc, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      rfl
  have hlen : D.length ≤ E'.length := by
    have hsub : D.map g ⊆ E' := fun y hy => by
      obtain ⟨o, ho, rfl⟩ := List.mem_map.mp hy
      exact hgE o ho
    simpa using (List.subperm_of_subset (hD.map_on hginj) hsub).length_le
  have hk' : k ≤ E'.length := hk.trans hlen
  refine ⟨⟨⟨hE, fun e he => ⟨(harc e he).1, (harc e he).2.1, (harc e he).2.2, hrev e he⟩⟩, hk0,
    hk'.trans List.filter_sublist.length_le⟩, E', List.filter_sublist, hk', ?_⟩
  refine ⟨fun u v => ((u : ℕ), (v : ℕ)) ∈ D,
    { irrefl := fun u h => hloop _ h, trans := fun u v w h₁ h₂ => hcl _ h₁ _ h₂ rfl },
    fun u v => ?_⟩
  simp only [Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj, hE', List.mem_filter,
    decide_eq_true_iff]
  constructor
  · rintro ⟨-, ⟨-, h | h⟩ | ⟨-, h | h⟩⟩
    · exact Or.inl h
    · exact Or.inr h
    · exact Or.inr h
    · exact Or.inl h
  · intro h
    refine ⟨fun huv => ?_, ?_⟩
    · subst huv
      rcases h with h | h <;> exact hloop _ h
    · rcases h with h | h
      · rcases hor _ h with h' | h'
        · exact Or.inl ⟨h', Or.inl h⟩
        · exact Or.inr ⟨h', Or.inr h⟩
      · rcases hor _ h with h' | h'
        · exact Or.inr ⟨h', Or.inl h⟩
        · exact Or.inl ⟨h', Or.inr h⟩

-- Completeness: on a well-formed feasible instance, the chosen sublist, each edge directed from
-- the smaller endpoint to the larger one in the strict partial order, is a certificate. It has at
-- most `|E|` pairs, with endpoints below `n`.
private theorem certificate_of_feasible {n k : ℕ} {E : List (ℕ × ℕ)}
    (hwf : WellFormed (n, E, k)) (hf : ComparabilitySubgraphFeasible (n, E, k)) :
    ∃ D : List (ℕ × ℕ), D.Nodup ∧ Oriented E D ∧ CompClosed D ∧ k ≤ D.length ∧
      D.length ≤ E.length ∧ ∀ o ∈ D, o.1 < n ∧ o.2 < n := by
  classical
  obtain ⟨⟨hE, hes⟩, -, -⟩ := hwf
  obtain ⟨E', hsub, hk, r, hr, hadj⟩ := hf
  -- `R a b`: `r` relates the vertices with values `a` and `b`.
  let R : ℕ → ℕ → Prop := fun a b => ∃ u v : Fin n, (u : ℕ) = a ∧ (v : ℕ) = b ∧ r u v
  -- A chosen edge, directed along `r`: kept when `r` relates its endpoints in order, else swapped.
  let f : ℕ × ℕ → ℕ × ℕ := fun e => if R e.1 e.2 then e else e.swap
  have hkeep {e : ℕ × ℕ} (he : R e.1 e.2) : f e = e := ite_eq_left he
  have hflip {e : ℕ × ℕ} (he : ¬R e.1 e.2) : f e = e.swap := ite_eq_right he
  have hes' : ∀ e ∈ E', e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2 ∧ (e.2, e.1) ∉ E :=
    fun e he => hes e (hsub.subset he)
  have hasymm {a b : ℕ} (hab : R a b) : ¬R b a := by
    obtain ⟨u, v, rfl, rfl, huv⟩ := hab
    rintro ⟨v', u', hv, hu, hvu⟩
    obtain rfl : v' = v := Fin.ext hv
    obtain rfl : u' = u := Fin.ext hu
    exact hr.irrefl _ (hr.trans _ _ _ huv hvu)
  -- The endpoints of each chosen edge are comparable, so the directed edge is related by `r`.
  have hdir : ∀ e ∈ E', R (f e).1 (f e).2 := by
    intro e he
    obtain ⟨h₁, h₂, hne, -⟩ := hes' e he
    have hA : (Cslib.Complexity.Karp.edgeGraph n E').Adj ⟨e.1, h₁⟩ ⟨e.2, h₂⟩ := by
      simp only [Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj, ne_eq, Fin.mk.injEq]
      exact ⟨hne, Or.inl he⟩
    by_cases h : R e.1 e.2
    · rw [hkeep h]
      exact h
    · rw [hflip h]
      rcases (hadj _ _).mp hA with h' | h'
      · exact absurd ⟨_, _, rfl, rfl, h'⟩ h
      · exact ⟨_, _, rfl, rfl, h'⟩
  -- Two vertices related by `r` form a chosen edge, directed along `r`.
  have hmem {a b : ℕ} (hab : R a b) : (a, b) ∈ E'.map f := by
    obtain ⟨u, v, rfl, rfl, huv⟩ := hab
    have hA := (hadj u v).mpr (Or.inl huv)
    simp only [Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj] at hA
    rcases hA.2 with hm | hm
    · exact List.mem_map.2 ⟨_, hm, hkeep ⟨u, v, rfl, rfl, huv⟩⟩
    · exact List.mem_map.2 ⟨_, hm, hflip (hasymm ⟨u, v, rfl, rfl, huv⟩)⟩
  refine ⟨E'.map f, ?_, ?_, ?_, by simpa using hk, by simpa using hsub.length_le, ?_⟩
  · refine (hsub.nodup hE).map_on ?_
    rintro ⟨a, b⟩ h₁ ⟨c, d⟩ h₂ h
    have hr₁ := (hes' _ h₁).2.2.2
    have hr₂ := (hes' _ h₂).2.2.2
    by_cases ha : R a b <;> by_cases hc : R c d
    · rwa [hkeep (e := (a, b)) ha, hkeep (e := (c, d)) hc] at h
    · simp only [hkeep (e := (a, b)) ha, hflip (e := (c, d)) hc,
        Prod.swap_prod_mk, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact absurd (hsub.subset h₁) hr₂
    · simp only [hflip (e := (a, b)) ha, hkeep (e := (c, d)) hc,
        Prod.swap_prod_mk, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact absurd (hsub.subset h₂) hr₁
    · simp only [hflip (e := (a, b)) ha, hflip (e := (c, d)) hc,
        Prod.swap_prod_mk, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      rfl
  · intro o ho
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 ho
    by_cases h : R e.1 e.2
    · rw [hkeep h]
      exact Or.inl (hsub.subset he)
    · rw [hflip h]
      exact Or.inr (hsub.subset he)
  · intro p hp q hq hpq
    obtain ⟨e₁, he₁, rfl⟩ := List.mem_map.1 hp
    obtain ⟨e₂, he₂, rfl⟩ := List.mem_map.1 hq
    obtain ⟨u, v, hu, hv, h₁⟩ := hdir e₁ he₁
    obtain ⟨v', w, hv', hw, h₂⟩ := hdir e₂ he₂
    obtain rfl : v' = v := Fin.ext (hv'.trans (hpq.symm.trans hv.symm))
    rw [← hu, ← hw]
    exact hmem ⟨u, w, rfl, rfl, hr.trans _ _ _ h₁ h₂⟩
  · intro o ho
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 ho
    obtain ⟨h₁, h₂, -⟩ := hes' e he
    by_cases h : R e.1 e.2
    · rw [hkeep h]
      exact ⟨h₁, h₂⟩
    · rw [hflip h]
      exact ⟨h₂, h₁⟩

/-! ### Polynomial-time verification on decoded values -/

private def verify (z : ComparabilitySubgraphInstance × List (ℕ × ℕ)) : Bool :=
  let n := z.1.1
  let E := z.1.2.1
  let k := z.1.2.2
  let D := z.2
  decide (E.Nodup ∧ (∀ e ∈ E, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) ∧
    (∀ e ∈ E, (e.2, e.1) ∉ E) ∧ 0 < k ∧ D.Nodup ∧ Oriented E D ∧ CompClosed D ∧ k ≤ D.length)

attribute [local fun_prop] PolyRaw.le

private theorem polyVerify : PolyRaw verify := by
  unfold verify
  simp only [Oriented, CompClosed, ← List.dedup_eq_self, Bool.decide_and, Bool.decide_or,
    ne_eq, decide_not, List.decide_forall_mem, decide_implies, dite_eq_ite]
  fun_prop

/-- **COMPARABILITY SUBGRAPH belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem comparabilitySubgraph_mem_NP :
    comparabilitySubgraphDec ∈ Cslib.Complexity.NP := by
  have hc := polyCanonical_list (polyCanonical_prod polyCanonical_nat polyCanonical_nat)
  have hd := polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat)
  refine mem_NP_of_polyRaw (P := fun i => WellFormed i ∧ ComparabilitySubgraphFeasible i)
    (polyCanonical_prod polyCanonical_nat (polyCanonical_prod hc polyCanonical_nat))
    (polyDecodable_prod polyDecodable_nat (polyDecodable_prod hd polyDecodable_nat))
    hc hd ?_ polyVerify ?_ (Polynomial.X * (3 * Polynomial.X)) ?_
  · intro x
    cases hx : bitDecode (α := ComparabilitySubgraphInstance) x <;>
      simp [comparabilitySubgraphDec, hx]
  · rintro ⟨n, E, k⟩ D hv
    simp only [verify, decide_eq_true_eq] at hv
    obtain ⟨hE, harc, hrev, hk0, hD, hor, hcl, hk⟩ := hv
    exact feasible_of_certificate hE harc hrev hk0 hD hor hcl hk
  · rintro ⟨n, E, k⟩ ⟨hwf, hf⟩
    obtain ⟨D, hD, hor, hcl, hk, hl, hb⟩ := certificate_of_feasible hwf hf
    obtain ⟨⟨hE, hes⟩, hk0, -⟩ := hwf
    refine ⟨D, ?_, ?_⟩
    · simp only [verify, decide_eq_true_eq]
      exact ⟨hE, fun e he => ⟨(hes e he).1, (hes e he).2.1, (hes e he).2.2.1⟩,
        fun e he => (hes e he).2.2.2, hk0, hD, hor, hcl, hk⟩
    · have hB : ∀ o ∈ D, (bitEncode o).length ≤ 3 * n.size + 1 := by
        intro o ho
        have h₁ := Nat.size_le_size (hb o ho).1.le
        have h₂ := Nat.size_le_size (hb o ho).2.le
        rw [BinaryNatEncoding.bitEncode_pair_nat_length]
        omega
      have hL := hl.trans (PolyRaw.length_le_encode_list E)
      simp only [Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X,
        PolyRaw.length_encode_prod, BinaryNatEncoding.length_bitEncode]
      exact (PolyRaw.length_encode_list_le D _ hB).trans (Nat.mul_le_mul (by omega) (by omega))

end MetaMathlibExt.Complexity.NPComplete.ComparabilitySubgraph
