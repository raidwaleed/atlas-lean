/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.IrredundanceNumberBipartiteDefs
public import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import Mathlib.Data.Finset.Sort
import Mathlib.Order.CompleteLattice.Finset

/-!
# IRREDUNDANCE NUMBER on bipartite graphs belongs to NP

For a well-formed yes-instance with a binary vertex count `n` and size bound `K`, we list the
complement `T` of a maximal irredundant set of size at most `K` in increasing order. Every omitted
vertex lies on an edge, so this takes at most two entries per edge. The witness also gives the
two endpoint colours of each edge and the difference `n - K`, which we compare with `T.length`.

Irredundance passes to subsets, so maximality requires just one failed insertion per entry of
`T`. To check irredundance we scan both orientations of every edge: isolated vertices cannot be
redundant, and all the remaining quantifiers in redundancy range over neighbours.
-/

namespace MetaMathlibExt.Complexity.NPComplete.IrredundanceNumberBipartite

open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop

private abbrev Pairs := List (ℕ × ℕ)
private abbrev Input := ℕ × Pairs × ℕ
private abbrev Certificate := Pairs × ℕ × List ℕ

private theorem hereditary {V : Type} {G : SimpleGraph V} ⦃s t : Finset V⦄
    (ht : IsIrredundant G t) (hst : s ⊆ t) : IsIrredundant G s := by
  rintro v hv ⟨⟨w, hw, hne, ha⟩, h⟩
  refine ht v (hst hv) ⟨⟨w, hst hw, hne, ha⟩, fun u hu => ?_⟩
  rcases h u hu with h' | ⟨z, hz, hn, hadj⟩
  · exact .inl (hst h')
  · exact .inr ⟨z, hst hz, hn, hadj⟩

private theorem omitted_adj {V : Type} {G : SimpleGraph V} {s : Finset V}
    (hs : Maximal (IsIrredundant G) s) {x : V} (hx : x ∉ s) : ∃ y, G.Adj x y := by
  classical
  by_contra! hi
  apply (Finset.maximal_iff_forall_insert (hereditary (G := G))).mp hs |>.2 x hx
  rintro v hv ⟨⟨w, hw, hn, ha⟩, h⟩
  rcases Finset.mem_insert.mp hv with rfl | hv
  · exact hi _ ha
  rcases Finset.mem_insert.mp hw with rfl | hw
  · exact hi _ ha.symm
  refine hs.1 v hv ⟨⟨w, hw, hn, ha⟩, fun u hu => ?_⟩
  rcases h u hu with h' | ⟨z, hz, hne, hadj⟩
  · exact .inl ((Finset.mem_insert.mp h').resolve_left fun e => hi _ (e ▸ hu.symm))
  · exact .inr ⟨z, (Finset.mem_insert.mp hz).resolve_left fun e => hi _ (e ▸ hadj.symm),
      hne, hadj⟩

/-! ## Scanning edges -/

private theorem not_pass (b : Bool) : (!b) = true ↔ ¬ b = true := by
  rw [Bool.not_eq_true', Bool.not_eq_true]

/-- The comparison with the semantic predicate need only hold for entries of the decoded list. -/
public theorem allF_iff {α : Type} [BitstringEncoding α] {P : List Bool → List Bool → Bool}
    {c X : List Bool} {xs : List α} (hX : bitDecode X = some xs) (Q : α → Prop)
    (h : ∀ b a, a ∈ xs → bitDecode b = some a → (P c b = true ↔ Q a)) :
    allF P c X = true ↔ ∀ a ∈ xs, Q a := by
  obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp hX
  simp only [allF, hb, List.all_eq_true]
  have hf := List.mapM_eq_some_iff_forall₂.mp hm
  clear hb hm hX
  induction hf with
  | nil => simp
  | @cons b a bs xs hba hr ih =>
    simp only [List.forall_mem_cons]
    exact and_congr (h b a (by simp) hba)
      (ih fun b a ha => h b a (List.mem_cons_of_mem _ ha))

/-- Test `p` on both orientations of every pair in `E`. -/
private def arcs (E : Pairs) (p : ℕ → ℕ → Bool) : Bool :=
  (E ++ E.map fun e => (e.2, e.1)).all fun e => p e.1 e.2

/-- Does a pair in `E` join `u` to an endpoint selected by `s` other than `v`? -/
private def other (E : Pairs) (s : ℕ → Bool) (v u : ℕ) : Bool :=
  !arcs E fun a b => !(decide (a = u) && !decide (b = v) && s b)

private def redundant (E : Pairs) (s : ℕ → Bool) (v : ℕ) : Bool :=
  other E s v v && arcs E fun a b => !decide (a = v) || (s b || other E s v b)

private def irred (E : Pairs) (s : ℕ → Bool) : Bool :=
  arcs E fun a _ => !(s a && redundant E s a)

/-- On `E`, require the complement of `t` to pass `irred` and each single insertion to fail. -/
private def maximalCheck (E : Pairs) (t : List ℕ) : Bool :=
  irred E (fun a => !decide (a ∈ t)) &&
    t.all fun x => !irred E (fun a => decide (a = x) || !decide (a ∈ t))

section GraphChecks

variable {n : ℕ} {E : Pairs} {G : SimpleGraph (Fin n)} {s : ℕ → Bool} {S : Finset (Fin n)}
  (he : ∀ e ∈ E, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2)
  (hG : ∀ v w, G.Adj v w ↔ v ≠ w ∧ ((v.val, w.val) ∈ E ∨ (w.val, v.val) ∈ E))
  (hs : ∀ v : Fin n, s v = true ↔ v ∈ S)

include he hG

private theorem arcs_iff {p : ℕ → ℕ → Bool} :
    arcs E p = true ↔ ∀ v w : Fin n, G.Adj v w → p v w = true := by
  simp only [arcs, List.all_eq_true, List.forall_mem_append, List.forall_mem_map]
  constructor
  · rintro ⟨h, h'⟩ v w ha
    exact ((hG _ _).mp ha).2.elim (fun hv => h _ hv) (fun hw => h' _ hw)
  · intro h
    have adj (e) (h' : e ∈ E) :
        G.Adj ⟨e.1, (he e h').1⟩ ⟨e.2, (he e h').2.1⟩ :=
      (hG _ _).mpr ⟨fun eq => (he e h').2.2 (congrArg Fin.val eq), Or.inl h'⟩
    exact ⟨fun e h' => h _ _ (adj e h'), fun e h' => h _ _ (adj e h').symm⟩

include hs in
private theorem other_iff (v u : Fin n) :
    other E s v u = true ↔ ∃ w ∈ S, w ≠ v ∧ G.Adj u w := by
  simp only [other, not_pass, arcs_iff he hG, Bool.and_eq_true, decide_eq_true_eq, hs,
    Fin.val_inj, and_assoc]
  push Not
  exact ⟨by rintro ⟨_, w, ha, rfl, hn, h⟩; exact ⟨w, h, hn, ha⟩,
    by rintro ⟨w, h, hn, ha⟩; exact ⟨u, w, ha, rfl, hn, h⟩⟩

include hs in
private theorem redundant_iff (v : Fin n) :
    redundant E s v = true ↔ IsRedundant G S v := by
  simp only [redundant, IsRedundant, Bool.and_eq_true, other_iff he hG hs, arcs_iff he hG,
    Bool.or_eq_true, not_pass, decide_eq_true_eq, Fin.val_inj, hs, ← imp_iff_not_or]
  exact and_congr_right fun _ =>
    ⟨fun h u hu => h v u hu rfl, by rintro h _ b ha rfl; exact h b ha⟩

include hs in
private theorem irred_iff : irred E s = true ↔ IsIrredundant G S := by
  simp only [irred, arcs_iff he hG, not_pass, Bool.and_eq_true, hs, redundant_iff he hG hs]
  constructor
  · intro h v hv hr
    obtain ⟨w, -, -, ha⟩ := hr.1
    exact h v w ha ⟨hv, hr⟩
  · exact fun h v _ _ ⟨hv, hr⟩ => h v hv hr

private theorem maximalCheck_iff {t : List ℕ} (ht : ∀ a ∈ t, a < n)
    (hS : ∀ v : Fin n, v ∈ S ↔ v.val ∉ t) :
    maximalCheck E t = true ↔ Maximal (IsIrredundant G) S := by
  have base : irred E (fun a => !decide (a ∈ t)) = true ↔ IsIrredundant G S :=
    irred_iff he hG fun v => by simp [hS]
  have ins (x : Fin n) : irred E (fun a => decide (a = x.val) || !decide (a ∈ t)) = true ↔
      IsIrredundant G (insert x S) :=
    irred_iff he hG fun v => by simp [hS, Fin.val_inj]
  rw [maximalCheck, Bool.and_eq_true, base, List.all_eq_true,
    Finset.maximal_iff_forall_insert (hereditary (G := G))]
  refine and_congr_right fun _ => ⟨fun h v hv => ?_, fun h a ha => ?_⟩
  · exact mt (ins v).mpr ((not_pass _).mp (h v.val (by simpa [hS] using hv)))
  · let v : Fin n := ⟨a, ht a ha⟩
    exact (not_pass _).mpr (mt (ins v).mp (h v (by simp [hS, v, ha])))

end GraphChecks

/-! ## The certificate and its meaning -/

-- Read colour zero at a vertex if any incident edge labels it zero. Checking the entire list
-- against this one function forces agreement at repeated endpoints.
private def colour (labels : List ((ℕ × ℕ) × (ℕ × ℕ))) (v : ℕ) : ℕ :=
  if labels.any (fun p => decide (p.1.1 = v ∧ p.2.1 = 0) || decide (p.1.2 = v ∧ p.2.2 = 0))
  then 0 else 1

/-- For `(n, E, K)` and `(cs, d, t)`, check a simple edge list on `Fin n` with consistent proper
endpoint colours `cs` in `{0, 1}`, `0 < K`, `K + d = n`, `d ≤ t.length`, strictly increasing
omissions below `n` and maximal irredundance of their complement. -/
private def check (i : Input) (w : Certificate) : Bool :=
  let E := i.2.1
  let c := colour (E.zip w.1)
  let t := w.2.2
  decide (E.Nodup ∧ (∀ e ∈ E, e.1 < i.1 ∧ e.2 < i.1 ∧ e.1 ≠ e.2 ∧ (e.2, e.1) ∉ E) ∧
    (∀ e ∈ E, c e.1 ≠ c e.2) ∧ w.1 = E.map (fun e => (c e.1, c e.2)) ∧
    0 < i.2.2 ∧ i.2.2 + w.2.1 = i.1 ∧ w.2.1 ≤ t.length ∧ t.Pairwise (· < ·) ∧
    ∀ a ∈ t, a < i.1) && maximalCheck E t

private theorem sound (i : Input) (w : Certificate) (hv : check i w = true) :
    WellFormed i ∧ IrredundanceNumberBipartiteFeasible i := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at hv
  obtain ⟨⟨hnd, he, hc, -, hk, hd, hl, hp, ht⟩, hm⟩ := hv
  let S := Finset.univ.filter fun v : Fin i.1 => v.val ∉ w.2.2
  have hs (v : Fin i.1) : v ∈ S ↔ v.val ∉ w.2.2 := by simp [S]
  refine ⟨⟨⟨hnd, he⟩, ?_, hk, by omega⟩, S, ?_, ?_⟩
  · let c := colour (i.2.1.zip w.1)
    have h (v : ℕ) : c v < 2 := by unfold c colour; split <;> decide
    refine ⟨SimpleGraph.Coloring.mk (fun v : Fin i.1 => ⟨c v, h v⟩) ?_⟩
    intro v u ha eq
    have h' : c v = c u := congrArg Fin.val eq
    exact ha.2.elim (fun e => hc _ e h') (fun e => hc _ e h'.symm)
  · refine (maximalCheck_iff ?_ ?_ ht hs).mp hm
    · exact fun e h => ⟨(he e h).1, (he e h).2.1, (he e h).2.2.1⟩
    · exact fun _ _ => Iff.rfl
  · have him : w.2.2.toFinset ⊆ Sᶜ.image Fin.val := by
      intro a ha
      have hat := List.mem_toFinset.mp ha
      exact Finset.mem_image.mpr ⟨⟨a, ht a hat⟩, by simp [hs, hat], rfl⟩
    have hcard := Finset.card_le_card him
    rw [List.toFinset_card_of_nodup (hp.imp ne_of_lt),
      Finset.card_image_of_injective _ Fin.val_injective] at hcard
    have heq := S.card_add_card_compl
    rw [Fintype.card_fin] at heq
    omega

private theorem omitted_bound {n : ℕ} {E : Pairs} {G : SimpleGraph (Fin n)} {S : Finset (Fin n)}
    (hs : Maximal (IsIrredundant G) S)
    (hG : ∀ v w, G.Adj v w → (v.val, w.val) ∈ E ∨ (w.val, v.val) ∈ E) :
    (Sᶜ.image Fin.val).card ≤ 2 * E.length := by
  let ends := E.map Prod.fst ++ E.map Prod.snd
  have hsub : Sᶜ.image Fin.val ⊆ ends.toFinset := by
    intro a ha
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨w, hw⟩ := omitted_adj hs (Finset.mem_compl.mp hv)
    rw [List.mem_toFinset, List.mem_append]
    rcases hG v w hw with h | h
    · exact Or.inl (List.mem_map.mpr ⟨_, h, rfl⟩)
    · exact Or.inr (List.mem_map.mpr ⟨_, h, rfl⟩)
  exact (Finset.card_le_card hsub).trans (ends.toFinset_card_le.trans (by simp [ends, two_mul]))

private theorem short (i : Input) {cs : Pairs} (hlen : cs.length = i.2.1.length)
    (hb : ∀ c ∈ cs, c.1 < 2 ∧ c.2 < 2)
    {t : List ℕ} (ht : ∀ a ∈ t, a < i.1) (hl : t.length ≤ 2 * i.2.1.length) :
    (bitEncode (cs, i.1 - i.2.2, t)).length ≤ 24 * ((bitEncode i).length + 1) ^ 2 := by
  have hn := PolyRaw.length_encode_fst_le i
  have hE := (PolyRaw.length_le_encode_list i.2.1).trans
    ((PolyRaw.length_encode_fst_le i.2).trans (PolyRaw.length_encode_snd_le i))
  have hcs := PolyRaw.length_encode_list_le cs 4 fun c hc => by
    rw [PolyRaw.length_encode_prod]
    have h (x : ℕ) (hx : x < 2) : (bitEncode x).length ≤ 1 :=
      PolyRaw.length_encode_nat_mono (b := 1) (by omega)
    have := h _ (hb c hc).1
    have := h _ (hb c hc).2
    omega
  rw [hlen] at hcs
  have ht' := PolyRaw.length_encode_list_le t (bitEncode i).length fun a ha =>
    (PolyRaw.length_encode_nat_mono (ht a ha).le).trans hn
  have ht'' := ht'.trans (Nat.mul_le_mul_right _ (hl.trans (Nat.mul_le_mul_left 2 hE)))
  have hd := (PolyRaw.length_encode_nat_mono (Nat.sub_le i.1 i.2.2)).trans hn
  conv_lhs => simp only [PolyRaw.length_encode_prod]
  nlinarith only [hcs, hE, hd, ht'']

private theorem complete (i : Input) (hi : WellFormed i ∧ IrredundanceNumberBipartiteFeasible i) :
    ∃ w : Certificate, check i w = true ∧
      (bitEncode w).length ≤ 24 * ((bitEncode i).length + 1) ^ 2 := by
  obtain ⟨⟨⟨hnd, he⟩, ⟨c⟩, hk, hkn⟩, S, hs, hc⟩ := hi
  let E := i.2.1
  let f (x : ℕ) := if h : x < i.1 then (c ⟨x, h⟩).val else 0
  have hf (x) : f x < 2 := by
    unfold f
    split
    · exact Fin.isLt _
    · decide
  let cs := E.map fun e => (f e.1, f e.2)
  have hz : E.zip cs = E.map fun e => (e, f e.1, f e.2) := by
    simpa [cs] using (List.zip_map' (l := E) (f := id) (g := fun e => (f e.1, f e.2)))
  have colour_eq (x : ℕ) (hx : ∃ e ∈ E, e.1 = x ∨ e.2 = x) : colour (E.zip cs) x = f x := by
    unfold colour
    rw [hz, List.any_map]
    simp only [List.any_eq_true, Function.comp_apply, Bool.or_eq_true, decide_eq_true_eq]
    split
    next h => rcases h with ⟨e, _, ⟨rfl, h⟩ | ⟨rfl, h⟩⟩ <;> exact h.symm
    next h =>
      have hne : f x ≠ 0 := by
        intro h0
        obtain ⟨e, h', rfl | rfl⟩ := hx
        · exact h ⟨e, h', .inl ⟨rfl, h0⟩⟩
        · exact h ⟨e, h', .inr ⟨rfl, h0⟩⟩
      have := hf x
      omega
  let t := (Sᶜ.image Fin.val).sort
  have ht (a : ℕ) (ha : a ∈ t) : a < i.1 := by
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_sort _ |>.mp ha)
    exact v.isLt
  have hS (v : Fin i.1) : v ∈ S ↔ v.val ∉ t := by
    simp only [t, Finset.mem_sort, Finset.mem_image, Fin.val_inj, exists_eq_right,
      Finset.mem_compl, not_not]
  refine ⟨(cs, i.1 - i.2.2, t), ?_, short i (List.length_map _) ?_ ht ?_⟩
  · simp only [check, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨⟨hnd, he, ?_, ?_, hk, by omega, ?_, (Finset.sortedLT_sort _).pairwise, ht⟩,
      (maximalCheck_iff ?_ ?_ ht hS).mpr hs⟩
    · intro e h
      obtain ⟨hu, hv, hne, -⟩ := he e h
      rw [colour_eq _ ⟨e, h, .inl rfl⟩, colour_eq _ ⟨e, h, .inr rfl⟩]
      simp only [f, dite_eq_left hu, dite_eq_left hv, ne_eq, Fin.val_inj]
      exact c.valid ⟨fun eq => hne (congrArg Fin.val eq), Or.inl h⟩
    · apply List.map_congr_left
      intro e h
      rw [colour_eq _ ⟨e, h, .inl rfl⟩, colour_eq _ ⟨e, h, .inr rfl⟩]
    · have h := S.card_add_card_compl
      rw [Fintype.card_fin] at h
      simp only [t, Finset.length_sort, Finset.card_image_of_injective _ Fin.val_injective]
      omega
    · exact fun e h => ⟨(he e h).1, (he e h).2.1, (he e h).2.2.1⟩
    · exact fun _ _ => Iff.rfl
  · exact List.forall_mem_map.mpr fun e _ => ⟨hf e.1, hf e.2⟩
  · rw [show t.length = (Sᶜ.image Fin.val).card from Finset.length_sort _]
    exact omitted_bound hs fun _ _ h => h.2

attribute [local fun_prop] PolyRaw.le PolyRaw.zip in
private theorem polyCheck : PolyRaw fun z : Input × Certificate => check z.1 z.2 := by
  have ordered : PolyRaw fun z : Input × Certificate => decide (z.2.2.2.Pairwise (· < ·)) := by
    simpa only [decide_eq_true_eq] using PolyRaw.listPairwise
      (h := fun z : Input × Certificate => z.2.2.2) (R := fun _ x y => decide (x < y))
      (by fun_prop) (by fun_prop)
  simp only [check, colour, maximalCheck, irred, redundant, other, arcs, ← List.dedup_eq_self,
    ne_eq, Bool.decide_and, decide_not, List.decide_forall_mem]
  fun_prop

/-- **IRREDUNDANCE NUMBER on bipartite graphs belongs to NP.** A yes-instance has a polynomially
bounded certificate checkable in polynomial time. -/
public theorem irredundanceNumberBipartite_mem_NP :
    irredundanceNumberBipartiteDec ∈ Cslib.Complexity.NP := by
  have cn := polyCanonical_nat
  have dn := polyDecodable_nat
  have cp := polyCanonical_list (polyCanonical_prod cn cn)
  have dp := polyDecodable_list (polyDecodable_prod dn dn)
  refine mem_NP_of_polyRaw (α := Input) (β := Certificate)
    (polyCanonical_prod cn (polyCanonical_prod cp cn))
    (polyDecodable_prod dn (polyDecodable_prod dp dn))
    (polyCanonical_prod cp (polyCanonical_prod cn (polyCanonical_list cn)))
    (polyDecodable_prod dp (polyDecodable_prod dn (polyDecodable_list dn)))
    (P := fun i => WellFormed i ∧ IrredundanceNumberBipartiteFeasible i) (fun x => ?_) polyCheck
    sound (Polynomial.C 24 * (Polynomial.X + 1) ^ 2) fun i h => ?_
  · cases h : bitDecode (α := Input) x <;> simp [irredundanceNumberBipartiteDec, h]
  · simpa using complete i h

end MetaMathlibExt.Complexity.NPComplete.IrredundanceNumberBipartite
