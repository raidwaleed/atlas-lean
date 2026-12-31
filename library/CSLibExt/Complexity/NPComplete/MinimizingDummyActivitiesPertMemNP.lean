/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MinimizingDummyActivitiesPertDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier

/-!
# MINIMIZING DUMMY ACTIVITIES IN PERT NETWORKS belongs to NP

The task count is binary. We give arcs only for tasks incident to precedences. Every event
on a path from one task's end to another's start belongs to such a task: it is itself a start
or an end, so one of the two subpaths witnesses a precedence. Conversely the omitted tasks can
be restored on fresh, disjoint pairs of events.

The certificate lists task triples, dummy arcs and two strict reachability relations. In a
finite strict order, requiring each related pair to be an edge or to extend a related pair by
one edge rules out spurious reachability. The check quantifies only over lists in the input and
certificate, so it is polynomial-time on decoded values.
-/

namespace MetaMathlibExt.Complexity.NPComplete.MinimizingDummyActivitiesPert

open MetaMathlibExt BitstringEncoding Relation
open Cslib.Complexity.PolynomialEncoding
open FrameLoop (polyDecodable_nat polyDecodable_prod polyDecodable_list)

private abbrev Edges := List (ℕ × ℕ)
private abbrev Rows := List (ℕ × ℕ × ℕ)
private abbrev Cert := Rows × Edges × Edges × Edges
private abbrev Inst := MinimizingDummyActivitiesInstance

private abbrev event (T : Rows) (x : ℕ) : Prop := ∃ t ∈ T, t.2.1 = x ∨ t.2.2 = x

private abbrev network (T : Rows) (D : Edges) (x y : ℕ) : Prop :=
  (x, y) ∈ D ∨ ∃ t ∈ T, t.2 = (x, y)

/-- Strict order check, with a justification for every entry. Inclusion of all edges is
checked separately. -/
private abbrev justified (r : ℕ → ℕ → Prop) (R : Edges) : Prop :=
  ∀ e ∈ R, ¬ e.1 = e.2 ∧ (∀ f ∈ R, ¬ e.2 = f.1 ∨ (e.1, f.2) ∈ R) ∧
    (r e.1 e.2 ∨ ∃ f ∈ R, f.1 = e.1 ∧ r f.2 e.2)

private def check (i : Inst) (T : Rows) (D R S : Edges) : Bool :=
  decide i.2.1.Nodup && decide (0 < i.2.2) && decide (i.2.2 ≤ i.1) && decide (D.length ≤ i.2.2) &&
  decide (∀ e ∈ i.2.1, e.1 < i.1 ∧ e.2 < i.1 ∧ (∃ t ∈ T, t.1 = e.1) ∧
    (∃ t ∈ T, t.1 = e.2) ∧ e ∈ R) &&
  decide (∀ d ∈ D, event T d.1 ∧ event T d.2 ∧ d ∈ S) &&
  decide (∀ t ∈ T, t.1 < i.1 ∧ t.2 ∈ S ∧ ∀ u ∈ T,
    (t.1 = u.1 ↔ t.2 = u.2) ∧
    ((u.2.1 = t.2.2 ∨ (t.2.2, u.2.1) ∈ S) ↔ (t.1, u.1) ∈ R)) &&
  decide (justified (fun x y => (x, y) ∈ i.2.1) R) && decide (justified (network T D) S)

private theorem exact_order {r : ℕ → ℕ → Prop} {R : Edges} (h : justified r R)
    (he : ∀ x y, r x y → (x, y) ∈ R) :
    (∀ x, ¬ TransGen r x x) ∧ ∀ x y, TransGen r x y ↔ (x, y) ∈ R := by
  have tr (x y z : ℕ) (a : (x, y) ∈ R) (b : (y, z) ∈ R) : (x, z) ∈ R :=
    ((h _ a).2.1 _ b).resolve_left (· rfl)
  have sub (x y : ℕ) (p : TransGen r x y) : (x, y) ∈ R := by
    induction p with
    | single a => exact he _ _ a
    | tail _ b ih => exact tr _ _ _ ih (he _ _ b)
  refine ⟨fun x p => (h _ (sub x x p)).1 rfl, fun x y => ⟨sub x y, ?_⟩⟩
  let V := (R.map Prod.snd).toFinset
  let lt (a b : ↥V) := (a.val, b.val) ∈ R
  let : IsTrans _ lt := ⟨fun _ _ _ => tr _ _ _⟩
  let : Std.Irrefl lt := ⟨fun _ a => (h _ a).1 rfl⟩
  have mem {a b : ℕ} (ab : (a, b) ∈ R) : b ∈ V :=
    List.mem_toFinset.mpr (List.mem_map.mpr ⟨_, ab, rfl⟩)
  intro xy
  suffices ∀ b : ↥V, (x, b.val) ∈ R → TransGen r x b.val from this ⟨y, mem xy⟩ xy
  intro b
  induction b using (Finite.wellFounded_of_trans_of_irrefl lt).induction with
  | h b ih =>
    intro xb
    rcases (h _ xb).2.2 with a | ⟨⟨c, d⟩, cd, eq, db⟩
    · exact .single a
    · change c = x at eq
      subst c
      exact .tail (ih ⟨d, mem cd⟩ (he _ _ db) cd) db

private theorem justify {r : ℕ → ℕ → Prop} {R : Edges} (ha : ∀ x, ¬ TransGen r x x)
    (hr : ∀ x y, TransGen r x y ↔ (x, y) ∈ R) : justified r R := by
  rintro ⟨x, y⟩ xy
  have p := (hr x y).2 xy
  refine ⟨fun (e : x = y) => ha x (e.symm ▸ p), ?_, ?_⟩
  · rintro ⟨a, b⟩ ab
    by_cases e : y = a
    · exact .inr ((hr x b).1 (p.trans ((hr y b).2 (e ▸ ab))))
    · exact .inl e
  · rcases p with a | ⟨q, a⟩
    · exact Or.inl a
    · exact Or.inr ⟨_, (hr _ _).1 q, rfl, a⟩

/-- A path whose edges all come from an injective relabelling comes from a path. -/
private theorem reflect_path {α β : Type} {r : α → α → Prop} {s : β → β → Prop}
    {f : α → β} (hf : Function.Injective f)
    (h : ∀ a b, s a b → ∃ x y, f x = a ∧ f y = b ∧ r x y)
    {a b} (p : TransGen s a b) : ∃ x y, f x = a ∧ f y = b ∧ TransGen r x y := by
  induction p with
  | single e =>
    obtain ⟨x, y, rfl, rfl, e'⟩ := h _ _ e
    exact ⟨x, y, rfl, rfl, .single e'⟩
  | tail _ e ih =>
    obtain ⟨x, y, rfl, rfl, p⟩ := ih
    obtain ⟨u, v, eu, rfl, e'⟩ := h _ _ e
    obtain rfl := hf eu
    exact ⟨x, v, rfl, rfl, .tail p e'⟩

private theorem reflect_refl {α β : Type} {r : α → α → Prop} {s : β → β → Prop}
    {f : α → β} (hf : Function.Injective f)
    (h : ∀ a b, s a b → ∃ x y, f x = a ∧ f y = b ∧ r x y)
    {x y} (p : ReflTransGen s (f x) (f y)) : ReflTransGen r x y := by
  rcases reflTransGen_iff_eq_or_transGen.mp p with e | q
  · rw [hf e]
  obtain ⟨a, b, ea, eb, q'⟩ := reflect_path hf h q
  rw [← hf ea, ← hf eb]
  exact q'.to_reflTransGen

private theorem graph_path {i : Inst} (hb : ∀ e ∈ i.2.1, e.1 < i.1 ∧ e.2 < i.1)
    {x y} (p : TransGen (fun a b => (a, b) ∈ i.2.1) x y) :
    ∃ u v, u.val = x ∧ v.val = y ∧ TransGen (Graph i).Adj u v := by
  apply reflect_path (f := Fin.val) Fin.val_injective _ p
  intro a b ab
  exact ⟨⟨a, (hb _ ab).1⟩, ⟨b, (hb _ ab).2⟩, rfl, rfl, ab⟩

/-! ### Restoring omitted tasks -/

/-- Number the finitely many endpoints of an abstract network, retaining only arcs between
endpoints. -/
private theorem number_events {α : Type} {i : Inst} (f : Fin i.1 → α × α)
    (A : Finset (α × α)) (hinj : Function.Injective f) (ht : ∀ u, f u ∈ A)
    (hc : A.card ≤ i.1 + i.2.2) (ha : ∀ x, ¬ TransGen (fun a b => (a, b) ∈ A) x x)
    (hp : ∀ u v, ReflTransGen (fun a b => (a, b) ∈ A) (f u).2 (f v).1 ↔
      TransGen (Graph i).Adj u v)
    (hd : ∀ e ∈ A, (∃ u, (f u).1 = e.1 ∨ (f u).2 = e.1) ∧
      ∃ u, (f u).1 = e.2 ∨ (f u).2 = e.2) : MinimizingDummyActivitiesFeasible i := by
  classical
  let V := Finset.univ.image (fun u => (f u).1) ∪ Finset.univ.image (fun u => (f u).2)
  have mem (x) : x ∈ V ↔ ∃ u, (f u).1 = x ∨ (f u).2 = x := by
    simp [V, exists_or]
  let g (j : Fin V.card) : α := (V.equivFin.symm j).val
  have inj : Function.Injective g := fun _ _ e => V.equivFin.symm.injective (Subtype.ext e)
  have pre (x) (hx : x ∈ V) : ∃ j, g j = x := ⟨V.equivFin ⟨x, hx⟩, by simp [g]⟩
  choose l hl using fun u => pre (f u).1 ((mem _).2 ⟨u, .inl rfl⟩)
  choose r hr using fun u => pre (f u).2 ((mem _).2 ⟨u, .inr rfl⟩)
  let B := Finset.univ.filter fun p : Fin V.card × Fin V.card => (g p.1, g p.2) ∈ A
  have edge (x y) : (x, y) ∈ B ↔ (g x, g y) ∈ A := by simp [B]
  refine ⟨V.card, l, r, B, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j
    obtain ⟨u, h | h⟩ := (mem (g j)).1 (V.equivFin.symm j).property
    · exact ⟨u, .inl (inj ((hl u).trans h))⟩
    · exact ⟨u, .inr (inj ((hr u).trans h))⟩
  · intro u
    rw [edge, hl, hr]
    exact ht u
  · intro u v e
    apply hinj
    have := congrArg (Prod.map g g) e
    simpa [hl, hr] using this
  · refine le_trans (Finset.card_le_card_of_injOn (Prod.map g g) ?_ ?_) hc
    · exact fun p h => (edge p.1 p.2).1 h
    · exact fun _ _ _ _ e => Prod.ext (inj (congrArg Prod.fst e)) (inj (congrArg Prod.snd e))
  · exact fun j p => ha _ (TransGen.lift g (fun x y => (edge x y).1) _ _ p)
  · intro u v
    rw [← hp, ← hr, ← hl]
    refine ⟨ReflTransGen.lift g (fun x y => (edge x y).1) _ _, reflect_refl inj ?_⟩
    intro a b ab
    obtain ⟨x, hx⟩ := pre a ((mem a).2 (hd _ ab).1)
    obtain ⟨y, hy⟩ := pre b ((mem b).2 (hd _ ab).2)
    exact ⟨x, y, hx, hy, (edge x y).2 (by rwa [hx, hy])⟩

private theorem sound {i : Inst} {T : Rows} {D R S : Edges} (ok : check i T D R S = true) :
    WellFormed i ∧ MinimizingDummyActivitiesFeasible i := by
  classical
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, and_assoc] at ok
  obtain ⟨hn, hk, hkn, hdk, he, hd, ht, jr, js⟩ := ok
  obtain ⟨ac, er⟩ := exact_order jr (fun _ _ e => (he _ e).2.2.2.2)
  obtain ⟨an, es⟩ := exact_order js (by
    rintro x y (d | ⟨t, h, eq⟩)
    · exact (hd _ d).2.2
    · exact eq ▸ (ht _ h).2.1)
  have liftG (u v) (p : TransGen (Graph i).Adj u v) : (u.val, v.val) ∈ R :=
    (er _ _).1 (TransGen.lift Fin.val (fun _ _ e => e) _ _ p)
  have hb : ∀ e ∈ i.2.1, e.1 < i.1 ∧ e.2 < i.1 := fun e h => ⟨(he e h).1, (he e h).2.1⟩
  refine ⟨⟨hn, hb, fun u p => ac _ ((er _ _).2 (liftG u u p)), hk, hkn⟩, ?_⟩
  let L : ℕ → ℕ ⊕ (Fin i.1 × Bool) := Sum.inl
  let U (v : Fin i.1) (b : Bool) : ℕ ⊕ (Fin i.1 × Bool) := Sum.inr (v, b)
  have row (u : Fin i.1) : ∃ p : (ℕ ⊕ (Fin i.1 × Bool)) × (ℕ ⊕ (Fin i.1 × Bool)),
      (∀ t ∈ T, t.1 = u.val → p = (L t.2.1, L t.2.2)) ∧
      ((∃ t ∈ T, t.1 = u.val ∧ p = (L t.2.1, L t.2.2)) ∨ p = (U u false, U u true)) := by
    by_cases h : ∃ t ∈ T, t.1 = u.val
    · obtain ⟨t, a, b⟩ := h
      refine ⟨_, ?_, Or.inl ⟨t, a, b, rfl⟩⟩
      intro s c d
      rw [((ht _ a).2.2 _ c).1.mp (b.trans d.symm)]
    · exact ⟨_, fun t a b => (h ⟨t, a, b⟩).elim, Or.inr rfl⟩
  choose f hf using row
  have listed (t) (h : t ∈ T) : f ⟨t.1, (ht t h).1⟩ = (L t.2.1, L t.2.2) :=
    (hf _).1 t h rfl
  let A := Finset.univ.image f ∪ D.toFinset.image (Prod.map L L)
  let a (x y : ℕ ⊕ (Fin i.1 × Bool)) := (x, y) ∈ A
  have task (u) : f u ∈ A := Finset.mem_union_left _ (Finset.mem_image_of_mem _ (by simp))
  have edge (x y) (e : a x y) :
      (∃ j k, x = L j ∧ y = L k ∧ network T D j k) ∨
        ∃ u, x = U u false ∧ y = U u true := by
    rcases Finset.mem_union.mp e with h | h
    · obtain ⟨u, -, hu⟩ := Finset.mem_image.mp h
      rcases (hf u).2 with ⟨t, b, -, c⟩ | c
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (hu.symm.trans c)
        exact .inl ⟨_, _, rfl, rfl, .inr ⟨t, b, rfl⟩⟩
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (hu.symm.trans c)
        exact .inr ⟨u, rfl, rfl⟩
    · obtain ⟨⟨j, k⟩, d, eq⟩ := Finset.mem_image.mp h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq.symm
      exact .inl ⟨_, _, rfl, rfl, .inl (List.mem_toFinset.mp d)⟩
  have path (x y) (p : TransGen a x y) :
      (∃ j k, x = L j ∧ y = L k ∧ (j, k) ∈ S) ∨ ∃ u, x = U u false ∧ y = U u true := by
    induction p with
    | single e =>
      rcases edge _ _ e with ⟨j, k, rfl, rfl, q⟩ | h
      · exact .inl ⟨j, k, rfl, rfl, (es _ _).1 (.single q)⟩
      · exact .inr h
    | tail _ e ih =>
      rcases ih with ⟨j, k, rfl, rfl, q⟩ | ⟨u, rfl, rfl⟩ <;>
        rcases edge _ _ e with ⟨b, c, eq, rfl, bc⟩ | ⟨v, eq, rfl⟩ <;>
        simp only [L, U, Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq, reduceCtorEq, and_false] at eq
      subst b
      exact .inl ⟨j, c, rfl, rfl, (es _ _).1 (.tail ((es _ _).2 q) bc)⟩
  have liftN : network T D ≤ Function.onFun a L := by
    rintro x y (d | ⟨t, h, eq⟩)
    · exact Finset.mem_union_right _ (Finset.mem_image_of_mem (Prod.map L L)
        (List.mem_toFinset.mpr d))
    · have := task ⟨t.1, (ht t h).1⟩
      rw [listed t h, eq] at this
      exact this
  refine number_events f A ?_ task ?_ ?_ ?_ ?_
  · intro u v eq
    rcases (hf u).2 with ⟨t, b, c, d⟩ | d <;> rcases (hf v).2 with ⟨s, e, g, j⟩ | j <;>
      simp only [d, j, L, U, Prod.mk.injEq, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq,
        and_self, and_true] at eq
    · apply Fin.ext
      exact c.symm.trans ((((ht _ b).2.2 _ e).1.mpr (Prod.ext eq.1 eq.2)).trans g)
    · exact eq
  · refine (Finset.card_union_le _ _).trans (Nat.add_le_add ?_ ?_)
    · exact Finset.card_image_le.trans (by simp)
    · exact Finset.card_image_le.trans ((List.toFinset_card_le _).trans hdk)
  · intro x p
    rcases path _ _ p with ⟨j, k, rfl, e, jk⟩ | ⟨u, rfl, e⟩
    · obtain rfl := Sum.inl.inj e
      exact an _ ((es _ _).2 jk)
    · simp [U] at e
  · intro u v
    constructor
    · intro p
      have rr : (u.val, v.val) ∈ R := by
        rcases (hf u).2 with ⟨t, b, c, d⟩ | d <;> rcases (hf v).2 with ⟨s, e, g, j⟩ | j <;>
          rw [d, j] at p <;> rcases reflTransGen_iff_eq_or_transGen.mp p with eq | q
        all_goals
          first
          | simp only [L, U, Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq, reduceCtorEq,
              and_false] at eq
          | rcases path _ _ q with ⟨m, n, hm, hn, mn⟩ | ⟨w, hm, hn⟩ <;>
              simp only [L, U, Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq, reduceCtorEq,
                and_false] at hm hn
        · rw [← c, ← g]
          exact ((ht _ b).2.2 _ e).2.mp (.inl eq)
        · rw [← c, ← g]
          exact ((ht _ b).2.2 _ e).2.mp (.inr (by rw [hm, hn]; exact mn))
      obtain ⟨a', b', ea, eb, q⟩ := graph_path hb ((er _ _).2 rr)
      rwa [Fin.ext ea, Fin.ext eb] at q
    · intro p
      obtain ⟨w, uw, -⟩ := TransGen.head'_iff.mp p
      obtain ⟨z, -, zv⟩ := TransGen.tail'_iff.mp p
      obtain ⟨t, b, c⟩ := (he (u.val, w.val) uw).2.2.1
      obtain ⟨s, e, g⟩ := (he (z.val, v.val) zv).2.2.2.1
      rw [(hf u).1 _ b c, (hf v).1 _ e g]
      apply ReflTransGen.lift L liftN
      apply reflTransGen_iff_eq_or_transGen.mpr
      rw [es, ((ht _ b).2.2 _ e).2, c, g]
      exact liftG _ _ p
  · have used (x) (h : event T x) : ∃ u, (f u).1 = L x ∨ (f u).2 = L x := by
      obtain ⟨t, b, c⟩ := h
      refine ⟨⟨_, (ht _ b).1⟩, ?_⟩
      rw [listed _ b]
      exact c.imp (congrArg L) (congrArg L)
    intro e h
    rcases Finset.mem_union.mp h with h | h
    · obtain ⟨u, -, rfl⟩ := Finset.mem_image.mp h
      exact ⟨⟨u, .inl rfl⟩, ⟨u, .inr rfl⟩⟩
    · obtain ⟨d, b, rfl⟩ := Finset.mem_image.mp h
      have := hd _ (List.mem_toFinset.mp b)
      exact ⟨used _ this.1, used _ this.2.1⟩

/-! ### Restriction to incident tasks -/

/-- Let `V` be a finite set of at most `4 * N` natural numbers, each with an encoding of length at
most `N`. Listing a finite set of pairs of elements of `V` without repetition gives an encoding of
length at most `(4 * N) ^ 2 * (6 * N + 3)`. -/
private theorem length_toList_le {V : Finset ℕ} {N : ℕ} (hc : V.card ≤ 4 * N)
    (hv : ∀ x ∈ V, (bitEncode x).length ≤ N) {B : Finset (ℕ × ℕ)} (hB : B ⊆ V ×ˢ V) :
    (bitEncode B.toList).length ≤ (4 * N) ^ 2 * (6 * N + 3) := by
  refine (PolyRaw.length_encode_list_le _ (3 * N + 1) fun e he => ?_).trans
    (Nat.mul_le_mul ?_ (by omega))
  · obtain ⟨h₁, h₂⟩ := Finset.mem_product.mp (hB (Finset.mem_toList.mp he))
    have := hv _ h₁
    have := hv _ h₂
    rw [PolyRaw.length_encode_prod]
    omega
  · rw [Finset.length_toList, pow_two]
    exact (Finset.card_le_card hB).trans (Finset.card_product V V ▸ Nat.mul_le_mul hc hc)

/-- Let `V` be a finite set of at most `4 * N` natural numbers, each with an encoding of length at
most `N`, and let `r` relate only elements of `V`. Then some list contains exactly the pairs in the
transitive closure of `r` and has an encoding of length at most `(4 * N) ^ 2 * (6 * N + 3)`. -/
private theorem table {V : Finset ℕ} {N : ℕ} (hc : V.card ≤ 4 * N)
    (hv : ∀ x ∈ V, (bitEncode x).length ≤ N) (r : ℕ → ℕ → Prop)
    (h : ∀ a b, r a b → a ∈ V ∧ b ∈ V) : ∃ R : Edges,
      (∀ a b, TransGen r a b ↔ (a, b) ∈ R) ∧
        (bitEncode R).length ≤ (4 * N) ^ 2 * (6 * N + 3) := by
  classical
  refine ⟨((V ×ˢ V).filter fun e => TransGen r e.1 e.2).toList, fun a b => ?_,
    length_toList_le hc hv (Finset.filter_subset _ _)⟩
  simp only [Finset.mem_toList, Finset.mem_filter, Finset.mem_product]
  refine ⟨fun p => ⟨?_, p⟩, And.right⟩
  obtain ⟨x, hx, -⟩ := TransGen.head'_iff.mp p
  obtain ⟨y, -, hy⟩ := TransGen.tail'_iff.mp p
  exact ⟨(h _ _ hx).1, (h _ _ hy).2⟩

/-- Every walk between task endpoints can be projected if its edges on that walk can. -/
private theorem project_walk {α : Type} {r : α → α → Prop} {s : ℕ → ℕ → Prop}
    {a b : α} (f : α → ℕ) (p : ReflTransGen r a b)
    (h : ∀ x y, ReflTransGen r a x → r x y → ReflTransGen r y b → s (f x) (f y)) :
    ReflTransGen s (f a) (f b) := by
  induction p with
  | refl => exact .refl
  | tail q e ih =>
    exact .tail (ih fun x y p' e' q' => h x y p' e' (.tail q' e)) (h _ _ q e .refl)

private theorem complete {i : Inst} (hw : WellFormed i) (hf : MinimizingDummyActivitiesFeasible i) :
    ∃ c : Cert, check i c.1 c.2.1 c.2.2.1 c.2.2.2 = true ∧ (bitEncode c).length ≤
      2 * (2 * (bitEncode i).length * (10 * (bitEncode i).length + 5)) +
        5 * ((4 * (bitEncode i).length) ^ 2 * (6 * (bitEncode i).length + 3)) + 3 := by
  classical
  obtain ⟨hn, hb, ac, hk, hk'⟩ := hw
  obtain ⟨m, l, r, A, cover, task, inj, budget, dag, paths⟩ := hf
  obtain ⟨N, hN⟩ : ∃ N, N = (bitEncode i).length := ⟨_, rfl⟩
  rw [← hN]
  rw [PolyRaw.length_encode_prod, PolyRaw.length_encode_prod] at hN
  have ec : i.2.1.length ≤ N := (PolyRaw.length_le_encode_list i.2.1).trans (by omega)
  have len (x) (h : x < 2 * i.1) : (bitEncode x).length ≤ N := by
    have := PolyRaw.length_encode_nat_mono (two_mul i.1 ▸ h.le)
    have := PolyRaw.length_encode_add_le i.1 i.1
    omega
  let X := (i.2.1.map Prod.fst ++ i.2.1.map Prod.snd).toFinset
  have xEdge (e) (he : e ∈ i.2.1) : e.1 ∈ X ∧ e.2 ∈ X :=
    ⟨List.mem_toFinset.mpr (List.mem_append_left _ (List.mem_map_of_mem he)),
      List.mem_toFinset.mpr (List.mem_append_right _ (List.mem_map_of_mem he))⟩
  have xLt (x) (hx : x ∈ X) : x < 2 * i.1 := by
    rcases List.mem_append.mp (List.mem_toFinset.mp hx) with h | h
    · obtain ⟨e, he, rfl⟩ := List.mem_map.mp h
      have := (hb e he).1
      omega
    · obtain ⟨e, he, rfl⟩ := List.mem_map.mp h
      have := (hb e he).2
      omega
  have xcard : X.card ≤ 2 * i.2.1.length :=
    (List.toFinset_card_le _).trans (by simp [two_mul])
  let P := Finset.univ.filter (fun u : Fin i.1 => u.val ∈ X)
  have pm (u : Fin i.1) : u ∈ P ↔ u.val ∈ X := by simp [P]
  have pc : P.card ≤ 2 * i.2.1.length :=
    (Finset.card_le_card_of_injOn Fin.val (fun u h => (pm u).1 h)
      Fin.val_injective.injOn).trans xcard
  let V := P.image l ∪ P.image r
  have vm (x) : x ∈ V ↔ ∃ u ∈ P, l u = x ∨ r u = x := by
    simp only [V, Finset.mem_union, Finset.mem_image, and_or_left, exists_or]
  have vc : V.card ≤ 4 * i.2.1.length := by
    have h := (Finset.card_union_le (P.image l) (P.image r)).trans
      (Nat.add_le_add Finset.card_image_le Finset.card_image_le)
    exact h.trans (by omega)
  have mc : m ≤ 2 * i.1 := by
    let g (p : Fin i.1 × Bool) := if p.2 then r p.1 else l p.1
    have sur : Function.Surjective g := by
      intro x
      obtain ⟨u, h | h⟩ := cover x
      · exact ⟨(u, false), h⟩
      · exact ⟨(u, true), h⟩
    simpa [mul_comm] using Fintype.card_le_of_surjective g sur
  let Y := V.image Fin.val
  have yc : Y.card ≤ 4 * i.2.1.length := Finset.card_image_le.trans vc
  have yLt (x) (h : x ∈ Y) : x < 2 * i.1 := by
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp h
    exact a.isLt.trans_le mc
  let row (u : Fin i.1) := (u.val, (l u).val, (r u).val)
  let T := (P.image row).toList
  have tm (t) : t ∈ T ↔ ∃ u ∈ P, row u = t := by simp [T]
  have tr (u) (hu : u ∈ P) : row u ∈ T := (tm _).2 ⟨u, hu, rfl⟩
  have useV (x) (hx : x ∈ V) : event T x.val := by
    obtain ⟨u, hu, e⟩ := (vm _).1 hx
    exact ⟨_, tr u hu, e.imp (congrArg Fin.val) (congrArg Fin.val)⟩
  let B := Finset.univ.image (fun u => (l u, r u))
  let F := (A \ B).filter (fun e => e.1 ∈ V ∧ e.2 ∈ V)
  let D := (F.image (Prod.map Fin.val Fin.val)).toList
  have dm (e) : e ∈ D ↔ ∃ d ∈ F, Prod.map Fin.val Fin.val d = e := by simp [D]
  have dc : D.length ≤ i.2.2 := by
    have sub : B ⊆ A := Finset.image_subset_iff.mpr (fun u _ => task u)
    have cb : B.card = i.1 := by rw [Finset.card_image_of_injective _ inj]; simp
    rw [Finset.length_toList]
    refine Finset.card_image_le.trans ((Finset.card_filter_le _ _).trans ?_)
    rw [Finset.card_sdiff_of_subset sub, cb]
    omega
  have dv (e) (he : e ∈ D) : event T e.1 ∧ event T e.2 := by
    obtain ⟨d, h, rfl⟩ := (dm e).1 he
    obtain ⟨_, h₁, h₂⟩ := Finset.mem_filter.mp h
    exact ⟨useV _ h₁, useV _ h₂⟩
  have ev (x) (hx : event T x) : x ∈ Y := by
    obtain ⟨t, h, e⟩ := hx
    obtain ⟨u, hu, rfl⟩ := (tm _).1 h
    rcases e with e | e
    · exact Finset.mem_image.mpr ⟨l u, (vm _).2 ⟨u, hu, Or.inl rfl⟩, e⟩
    · exact Finset.mem_image.mpr ⟨r u, (vm _).2 ⟨u, hu, Or.inr rfl⟩, e⟩
  let a (x y : Fin m) := (x, y) ∈ A
  have back (x y) (p : network T D x y) : ∃ b c, b.val = x ∧ c.val = y ∧ a b c := by
    rcases p with h | ⟨t, h, e⟩
    · obtain ⟨⟨b, c⟩, hd, eq⟩ := (dm _).1 h
      exact ⟨b, c, (Prod.mk.inj eq).1, (Prod.mk.inj eq).2,
        (Finset.mem_sdiff.mp (Finset.mem_filter.mp hd).1).1⟩
    · obtain ⟨u, -, rfl⟩ := (tm _).1 h
      exact ⟨l u, r u, (Prod.mk.inj e).1, (Prod.mk.inj e).2, task u⟩
  have na (x) (p : TransGen (network T D) x x) : False := by
    obtain ⟨u, v, eu, ev', q⟩ := reflect_path Fin.val_injective back p
    obtain rfl := Fin.ext (eu.trans ev'.symm)
    exact dag _ q
  have reach (u v) : ReflTransGen (network T D) (r u).val (l v).val ↔
      TransGen (Graph i).Adj u v := by
    rw [← paths]
    refine ⟨reflect_refl Fin.val_injective back, fun p => project_walk Fin.val p ?_⟩
    intro x y px xy py
    have activeL (z) (hz : ReflTransGen a (r u) (l z)) : z ∈ P := by
      obtain ⟨w, -, e⟩ := TransGen.tail'_iff.mp ((paths u z).1 hz)
      exact (pm z).2 (xEdge (w.val, z.val) e).2
    have activeR (z) (hz : ReflTransGen a (r z) (l v)) : z ∈ P := by
      obtain ⟨w, e, -⟩ := TransGen.head'_iff.mp ((paths z v).1 hz)
      exact (pm z).2 (xEdge (z.val, w.val) e).1
    have onPath (b) (p₁ : ReflTransGen a (r u) b) (p₂ : ReflTransGen a b (l v)) : b ∈ V := by
      obtain ⟨z, h | h⟩ := cover b
      · exact (vm _).2 ⟨z, activeL _ (h.symm ▸ p₁), .inl h⟩
      · exact (vm _).2 ⟨z, activeR _ (h.symm ▸ p₂), .inr h⟩
    by_cases h : (x, y) ∈ B
    · obtain ⟨z, -, e⟩ := Finset.mem_image.mp h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
      exact .inr ⟨_, tr z (activeL z px), rfl⟩
    · exact .inl ((dm _).2 ⟨(x, y), Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨xy, h⟩,
        onPath x px (.head xy py), onPath y (.tail px xy) py⟩, rfl⟩)
  obtain ⟨R, er, lr⟩ := table (xcard.trans (by omega)) (fun x h => len x (xLt x h))
    (fun x y => (x, y) ∈ i.2.1) (fun _ _ => xEdge _)
  obtain ⟨S, es, ls⟩ := table (yc.trans (by omega)) (fun x h => len x (yLt x h)) (network T D) (by
    rintro x y (d | ⟨t, h, e⟩)
    · exact ⟨ev _ (dv _ d).1, ev _ (dv _ d).2⟩
    · exact ⟨ev _ ⟨t, h, .inl (congrArg Prod.fst e)⟩, ev _ ⟨t, h, .inr (congrArg Prod.snd e)⟩⟩)
  refine ⟨(T, D, R, S), ?_, ?_⟩
  · simp only [check, Bool.and_eq_true, decide_eq_true_eq, and_assoc]
    refine ⟨hn, hk, hk', dc, ?_, ?_, ?_, justify ?_ er, justify na es⟩
    · intro e h
      exact ⟨(hb e h).1, (hb e h).2, ⟨_, tr ⟨_, (hb e h).1⟩ ((pm _).2 (xEdge e h).1), rfl⟩,
        ⟨_, tr ⟨_, (hb e h).2⟩ ((pm _).2 (xEdge e h).2), rfl⟩, (er _ _).1 (.single h)⟩
    · exact fun d h => ⟨(dv _ h).1, (dv _ h).2, (es _ _).1 (.single (.inl h))⟩
    · intro t b
      obtain ⟨u, hu, rfl⟩ := (tm _).1 b
      refine ⟨u.isLt, (es _ _).1 (.single (.inr ⟨_, tr u hu, rfl⟩)), ?_⟩
      intro s c
      obtain ⟨v, -, rfl⟩ := (tm _).1 c
      dsimp only [row]
      refine ⟨⟨fun h => by rw [Fin.ext h], fun h => congrArg Fin.val (inj
        (Prod.ext (Fin.ext (Prod.mk.inj h).1) (Fin.ext (Prod.mk.inj h).2)))⟩, ?_⟩
      rw [← es, ← reflTransGen_iff_eq_or_transGen, reach, ← er]
      refine ⟨fun q => TransGen.lift Fin.val (fun _ _ e => e) _ _ q, fun p => ?_⟩
      obtain ⟨j, k, hj, hk'', q⟩ := graph_path hb p
      rwa [Fin.ext hj, Fin.ext hk''] at q
    · intro x p
      obtain ⟨u, v, eu, ev', q⟩ := graph_path hb p
      obtain rfl := Fin.ext (eu.trans ev'.symm)
      exact ac _ q
  · have ld : (bitEncode D).length ≤ _ := length_toList_le (yc.trans (by omega))
      (fun x h => len x (yLt x h)) fun e h => by
        have := dv e (Finset.mem_toList.mpr h)
        exact Finset.mem_product.mpr ⟨ev _ this.1, ev _ this.2⟩
    have lt := (PolyRaw.length_encode_list_le T (5 * N + 2) fun t h => by
      obtain ⟨u, -, rfl⟩ := (tm _).1 h
      have := len u (by omega)
      have := len (l u) ((l u).isLt.trans_le mc)
      have := len (r u) ((r u).isLt.trans_le mc)
      simp only [row, PolyRaw.length_encode_prod]
      omega).trans (Nat.mul_le_mul_right _ ((Finset.length_toList _).trans_le
        (Finset.card_image_le.trans (pc.trans (Nat.mul_le_mul_left 2 ec)))))
    simp only [PolyRaw.length_encode_prod]
    linarith

/-! ### Membership -/

private theorem polyRaw_check : PolyRaw fun z : Inst × Cert =>
    check z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2 := by
  simp only [check, Bool.decide_and, Bool.decide_or, decide_not, List.decide_forall_mem,
    List.decide_exists_mem, ← not_lt, ← List.dedup_eq_self, ← decide_eq_decide]
  fun_prop

/-- **MINIMIZING DUMMY ACTIVITIES IN PERT NETWORKS belongs to NP.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem minimizingDummyActivities_mem_NP :
    minimizingDummyActivitiesDec ∈ Cslib.Complexity.NP := by
  have cn := polyCanonical_nat
  have dn := polyDecodable_nat
  have ce := polyCanonical_list (polyCanonical_prod cn cn)
  have de := polyDecodable_list (polyDecodable_prod dn dn)
  refine mem_NP_of_polyRaw (polyCanonical_prod cn (polyCanonical_prod ce cn))
    (polyDecodable_prod dn (polyDecodable_prod de dn))
    (polyCanonical_prod (polyCanonical_list (polyCanonical_prod cn (polyCanonical_prod cn cn)))
      (polyCanonical_prod ce (polyCanonical_prod ce ce)))
    (polyDecodable_prod (polyDecodable_list (polyDecodable_prod dn (polyDecodable_prod dn dn)))
      (polyDecodable_prod de (polyDecodable_prod de de)))
    (P := fun i => WellFormed i ∧ MinimizingDummyActivitiesFeasible i) (fun x => ?_) polyRaw_check
    (fun _ _ => sound)
    (2 * (2 * .X * (10 * .X + 5)) + 5 * ((4 * .X) ^ 2 * (6 * .X + 3)) + 3) fun i h => ?_
  · cases hx : bitDecode (α := Inst) x <;> simp [minimizingDummyActivitiesDec, hx]
  · obtain ⟨c, hc, hl⟩ := complete h.1 h.2
    exact ⟨c, hc, by simpa using hl⟩

end MetaMathlibExt.Complexity.NPComplete.MinimizingDummyActivitiesPert
