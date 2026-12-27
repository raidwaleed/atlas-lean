/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Phylogenetics.FewReticulationNetworkCounts
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Max

/-!
# Counting parent maps and marking a deleted arc

Labelling each parent's child slots turns the prescribed-degree count into a factorial.
Deleting either arc into the sole reticulation of a normal network marks two unary
vertices of a parent map. They are neither comparable nor siblings.
-/

namespace Domains.Biology.Phylogenetics.GeneralNetworkAsymptotics

open Relation FewReticulationNetworkCounts Digraph.SecondNeighborhood
noncomputable section

variable {V S : Type}

/-- A height strictly increasing from parent to child exists. -/
@[expose] public def Ranked (p : V → Option V) : Prop :=
  ∃ h : V → ℕ, ∀ u v, p v = some u → h u < h v

/-- The cardinality of the child set of `v` in `p`, zero for an infinite child set. -/
@[expose] public def degree (p : V → Option V) (v : V) : ℕ := Nat.card {w // p w = some v}

/-- Ranked parent maps with child counts `d`. -/
public abbrev Trees (d : V → ℕ) := {p : V → Option V // Ranked p ∧ ∀ v, degree p v = d v}

private abbrev Slots (o : S → V) := {x : S → V // Function.Injective x ∧
  ∃ h : V → ℕ, ∀ s, h (o s) < h (x s)}

variable [Fintype S] [Fintype V]

private theorem hit (o : S → V) (hs : 0 < Fintype.card S)
    (hv : Fintype.card V = Fintype.card S + 1) (v : V) (hm : ∀ s, o s ≠ v)
    (x : Slots o) : ∃ s, x.val s = v := by
  classical
  by_contra! hn
  let p : S → {u : V // u ≠ v} := fun s => ⟨x.val s, hn s⟩
  have hi : Function.Injective p := fun _ _ h => x.property.1 (congrArg Subtype.val h)
  have hb := (Fintype.bijective_iff_injective_and_card p).2 ⟨hi, by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, hv, Nat.add_sub_cancel]⟩
  obtain ⟨r, hr⟩ := x.property.2
  obtain ⟨a, -, ha⟩ := Finset.exists_min_image Finset.univ (fun i => r (o i))
    (Finset.univ_nonempty_iff.mpr (Fintype.card_pos_iff.mp hs))
  obtain ⟨b, he⟩ := hb.2 ⟨o a, hm a⟩
  have he' : x.val b = o a := congrArg Subtype.val he
  exact (not_lt_of_ge (ha b (Finset.mem_univ b))) (he' ▸ hr b)

private def splitSlots (o : S → V) (hs : 0 < Fintype.card S)
    (hv : Fintype.card V = Fintype.card S + 1) (v : V) (hm : ∀ s, o s ≠ v) :
    Slots o ≃ Σ i : S, {x : Slots o // x.val i = v} := by
  refine Equiv.ofBijective (fun x => ⟨(hit o hs hv v hm x).choose, x,
    (hit o hs hv v hm x).choose_spec⟩) ⟨?_, ?_⟩
  · intro x y h
    exact congrArg (fun z => z.2.val) h
  · rintro ⟨i, x, hi⟩
    have he := x.property.1 ((hit o hs hv v hm x).choose_spec.trans hi.symm)
    subst i
    exact ⟨x, rfl⟩

private def trim (o : S → V) (v : V) (hm : ∀ s, o s ≠ v) (i : S) :
    {x : Slots o // x.val i = v} ≃
      Slots (fun j : {s : S // s ≠ i} => (⟨o j.val, hm j.val⟩ : {u : V // u ≠ v})) := by
  classical
  let f : {x : Slots o // x.val i = v} →
      Slots (fun j : {s : S // s ≠ i} => (⟨o j.val, hm j.val⟩ : {u : V // u ≠ v})) := by
    intro x
    refine ⟨fun j => ⟨x.val.val j.val, fun h => j.property
      (x.val.property.1 (h.trans x.property.symm))⟩, ?_, ?_⟩
    · intro a b h
      exact Subtype.ext (x.val.property.1 (congrArg Subtype.val h))
    · obtain ⟨r, hr⟩ := x.val.property.2
      exact ⟨fun u => r u.val, fun j => hr j.val⟩
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · intro x y he
    refine Subtype.ext (Subtype.ext (funext fun j => ?_))
    by_cases h : j = i
    · subst j
      exact x.property.trans y.property.symm
    exact congrArg (fun z => (z.val ⟨j, h⟩).val) he
  · intro y
    let p : S → V := fun j => if h : j = i then v else (y.val ⟨j, h⟩).val
    have hi : Function.Injective p := by
      intro a b h
      by_cases ha : a = i <;> by_cases hb : b = i
      · exact ha.trans hb.symm
      · exact ((y.val ⟨b, hb⟩).property (by simpa [p, ha, hb] using h.symm)).elim
      · exact ((y.val ⟨a, ha⟩).property (by simpa [p, ha, hb] using h)).elim
      · have he : (⟨a, ha⟩ : {s : S // s ≠ i}) = ⟨b, hb⟩ :=
          y.property.1 (Subtype.ext (by simpa [p, ha, hb] using h))
        exact congrArg Subtype.val he
    obtain ⟨r, hr⟩ := y.property.2
    let r' : V → ℕ := fun u => if h : u ≠ v then r ⟨u, h⟩ else r ⟨o i, hm i⟩ + 1
    have hgt : ∀ j, r' (o j) < r' (p j) := by
      intro j
      by_cases h : j = i
      · subst j
        simp [p, r', hm]
      simpa only [p, dite_eq_right h, r', dite_eq_left (hm j),
        dite_eq_left (y.val ⟨j, h⟩).property, Subtype.coe_eta] using hr ⟨j, h⟩
    refine ⟨⟨⟨p, hi, r', hgt⟩, by simp [p]⟩, ?_⟩
    refine Subtype.ext (funext fun j => Subtype.ext ?_)
    change p j.val = (y.val j).val
    simp [p, j.property]

private theorem card_slots (n : ℕ) (S V : Type) [Fintype S] [Fintype V] (o : S → V)
    (hs : Fintype.card S = n) (hv : Fintype.card V = n + 1) :
    Nat.card (Slots o) = n.factorial := by
  classical
  induction n generalizing S V with
  | zero =>
    let _ := Fintype.card_eq_zero_iff.mp hs
    let _ : Unique (Slots o) := ⟨⟨⟨isEmptyElim, isEmptyElim, fun _ => 0, isEmptyElim⟩⟩,
      fun _ => Subtype.ext (funext isEmptyElim)⟩
    exact Nat.card_unique
  | succ n ih =>
    have hmiss : ¬ Function.Surjective o := fun h =>
      (show Fintype.card S < Fintype.card V by omega).not_ge (Fintype.card_le_of_surjective o h)
    obtain ⟨v, hv'⟩ := not_forall.mp hmiss
    have hm : ∀ s, o s ≠ v := fun s h => hv' ⟨s, h⟩
    rw [Nat.card_congr (splitSlots o (by omega) (by omega) v hm), Nat.card_sigma]
    have aux (i : S) : Nat.card {x : Slots o // x.val i = v} = n.factorial := by
      rw [Nat.card_congr (trim o v hm i)]
      apply ih
      · rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, hs]
        omega
      · rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, hv]
        omega
    simp only [aux]
    simp [hs, Nat.factorial_succ]

private abbrev Orders {d : V → ℕ} (p : Trees d) :=
  ∀ v, Fin (d v) ≃ {w // p.val w = some v}

private def slotEquiv (d : V → ℕ) :
    (Σ p : Trees d, Orders p) ≃ Slots (Sigma.fst (β := fun v => Fin (d v))) := by
  let index : (Σ p : Trees d, Orders p) → Slots (Sigma.fst (β := fun v => Fin (d v))) := by
    rintro ⟨p, e⟩
    refine ⟨fun i => (e i.1 i.2).val, ?_, ?_⟩
    · rintro ⟨v, i⟩ ⟨w, j⟩ h
      change (e v i).val = (e w j).val at h
      have hv := Option.some.inj ((e v i).property.symm.trans
        ((congrArg p.val h).trans (e w j).property))
      subst w
      rw [(e v).injective (Subtype.ext h)]
    · obtain ⟨r, hr⟩ := p.property.1
      exact ⟨r, fun i => hr _ _ (e i.1 i.2).property⟩
  have spec (p : Trees d) (e : Orders p) (w v : V) :
      p.val w = some v ↔ ∃ i, (index ⟨p, e⟩).val ⟨v, i⟩ = w := by
    constructor
    · intro h
      obtain ⟨i, hi⟩ := (e v).surjective ⟨w, h⟩
      exact ⟨i, congrArg Subtype.val hi⟩
    · rintro ⟨i, rfl⟩
      exact (e v i).property
  refine Equiv.ofBijective index ⟨?_, ?_⟩
  · rintro ⟨p, e⟩ ⟨q, f⟩ h
    have hp : p = q := by
      refine Subtype.ext (funext fun w => Option.ext fun v => ?_)
      rw [spec p e, spec q f, h]
    subst q
    have he : e = f := funext fun v => Equiv.ext fun i =>
      Subtype.ext (congrArg (fun z => z.val ⟨v, i⟩) h)
    rw [he]
  · intro x
    let p := fun w => (Function.partialInv x.val w).map Sigma.fst
    have hp (w v : V) : p w = some v ↔ ∃ i, x.val ⟨v, i⟩ = w := by
      simp only [p, Option.map_eq_some_iff, Sigma.exists]
      simp [x.property.1.isPartialInv _ _]
    let e (v : V) : Fin (d v) ≃ {w // p w = some v} := by
      refine Equiv.ofBijective (fun i => ⟨x.val ⟨v, i⟩, (hp _ _).2 ⟨i, rfl⟩⟩) ⟨?_, ?_⟩
      · intro i j h
        exact eq_of_heq (Sigma.mk.inj (x.property.1 (congrArg Subtype.val h))).2
      · rintro ⟨w, hw⟩
        obtain ⟨i, hi⟩ := (hp w v).1 hw
        exact ⟨i, Subtype.ext hi⟩
    have hr : Ranked p := by
      obtain ⟨r, hr⟩ := x.property.2
      refine ⟨r, fun v w h => ?_⟩
      obtain ⟨i, rfl⟩ := (hp w v).1 h
      exact hr ⟨v, i⟩
    have hd (v : V) : degree p v = d v := (Nat.card_congr (e v).symm).trans (Nat.card_fin _)
    exact ⟨⟨⟨p, hr, hd⟩, e⟩, rfl⟩

private theorem card_orders {d : V → ℕ} (p : Trees d) :
    Nat.card (Orders p) = ∏ v, (d v).factorial := by
  classical
  rw [Nat.card_pi]
  refine Finset.prod_congr rfl fun v _ => ?_
  have h : Fintype.card {w // p.val w = some v} = d v :=
    (Nat.card_eq_fintype_card.symm.trans (p.property.2 v))
  rw [Nat.card_eq_fintype_card, Fintype.card_equiv (Fintype.equivFinOfCardEq h).symm,
    Fintype.card_fin]

/-- When `|V| = 1 + ∑ v, d v`, counting ranked parent maps of degrees `d` on the finite
set `V` and ordering each child set gives the factorial of the degree sum. -/
public theorem card_trees (d : V → ℕ) (hv : Fintype.card V = (∑ v, d v) + 1) :
    Nat.card (Trees d) * ∏ v, (d v).factorial = (Fintype.card V - 1).factorial := by
  let _ := Fintype.ofFinite (Trees d)
  have h := card_slots (∑ v, d v) (Σ v, Fin (d v)) V Sigma.fst (by simp) hv
  rw [← Nat.card_congr (slotEquiv d), Nat.card_sigma] at h
  simp only [card_orders] at h
  simpa [hv, Nat.card_eq_fintype_card] using h

/-- The two vertices have different parents and neither is an ancestor of the other,
including paths of length zero. -/
@[expose] public def Apart (p : V → Option V) (a b : V) : Prop :=
  ¬ ReflTransGen (fun v w => p v = some w) a b ∧
  ¬ ReflTransGen (fun v w => p v = some w) b a ∧ p a ≠ p b

open scoped Classical in
/-- An ordered head and tail together with a ranked, single-rooted parent map on `V`.
The marks are apart and unary. Every other vertex has `degree` zero or two, where
zero also allows infinitely many children. -/
public abbrev PairCode (V : Type) :=
  {c : V × V × (V → Option V) // Ranked c.2.2 ∧ (∃! r, c.2.2 r = none) ∧
    Apart c.2.2 c.2.1 c.1 ∧ ∀ v, if v = c.1 ∨ v = c.2.1 then degree c.2.2 v = 1
      else degree c.2.2 v = 0 ∨ degree c.2.2 v = 2}

omit [Fintype V] in
private theorem normal_apart (p : V → Option V) (G : V → V → Prop) (a b : V)
    (hsub : ∀ x y, p y = some x → G x y) (hab : G a b)
    (hd : p b ≠ some a) (hr : ∃ x, p b = some x)
    (hacyc : ∀ v, ¬ TransGen G v v)
    (hn : ∀ u v w, G u v → G u w → TransGen G w v → False) : Apart p a b := by
  have lift : ∀ {x y}, ReflTransGen (fun v w => p v = some w) x y → ReflTransGen G y x := by
    intro x y h
    induction h with
    | refl => exact .refl
    | tail _ he ih => exact ih.head (hsub _ _ he)
  have hne : a ≠ b := fun e => hacyc b (.single (e ▸ hab))
  refine ⟨fun h => hacyc b (TransGen.tail' (lift h) hab), ?_, ?_⟩
  · intro h
    obtain ⟨z, path, hz⟩ := h.cases_tail.resolve_left hne
    have hzb : z ≠ b := fun he => hd (he ▸ hz)
    exact hn a b z hab (hsub _ _ hz)
      ((reflTransGen_iff_eq_or_transGen.mp (lift path)).resolve_left hzb.symm)
  · obtain ⟨x, hx⟩ := hr
    intro e
    exact hn x b a (hsub _ _ hx) (hsub _ _ (e.trans hx)) (.single hab)

private abbrev Normal (V : Type) [Fintype V] :=
  {x : Digraph V × V // IsNormal x.1 x.2 ∧ reticulationCount x.1 = 1}

private abbrev Cut (x : Normal V) :=
  Σ b : {v // IsReticulation x.val.1 v}, {a // x.val.1.Adj a b.val}

private theorem deletion (x : Normal V) (z : Cut x) :
    ∃ c : PairCode V, c.val.1 = z.1.val ∧ c.val.2.1 = z.2.val ∧ c.val.2.2 x.val.2 = none ∧
      ∀ u v, x.val.1.Adj u v ↔ c.val.2.2 v = some u ∨ (u = c.val.2.1 ∧ v = c.val.1) := by
  classical
  let G := x.val.1
  let r := x.val.2
  let b := z.1.val
  let a := z.2.val
  have hab : G.Adj a b := z.2.property
  have hb : inDegree G b = 2 := z.1.property
  obtain ⟨⟨⟨hacyc, -, hr, hrr, hdeg⟩, -⟩, hn⟩ := x.property.1
  have hbr : b ≠ r := by
    intro e
    rw [e, show inDegree G r = 0 from hr] at hb
    contradiction
  have hne : a ≠ b := fun e => hacyc.irrefl b (e ▸ hab)
  have unique : ∀ v, inDegree G v = 2 → v = b := by
    intro v hv
    have hs : Subsingleton {v // IsReticulation G v} :=
      (Nat.card_eq_one_iff_unique.mp x.property.2).1
    exact congrArg Subtype.val (hs.elim ⟨v, hv⟩ z.1)
  have other (v : V) (hv : v ≠ b) : outDegree G v = 0 ∨ outDegree G v = 2 := by
    by_cases e : v = r
    · exact .inr (e ▸ hrr)
    exact ((hdeg v e).resolve_right fun h => hv (unique v h.1)).2
  let P := fun v => {u | G.Adj u v ∧ ¬ (u = a ∧ v = b)}
  have rest (v : V) (hv : v ≠ b) : P v = {u | G.Adj u v} := by ext; simp [P, hv]
  have root : P r = ∅ := by
    rw [rest r hbr.symm]
    exact (Set.ncard_eq_zero (Set.toFinite _)).mp hr
  have single (v : V) (hv : v ≠ r) : ∃ u, P v = {u} := by
    apply Set.ncard_eq_one.mp
    by_cases e : v = b
    · subst v
      have he : P b = {u | G.Adj u b} \ {a} := by ext; simp [P]
      rw [he, Set.ncard_sdiff_singleton_of_mem (show a ∈ {u | G.Adj u b} from hab)]
      change inDegree G b - 1 = 1
      rw [hb]
    rw [rest v e]
    exact ((hdeg v hv).resolve_right fun h => e (unique v h.1)).1
  let p : V → Option V := fun v => if hv : v = r then none else some (single v hv).choose
  have hp (v u : V) : p v = some u ↔ G.Adj u v ∧ ¬ (u = a ∧ v = b) := by
    change p v = some u ↔ u ∈ P v
    by_cases hv : v = r
    · simp [hv, root, p]
    rw [(single v hv).choose_spec]
    simp [p, hv, eq_comm]
  have rank : Ranked p := by
    obtain ⟨σ, hσ⟩ := hacyc.exists_isTopologicalOrder
    exact ⟨fun v => (σ v).val, fun u v h => hσ ((hp v u).mp h).1⟩
  have hroot : ∃! v, p v = none := by
    refine ⟨r, by simp [p], fun v h => ?_⟩
    by_contra hv
    simp [p, hv] at h
  have apart : Apart p a b := normal_apart p G.Adj a b (fun u v h => ((hp v u).mp h).1)
    hab (fun h => ((hp b a).mp h).2 ⟨rfl, rfl⟩)
    ⟨(single b hbr).choose, by simp [p, hbr]⟩ hacyc hn
  have shape (v : V) : if v = b ∨ v = a then degree p v = 1
      else degree p v = 0 ∨ degree p v = 2 := by
    by_cases hva : v = a
    · subst v
      have ha : outDegree G a ≠ 0 := ((Set.ncard_pos (Set.toFinite _)).mpr
        (show (outNeighborhood G a).Nonempty from ⟨b, hab⟩)).ne'
      have he : {w | p w = some a} = outNeighborhood G a \ {b} := by
        ext w
        simp [hp, outNeighborhood]
      rw [ite_eq_left (.inr rfl)]
      change {w | p w = some a}.ncard = 1
      rw [he, Set.ncard_sdiff_singleton_of_mem (show b ∈ outNeighborhood G a from hab)]
      change outDegree G a - 1 = 1
      rw [(other a hne).resolve_left ha]
    have hd : degree p v = outDegree G v := by
      change {w | p w = some v}.ncard = (outNeighborhood G v).ncard
      congr 1
      ext w
      simp [hp, hva, outNeighborhood]
    rw [hd]
    split
    · next h =>
        have e := h.resolve_right hva
        subst v
        exact ((hdeg b hbr).resolve_left fun h => by have : inDegree G b = 1 := h.1; omega).2
    · next h => exact other v fun e => h (.inl e)
  refine ⟨⟨(b, a, p), rank, hroot, apart, shape⟩, rfl, rfl, by simp [p, r], ?_⟩
  intro u v
  change G.Adj u v ↔ p v = some u ∨ (u = a ∧ v = b)
  rw [hp]
  constructor
  · exact fun h => or_iff_not_imp_right.mpr fun h' => ⟨h, h'⟩
  · rintro (h | ⟨rfl, rfl⟩)
    · exact h.1
    · exact hab

private theorem normal_injection : Nonempty ((Σ x : Normal V, Cut x) ↪ PairCode V) := by
  choose f hf using (fun y : Σ x : Normal V, Cut x => deletion y.1 y.2)
  refine ⟨⟨f, ?_⟩⟩
  rintro ⟨x, z⟩ ⟨y, w⟩ he
  obtain ⟨hb, ha, hr, hg⟩ := hf ⟨x, z⟩
  obtain ⟨hb', ha', hr', hg'⟩ := hf ⟨y, w⟩
  rw [he] at hb ha hr hg
  have hx : x = y := by
    refine Subtype.ext (Prod.ext (Digraph.ext ?_) ?_)
    · exact funext fun u => funext fun v => propext ((hg u v).trans (hg' u v).symm)
    · exact (f ⟨y, w⟩).property.2.1.unique hr hr'
  subst y
  suffices z = w by rw [this]
  exact Sigma.ext (Subtype.ext (hb.symm.trans hb'))
    ((Subtype.heq_iff_coe_eq (by rw [hb.symm.trans hb']; exact fun _ => Iff.rfl)).2
      (ha.symm.trans ha'))

private theorem card_cut (x : Normal V) : Nat.card (Cut x) = 2 := by
  classical
  rw [Nat.card_sigma]
  have h (b : {v // IsReticulation x.val.1 v}) : Nat.card {a // x.val.1.Adj a b.val} = 2 :=
    b.property
  have h' : Fintype.card {v // IsReticulation x.val.1 v} = 1 :=
    Nat.card_eq_fintype_card.symm.trans x.property.2
  simp only [h]
  simp [h']

/-- The number of apart pair codes on `n` labels is at least twice the number of normal
networks on those labels with exactly one reticulation. -/
public theorem normal_le_pair (n : ℕ) :
    vertexLabelledNormalCount 1 n * 2 ≤ Nat.card (PairCode (Fin n)) := by
  classical
  let _ : Finite (Digraph (Fin n)) := Finite.of_injective Digraph.Adj (fun _ _ e => Digraph.ext e)
  let _ := Fintype.ofFinite (Normal (Fin n))
  obtain ⟨e⟩ := normal_injection (V := Fin n)
  have h := Nat.card_le_card_of_injective e e.injective
  rw [Nat.card_sigma] at h
  change Nat.card (Normal (Fin n)) * 2 ≤ _
  simp only [card_cut] at h
  simpa [Nat.card_eq_fintype_card] using h

end
end Domains.Biology.Phylogenetics.GeneralNetworkAsymptotics
