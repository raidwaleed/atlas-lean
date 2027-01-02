/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Phylogenetics.GeneralNetworkAsymptotics.ChildSlots
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Insertion of a unary vertex

Insert a new marked vertex immediately above any vertex, including the root. The ordered
marks remember its label. Contraction recovers the old parent map, and an old pair of
incomparable nonsiblings stays incomparable and nonsibling.
-/

namespace Domains.Biology.Phylogenetics.GeneralNetworkAsymptotics

open Relation Function
noncomputable section
variable {V W I J : Type}

/-- A regular code consists of distinct marked vertices and a ranked parent map with a
unique root. Each mark is unary. Every unmarked vertex has `degree` zero or two, where
zero also allows infinitely many children. -/
public abbrev Code (V I : Type) :=
  {x : (I → V) × (V → Option V) // Injective x.1 ∧ Ranked x.2 ∧ (∃! r, x.2 r = none) ∧
    (∀ i, degree x.2 (x.1 i) = 1) ∧ ∀ v, v ∉ Set.range x.1 → degree x.2 v = 0 ∨ degree x.2 v = 2}

/-- Regular codes whose marks at the two given positions are apart. -/
public abbrev ApartAt (V : Type) {I : Type} (a b : I) :=
  {c : Code V I // Apart c.val.2 (c.val.1 a) (c.val.1 b)}

/-- Roots together with the disjoint child sets account for every vertex of a parent map. -/
public theorem degree_sum [Fintype V] (p : V → Option V) :
    Nat.card {v // p v = none} + ∑ v, degree p v = Fintype.card V := by
  have h := Nat.card_congr (Equiv.sigmaFiberEquiv p)
  rw [Nat.card_sigma, Fintype.sum_option, Nat.card_eq_fintype_card (α := V)] at h
  exact h

private def relabel (e : V ≃ W) (p : V → Option V) (w : W) := e.optionCongr (p (e.symm w))

private theorem relabel_code (e : V ≃ W) (f : I ≃ J) (c : Code V I) :
    ∃ d : Code W J, (∀ i, d.val.1 (f i) = e (c.val.1 i)) ∧ d.val.2 = relabel e c.val.2 := by
  let m := e ∘ c.val.1 ∘ f.symm
  let p := c.val.2
  have hm (i : I) : m (f i) = e (c.val.1 i) := by simp [m]
  have hp (v : V) : relabel e p (e v) = e.optionCongr (p v) := by simp [relabel]
  have hd (v : V) : degree (relabel e p) (e v) = degree p v := by
    symm
    refine Nat.card_congr (Equiv.subtypeEquiv e fun w => ?_)
    rw [hp]
    exact (e.optionCongr.injective.eq_iff (a := p w) (b := some v)).symm
  refine ⟨⟨(m, relabel e p), e.injective.comp (c.property.1.comp f.symm.injective),
    ?_, ?_, ?_, ?_⟩, hm, rfl⟩
  · obtain ⟨h, hh⟩ := c.property.2.1
    refine ⟨h ∘ e.symm, fun u v huv => hh _ _ ?_⟩
    apply e.optionCongr.injective
    change relabel e p v = some (e (e.symm u))
    rw [e.apply_symm_apply]
    exact huv
  · obtain ⟨r, hr, hu⟩ := c.property.2.2.1
    refine ⟨e r, ?_, fun v hv => ?_⟩
    · change relabel e p (e r) = none
      rw [hp, show p r = none from hr]
      rfl
    · exact e.symm_apply_eq.mp (hu (e.symm v) (e.optionCongr.injective hv))
  · intro j
    obtain ⟨i, rfl⟩ := f.surjective j
    change degree (relabel e p) (m (f i)) = 1
    rw [hm, hd]
    exact c.property.2.2.2.1 i
  · intro w hw
    obtain ⟨v, rfl⟩ := e.surjective w
    change degree (relabel e p) (e v) = 0 ∨ degree (relabel e p) (e v) = 2
    rw [hd]
    apply c.property.2.2.2.2
    rintro ⟨i, rfl⟩
    exact hw ⟨f i, hm i⟩

private theorem apart_relabel (e : V ≃ W) {p : V → Option V} {a b : V} (h : Apart p a b) :
    Apart (relabel e p) (e a) (e b) := by
  have back {x y : V} (t : ReflTransGen (fun u v => relabel e p u = some v) (e x) (e y)) :
      ReflTransGen (fun u v => p u = some v) x y := by
    have h' : ∀ u v, relabel e p u = some v → p (e.symm u) = some (e.symm v) := by
      intro u v he
      apply e.optionCongr.injective
      change relabel e p u = some (e (e.symm v))
      rwa [e.apply_symm_apply]
    have t' : ReflTransGen (fun u v => p u = some v) (e.symm (e x)) (e.symm (e y)) :=
      ReflTransGen.lift e.symm (r := fun u v => relabel e p u = some v)
        (p := fun u v => p u = some v) h' _ _ t
    simpa using t'
  refine ⟨fun t => h.1 (back t), fun t => h.2.1 (back t), fun he => h.2.2 ?_⟩
  apply e.optionCongr.injective
  simpa only [relabel, e.symm_apply_apply] using he

section
variable [DecidableEq V]

private def graft (p : V → Option V) (u : V) : Option V → Option (Option V)
  | none => (p u).map some
  | some v => if v = u then some none else (p v).map some

private theorem child (p : V → Option V) (u v : V) :
    graft p u (some v) = some none ↔ v = u := by
  by_cases h : v = u
  · simp [graft, h]
  · cases hv : p v <;> simp [graft, h, hv]

private theorem recover (p q : V → Option V) (u v : V) (h : graft p u = graft q v) :
    u = v ∧ p = q := by
  have e : u = v := (child q v u).mp (h ▸ (child p u u).mpr rfl)
  subst v
  refine ⟨rfl, funext fun w => Option.map_injective (Option.some_injective _) ?_⟩
  by_cases hw : w = u
  · subst w
    exact congrFun h none
  · simpa only [graft, ite_eq_right hw] using congrFun h (some w)

private theorem reflect (p : V → Option V) (u : V) {a b : Option V}
    (h : ReflTransGen (fun x y => graft p u x = some y) a b) :
    ReflTransGen (fun x y => p x = some y) (a.getD u) (b.getD u) := by
  induction h with
  | refl => exact .refl
  | @tail v w _ he ih =>
    refine ih.trans ?_
    change graft p u v = some w at he
    cases v with
    | none =>
      obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.mp he
      exact .single hz
    | some v =>
      by_cases hv : v = u
      · rw [graft, ite_eq_left hv, Option.some.injEq] at he
        subst w
        subst v
        exact .refl
      · rw [graft, ite_eq_right hv] at he
        obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.mp he
        exact .single hz

private theorem apart_graft (p : V → Option V) (u : V) {a b : V} (h : Apart p a b) :
    Apart (graft p u) (some a) (some b) := by
  refine ⟨fun e => h.1 (reflect p u e), fun e => h.2.1 (reflect p u e), ?_⟩
  intro e
  by_cases ha : a = u
  · have hb := (child p u b).mp (e ▸ (child p u a).mpr ha)
    exact h.2.2 (by rw [ha, hb])
  by_cases hb : b = u
  · exact ha ((child p u a).mp (e.symm ▸ (child p u b).mpr hb))
  rw [graft, graft, ite_eq_right ha, ite_eq_right hb] at e
  exact h.2.2 (Option.map_injective (Option.some_injective _) e)

private theorem ranked_graft {p : V → Option V} (h : Ranked p) (u : V) : Ranked (graft p u) := by
  obtain ⟨r, hr⟩ := h
  refine ⟨fun w => w.elim (2 * r u + 1) (fun v => 2 * r v + 2), ?_⟩
  rintro a (_ | v) h
  · obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.mp h
    have := hr b u hb
    change 2 * r b + 2 < 2 * r u + 1
    omega
  · by_cases hv : v = u
    · subst v
      rw [graft, ite_eq_left rfl, Option.some.injEq] at h
      subst a
      exact Nat.lt_succ_self _
    · rw [graft, ite_eq_right hv] at h
      obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.mp h
      have := hr b v hb
      change 2 * r b + 2 < 2 * r v + 2
      omega

private theorem old_degree (p : V → Option V) (u v : V) :
    degree (graft p u) (some v) = degree p v := by
  symm
  let e := Equiv.swap none (some u)
  have he (w : V) : graft p u (e (some w)) = (p w).map some := by
    by_cases hw : w = u
    · simp [e, hw, graft]
    · simp [e, Equiv.swap_apply_def, hw, graft]
  refine Nat.card_congr (Equiv.ofBijective (fun w : {w // p w = some v} =>
    (⟨e (some w.val), by rw [he, w.property]; rfl⟩ : {w // graft p u w = some (some v)})) ⟨?_, ?_⟩)
  · exact fun _ _ h => Subtype.ext (Option.some.inj (e.injective (congrArg Subtype.val h)))
  · rintro ⟨w, hw⟩
    obtain ⟨_ | w, rfl⟩ := e.surjective w
    · simp [e, graft] at hw
    · rw [he] at hw
      exact ⟨⟨w, Option.map_injective (Option.some_injective _) hw⟩, rfl⟩

private theorem root_graft {p : V → Option V} (h : ∃! v, p v = none) (u : V) :
    ∃! v, graft p u v = none := by
  obtain ⟨v, hv, hu⟩ := h
  by_cases he : v = u
  · subst v
    refine ⟨none, by simp [graft, hv], ?_⟩
    rintro (_ | w) hw
    · rfl
    by_cases e : w = u
    · simp [graft, e] at hw
    · exact (e (hu w (by simpa [graft, e] using hw))).elim
  · refine ⟨some v, by simp [graft, hv, he], ?_⟩
    rintro (_ | w) hw
    · exact (he (hu u (by simpa [graft] using hw)).symm).elim
    by_cases e : w = u
    · simp [graft, e] at hw
    · exact congrArg some (hu w (by simpa [graft, e] using hw))

private def extend (c : Code V I) (u : V) : Code (Option V) (Option I) := by
  refine ⟨(Option.map c.val.1, graft c.val.2 u), Option.map_injective c.property.1,
    ranked_graft c.property.2.1 u, root_graft c.property.2.2.1 u, ?_, ?_⟩
  · rintro (_ | i)
    · change {w | graft c.val.2 u w = some none}.ncard = 1
      refine Set.ncard_eq_one.mpr ⟨some u, ?_⟩
      ext (_ | v)
      · cases h : c.val.2 u <;> simp [graft, h]
      · simp only [Set.mem_ofPred_eq, child, Set.mem_singleton_iff, Option.some.injEq]
    · exact (old_degree _ _ _).trans (c.property.2.2.2.1 i)
  · rintro (_ | v) hv
    · exact (hv ⟨none, rfl⟩).elim
    change degree (graft c.val.2 u) (some v) = 0 ∨ degree (graft c.val.2 u) (some v) = 2
    rw [old_degree]
    apply c.property.2.2.2.2
    rintro ⟨i, rfl⟩
    exact hv ⟨some i, rfl⟩

end

private theorem insertion {n : ℕ} (f : Option I ≃ J) (a b : I) :
    Nonempty ((ApartAt (Fin n) a b × Fin n × Fin (n + 1)) ↪
      ApartAt (Fin (n + 1)) (f (some a)) (f (some b))) := by
  let e := fun j : Fin (n + 1) => (finSuccEquiv' j).symm
  choose d hd using fun (x : ApartAt (Fin n) a b) (u : Fin n) (j : Fin (n + 1)) =>
    relabel_code (e j) f (extend x.val u)
  have sep (x : ApartAt (Fin n) a b) (u : Fin n) (j : Fin (n + 1)) :
      Apart (d x u j).val.2 ((d x u j).val.1 (f (some a))) ((d x u j).val.1 (f (some b))) := by
    rw [(hd x u j).1, (hd x u j).1, (hd x u j).2]
    exact apart_relabel (e j) (apart_graft _ u x.property)
  refine ⟨⟨fun z => ⟨d z.1 z.2.1 z.2.2, sep _ _ _⟩, ?_⟩⟩
  rintro ⟨x, u, j⟩ ⟨y, v, k⟩ h
  have he : d x u j = d y v k := congrArg Subtype.val h
  have mark (i : Option I) := ((hd x u j).1 i).symm.trans
    ((congrArg (fun z => z.val.1 (f i)) he).trans ((hd y v k).1 i))
  have hj : j = k := mark none
  subst k
  have hm : x.val.val.1 = y.val.val.1 := funext fun i =>
    Option.some.inj ((e j).injective (mark (some i)))
  have hg := (hd x u j).2.symm.trans
    ((congrArg (fun z => z.val.2) he).trans (hd y v j).2)
  have hgr : graft x.val.val.2 u = graft y.val.val.2 v := by
    funext w
    apply (e j).optionCongr.injective
    have hw := congrFun hg (e j w)
    simp only [relabel, Equiv.symm_apply_apply] at hw
    exact hw
  obtain ⟨rfl, hp⟩ := recover _ _ _ _ hgr
  exact Prod.ext (Subtype.ext (Subtype.ext (Prod.ext hm hp))) rfl

/-- Given `f : Option I ≃ J` with `J` finite, the number of codes on `n + 1` labels
apart at the transported positions is at least `n(n + 1)` times the old apart count. -/
public theorem apart_insert [Finite J] (n : ℕ) (f : Option I ≃ J) (a b : I) :
    Nat.card (ApartAt (Fin n) a b) * (n * (n + 1)) ≤
      Nat.card (ApartAt (Fin (n + 1)) (f (some a)) (f (some b))) := by
  obtain ⟨e⟩ := insertion (n := n) f a b
  simpa only [Nat.card_prod, Nat.card_fin] using Nat.card_le_card_of_injective e e.injective

private theorem pair_injection [Fintype I] (hI : Fintype.card I = 2) (a b : I) (hab : a ≠ b) :
    Nonempty (PairCode V ↪ ApartAt V a b) := by
  classical
  have cases' (i : I) : i = a ∨ i = b := by
    have h : ({a, b} : Finset I) = Finset.univ := Finset.eq_univ_of_card _
      (by simp [hab, hI])
    have hi : i ∈ ({a, b} : Finset I) := h.symm ▸ Finset.mem_univ i
    simpa using hi
  let m (c : PairCode V) := fun i => if i = a then c.val.2.1 else c.val.1
  have ma (c : PairCode V) : m c a = c.val.2.1 := by simp [m]
  have mb (c : PairCode V) : m c b = c.val.1 := by simp [m, hab.symm]
  let F : PairCode V → ApartAt V a b := by
    intro c
    obtain ⟨hr, hu, hp, hd⟩ := c.property
    refine ⟨⟨(m c, c.val.2.2), ?_, hr, hu, ?_, ?_⟩, ?_⟩
    · intro i j h
      have hn : c.val.2.1 ≠ c.val.1 := fun e => hp.2.2 (congrArg c.val.2.2 e)
      change m c i = m c j at h
      rcases cases' i with rfl | rfl <;> rcases cases' j with rfl | rfl
      · rfl
      · exact (hn ((ma c).symm.trans (h.trans (mb c)))).elim
      · exact (hn ((ma c).symm.trans (h.symm.trans (mb c)))).elim
      · rfl
    · intro i
      have h : m c i = c.val.1 ∨ m c i = c.val.2.1 := by
        by_cases hi : i = a <;> simp [m, hi]
      simpa only [ite_eq_left h] using hd (m c i)
    · intro v hv
      have h : ¬ (v = c.val.1 ∨ v = c.val.2.1) := by
        rintro (rfl | rfl)
        · exact hv ⟨b, mb c⟩
        · exact hv ⟨a, ma c⟩
      simpa only [ite_eq_right h] using hd v
    · change Apart c.val.2.2 (m c a) (m c b)
      rwa [ma, mb]
  refine ⟨⟨F, fun x y h => ?_⟩⟩
  have he : m x = m y := congrArg (fun c => c.val.val.1) h
  refine Subtype.ext (Prod.ext ?_ (Prod.ext ?_ (congrArg (fun c => c.val.val.2) h)))
  · rw [← mb, ← mb, he]
  · rw [← ma, ← ma, he]

/-- For distinct `a, b` in a two-element index set, the number of codes on `n` labels
apart at `a, b` is at least twice the one-reticulation normal count on those labels. -/
public theorem normal_le_apart [Fintype I] (hI : Fintype.card I = 2) (a b : I) (hab : a ≠ b)
    (n : ℕ) : FewReticulationNetworkCounts.vertexLabelledNormalCount 1 n * 2 ≤
      Nat.card (ApartAt (Fin n) a b) := by
  obtain ⟨e⟩ := pair_injection (V := Fin n) hI a b hab
  exact (normal_le_pair n).trans (Nat.card_le_card_of_injective e e.injective)

end
end Domains.Biology.Phylogenetics.GeneralNetworkAsymptotics
