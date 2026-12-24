/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.SimpleGraph.PlanarFanOrder
import MathlibExt.Combinatorics.SimpleGraph.PlanarFanBoundary

/-!
# Certifying planarity by two vertex orders

Sweep a drawing by successively erasing free boundary vertices. In reverse, extend the
position order returned by the smaller graph in the gap left by each erasure. At the end
rank both orders so that the labels are strictly below the number of vertices.
-/

namespace SimpleGraph

open Finset MetaMathlibExt.FiveColor

namespace PlanarFan

variable {V : Type*} {G : SimpleGraph V} {D : Drawing G} {S F : Finset V}
  {L : V → V → Bool} {q : V → ℕ}

-- In a new component the leftmost vertex's vertical ray misses all nonincident edges.
private lemma start (D : Drawing G) (he : S.Nonempty) :
    ∃ F L q, Boundary D S F L q ∧ F.Nonempty := by
  classical
  obtain ⟨v, hv, hm⟩ := exists_min_image S D.x he
  refine ⟨{v}, fun _ _ => false, fun _ => 0, ⟨singleton_subset_iff.mpr hv, ?_, ?_, ?_⟩,
    singleton_nonempty _⟩
  · intro u a b hu ha hb _ _ _
    obtain rfl := mem_singleton.mp hu
    simp [hit, west, (hm a ha).not_gt, (hm b hb).not_gt]
  · intro a b ha hb e
    exact (e ((mem_singleton.mp ha).trans (mem_singleton.mp hb).symm)).elim
  · intro u a b c _ _ _ _ ua ub uc ab bc ac
    simpa only [fanAt, Bool.false_xor, Bool.xor_false] using precedes_trans D ua ub uc ab bc ac

-- The unmarked vertices have no obligations outside `S`. The last premise of `block`
-- records whether `b` was already marked or acquired a mark before the step at `v`.
private structure Layout (G : SimpleGraph V) (S F : Finset V) (q t p : V → ℕ) : Prop where
  time : Set.InjOn t S
  pos : Set.InjOn p S
  agree : ∀ a ∈ F, ∀ b ∈ F, p a < p b ↔ q a < q b
  block : ∀ v ∈ S, ∀ a ∈ S, ∀ b ∈ S, G.Adj v a → t v < t a → t v < t b → a ≠ b →
    (b ∈ F ∨ ∃ c ∈ S, G.Adj c b ∧ t c < t v) → (p a < p b ↔ p v < p b)

private lemma gap [DecidableEq V] (h : Boundary D S F L q) {v : V} (hv : v ∈ F)
    (p : V → ℕ) (he : ∀ a ∈ F.erase v, ∀ b ∈ F.erase v, p a < p b ↔ q a < q b) :
    ∃ k : ℕ, ∀ b ∈ F.erase v, k ≤ p b ↔ q v < q b := by
  let A := (F.erase v).filter fun a => q a < q v
  refine ⟨A.sup (fun a => p a + 1), fun b hb => ⟨fun e => ?_, fun e => ?_⟩⟩
  · by_contra! hn
    have hlt := hn.lt_of_ne (h.ne (mem_erase.mp hb).2 hv (mem_erase.mp hb).1)
    have hi := Finset.sup_le_iff.mp e b (mem_filter.mpr ⟨hb, hlt⟩)
    exact Nat.not_succ_le_self _ hi
  · apply Finset.sup_le_iff.mpr
    intro a ha
    obtain ⟨ha, hlt⟩ := mem_filter.mp ha
    exact (he a ha b hb).mpr (hlt.trans e)

private lemma extend [DecidableEq V] (h : Boundary D S F L q) {v : V} (hv : v ∈ F)
    {F' : Finset V} {q' p t : V → ℕ} (keep : F.erase v ⊆ F')
    (add : ∀ a ∈ S, G.Adj v a → a ∈ F')
    (old : ∀ a ∈ F.erase v, ∀ b ∈ F.erase v, q' a < q' b ↔ q a < q b)
    (against : ∀ a ∈ S, ∀ b ∈ F.erase v, G.Adj v a → a ≠ b → (q' a < q' b ↔ q v < q b))
    (s : Layout G (S.erase v) F' q' t p) : ∃ t p, Layout G S F q t p := by
  have eq (a) (ha : a ∈ F.erase v) (b) (hb : b ∈ F.erase v) : p a < p b ↔ q a < q b :=
    (s.agree a (keep ha) b (keep hb)).trans (old a ha b hb)
  obtain ⟨k, hk⟩ := gap h hv p eq
  let T := fun a => if a = v then 0 else t a + 1
  let P := fun a => if a = v then 2 * k else 2 * p a + 1
  have time (a) : T a = 0 ↔ a = v := by simp [T]
  have later {a b} (hab : T a < T b) : b ≠ v :=
    fun e => (Nat.not_lt_zero _ ((time b).mpr e ▸ hab))
  have pos (a b) (ha : a ≠ v) (hb : b ≠ v) : P a < P b ↔ p a < p b := by
    simp only [P, ite_eq_right ha, ite_eq_right hb]
    omega
  have first (b) (hb : b ∈ F.erase v) : P v < P b ↔ q v < q b := by
    rw [← hk b hb]
    simp only [P, ite_eq_left rfl, ite_eq_right (mem_erase.mp hb).1]
    omega
  refine ⟨T, P, ?_, ?_, ?_, ?_⟩
  · intro a ha b hb e
    by_cases ea : a = v
    · exact ea.trans ((time b).mp (e.symm.trans ((time a).mpr ea))).symm
    have eb : b ≠ v := fun eb => ea ((time a).mp (e.trans ((time b).mpr eb)))
    simp only [T, ite_eq_right ea, ite_eq_right eb, Nat.add_right_cancel_iff] at e
    exact s.time (mem_erase.mpr ⟨ea, ha⟩) (mem_erase.mpr ⟨eb, hb⟩) e
  · intro a ha b hb e
    by_cases ea : a = v
    · by_cases eb : b = v
      · exact ea.trans eb.symm
      rw [show P a = 2 * k from ite_eq_left ea, show P b = 2 * p b + 1 from ite_eq_right eb] at e
      omega
    by_cases eb : b = v
    · rw [show P a = 2 * p a + 1 from ite_eq_right ea, show P b = 2 * k from ite_eq_left eb] at e
      omega
    simp only [P, ite_eq_right ea, ite_eq_right eb] at e
    exact s.pos (mem_erase.mpr ⟨ea, ha⟩) (mem_erase.mpr ⟨eb, hb⟩) (by omega)
  · intro a ha b hb
    by_cases ea : a = v
    · subst a
      by_cases eb : b = v
      · simp [eb]
      exact first b (mem_erase.mpr ⟨eb, hb⟩)
    by_cases eb : b = v
    · subst b
      have he := hk a (mem_erase.mpr ⟨ea, ha⟩)
      have hn := h.ne ha hv ea
      simp only [P, ite_eq_right ea, ite_eq_left rfl]
      omega
    exact (pos a b ea eb).trans (eq a (mem_erase.mpr ⟨ea, ha⟩) b (mem_erase.mpr ⟨eb, hb⟩))
  · intro w hw a ha b hb wa ta tb ab marked
    have ea := later ta
    have eb := later tb
    rw [pos a b ea eb]
    by_cases ew : w = v
    · subst w
      have bf : b ∈ F.erase v := by
        refine mem_erase.mpr ⟨eb, marked.resolve_right ?_⟩
        rintro ⟨c, _, _, hc⟩
        exact (later hc) rfl
      exact (s.agree a (add a ha wa) b (keep bf)).trans
        ((against a ha b bf wa ab).trans (first b bf).symm)
    rw [pos w b ew eb]
    simp only [T, ite_eq_right ew, ite_eq_right ea, ite_eq_right eb, add_lt_add_iff_right] at ta tb
    refine s.block w (mem_erase.mpr ⟨ew, hw⟩) a (mem_erase.mpr ⟨ea, ha⟩) b
      (mem_erase.mpr ⟨eb, hb⟩) wa ta tb ab ?_
    rcases marked with bf | ⟨c, hc, cb, tc⟩
    · exact .inl (keep (mem_erase.mpr ⟨eb, bf⟩))
    by_cases ec : c = v
    · subst c; exact .inl (add b hb cb)
    simp only [T, ite_eq_right ec, ite_eq_right ew, add_lt_add_iff_right] at tc
    exact .inr ⟨c, mem_erase.mpr ⟨ec, hc⟩, cb, tc⟩

private lemma sweep (h : Boundary D S F L q) : ∃ t p, Layout G S F q t p := by
  classical
  induction S using Finset.strongInductionOn generalizing F L q with
  | _ S ih =>
    by_cases he : S.Nonempty
    · have step {F L q} (hh : Boundary D S F L q) (hf : F.Nonempty) :
          ∃ t p, Layout G S F q t p := by
        obtain ⟨v, hv, free⟩ := hh.exists_free hf
        obtain ⟨F', L', q', next, keep, add, old, against⟩ := hh.erase_free hv free
        obtain ⟨t, p, s⟩ := ih _ (erase_ssubset (hh.sub hv)) next
        exact extend hh hv keep add old against s
      by_cases hf : F.Nonempty
      · exact step h hf
      obtain ⟨_, _, _, init, hne⟩ := start D he
      obtain ⟨t, p, s⟩ := step init hne
      refine ⟨t, p, s.time, s.pos, fun a ha => (hf ⟨a, ha⟩).elim, ?_⟩
      intro w hw a ha b hb e ta tb ab marked
      exact s.block w hw a ha b hb e ta tb ab
        (.inr (marked.resolve_left fun bf => hf ⟨b, bf⟩))
    have hs := not_nonempty_iff_eq_empty.mp he
    have hf := not_nonempty_iff_eq_empty.mp (show ¬F.Nonempty from
      fun ⟨a, ha⟩ => he ⟨a, h.sub ha⟩)
    subst S F
    exact ⟨fun _ => 0, fun _ => 0, by constructor <;> simp⟩

private lemma bounded [Fintype V] (p : V → ℕ) (hp : Function.Injective p) :
    ∃ r : V → ℕ, Function.Injective r ∧ (∀ a, r a < Fintype.card V) ∧
      ∀ a b, r a < r b ↔ p a < p b := by
  classical
  let A (a : V) := univ.filter fun b => p b < p a
  have lt (a b) (e : p a < p b) : (A a).card < (A b).card := by
    apply card_lt_card
    refine ⟨fun x hx => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2.trans e⟩, ?_⟩
    exact fun he => lt_irrefl _ (mem_filter.mp (he (mem_filter.mpr ⟨mem_univ a, e⟩))).2
  refine ⟨fun a => (A a).card, ?_, ?_, ?_⟩
  · intro a b eq
    apply hp
    exact le_antisymm (not_lt.mp fun e => (lt b a e).ne' eq) (not_lt.mp fun e => (lt a b e).ne eq)
  · intro a
    apply (card_lt_iff_ne_univ _).mpr
    intro e
    exact lt_irrefl _ (mem_filter.mp (show a ∈ A a by rw [e]; exact mem_univ _)).2
  · intro a b
    refine ⟨fun e => ?_, lt a b⟩
    rcases lt_trichotomy (p a) (p b) with h | h | h
    · exact h
    · exact (e.ne (congrArg (fun x => (A x).card) (hp h))).elim
    · exact (e.not_gt (lt b a h)).elim

end PlanarFan

open PlanarFan

/-- A finite simple graph admits a crossing-free straight-line drawing exactly when it has
two injective vertex labellings below the number of vertices satisfying the fan order
condition. This includes the empty graph. -/
public theorem isPlanar_iff_fanOrders {V : Type*} [Fintype V] (G : SimpleGraph V) :
    G.IsPlanar ↔ ∃ t q : V → ℕ, Orders G t q ∧
      ∀ a, t a < Fintype.card V ∧ q a < Fintype.card V := by
  classical
  refine ⟨fun hg => ?_, fun ⟨_, _, h, _⟩ => h.visibleOrder.planar⟩
  rcases isEmpty_or_nonempty V with he | he
  · exact ⟨fun _ => 0, fun _ => 0,
      ⟨Function.injective_of_subsingleton _, Function.injective_of_subsingleton _,
        fun c => isEmptyElim c⟩, fun a => isEmptyElim a⟩
  obtain ⟨D⟩ := drawing_of_planar hg
  obtain ⟨F, L, q, init, -⟩ := start D (univ_nonempty (α := V))
  obtain ⟨t, p, s⟩ := sweep init
  obtain ⟨t', ht, bt, et⟩ := bounded t (by simpa using s.time)
  obtain ⟨p', hp, bp, ep⟩ := bounded p (by simpa using s.pos)
  refine ⟨t', p', ⟨ht, hp, ?_⟩, fun a => ⟨bt a, bp a⟩⟩
  intro c b v a cb va tc ta tb ab
  rw [ep, ep]
  exact s.block v (mem_univ _) a (mem_univ _) b (mem_univ _) va ((et _ _).mp ta)
    ((et _ _).mp tb) ab (.inr ⟨c, mem_univ _, cb, (et _ _).mp tc⟩)

end SimpleGraph
