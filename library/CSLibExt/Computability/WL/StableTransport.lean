/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.WLIdentification
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Logic.Equiv.Prod

/-!
# Replacement bijections and stability of Weisfeiler–Leman tuple colors

`tupleColor` and `tupleHistogram` are those of `CSLibExt.Computability.WLIdentification`.
The color type depends on the arity and round, not the graph. We keep graph tags on the
arguments even when the two graphs have the same order.

## References

* [The Mathlib Community, *Mathlib* (Equiv.ofFiberEquiv, Multiset.map_univ_val_equiv,
  Fin.consEquiv, Equiv.prodCongrRight and Function.update_comp_eq_of_injective)][mathlib-v4-36-0]
-/

open Function Finset

namespace CSLibExt.Computability.WLIdentification

variable {k r s : ℕ} {G H : Graph}

private lemma successor {v : Fin k → Fin G.order} {w : Fin k → Fin H.order} :
    tupleColor G k (r + 1) v = tupleColor H k (r + 1) w ↔
      tupleColor G k r v = tupleColor H k r w ∧
        ∃ e : Fin G.order ≃ Fin H.order, ∀ z i,
          tupleColor G k r (update v i z) = tupleColor H k r (update w i (e z)) := by
  classical
  let f := fun z i => tupleColor G k r (update v i z)
  let g := fun z i => tupleColor H k r (update w i z)
  change (tupleColor G k r v, univ.val.map f) = (tupleColor H k r w, univ.val.map g) ↔ _
  rw [Prod.mk.injEq]
  refine and_congr_right fun _ => ?_
  constructor
  · intro he
    have hc (a : Fin k → TupleColor k r) :
        Fintype.card {z // f z = a} = Fintype.card {z // g z = a} := by
      simp only [Fintype.card_subtype]
      have ha := congrArg (Multiset.count a) he
      rw [Multiset.count_map, Multiset.count_map] at ha
      simpa only [eq_comm, Finset.card_def, Finset.filter_val] using ha
    let fibers a := Fintype.equivOfCardEq (hc a)
    exact ⟨Equiv.ofFiberEquiv fibers, fun z i => congrFun (Equiv.ofFiberEquiv_map fibers z).symm i⟩
  · rintro ⟨e, he⟩
    have hf : f = g ∘ e := funext fun z => funext (he z)
    rw [hf, ← Multiset.map_map, Multiset.map_univ_val_equiv]

-- Each choice of the head vertex determines its own bijection on the remaining choices.
private lemma match_coordinates {n : ℕ} (f : Fin n → Fin k) (hf : Injective f)
    (v : Fin k → Fin G.order) (w : Fin k → Fin H.order)
    (h : tupleColor G k (r + n) v = tupleColor H k (r + n) w) :
    ∃ e : (Fin n → Fin G.order) ≃ (Fin n → Fin H.order), ∀ a,
      ∃ x y, tupleColor G k r x = tupleColor H k r y ∧
        (∀ i, x (f i) = a i ∧ y (f i) = e a i) ∧
        ∀ j, (∀ i, f i ≠ j) → x j = v j ∧ y j = w j := by
  induction n generalizing v w with
  | zero =>
    exact ⟨Equiv.ofUnique _ _, fun _ => ⟨v, w, h, fun i => Fin.elim0 i, fun _ _ => ⟨rfl, rfl⟩⟩⟩
  | succ n ih =>
    obtain ⟨_, b, hb⟩ := successor.mp h
    have ht := hf.comp (Fin.succ_injective n)
    choose e he using fun z => ih (f ∘ Fin.succ) ht (update v (f 0) z)
      (update w (f 0) (b z)) (hb z (f 0))
    let E := (Fin.consEquiv (fun _ : Fin (n + 1) => Fin G.order)).symm.trans
      ((Equiv.prodCongrRight e).trans ((b.prodCongr (Equiv.refl _)).trans
        (Fin.consEquiv (fun _ : Fin (n + 1) => Fin H.order))))
    refine ⟨E, fun a => ?_⟩
    obtain ⟨x, y, hxy, htail, hrest⟩ := he (a 0) (Fin.tail a)
    refine ⟨x, y, hxy, ?_, ?_⟩
    · intro i
      cases i using Fin.cases with
      | zero =>
        have h0 := hrest (f 0) (fun i => hf.ne (Fin.succ_ne_zero i))
        rw [update_self, update_self] at h0
        exact h0
      | succ i => exact htail i
    · intro j hj
      have h' := hrest j (fun i => hj i.succ)
      simpa only [update_of_ne (hj 0).symm] using h'

/-- **Bijection of replacement vertices.** For `k ≥ 1` and two finite simple graphs, equality
of the round-`r + 1` tuple colors means equality at round `r` and one vertex bijection matching
the round-`r` colors of replacements in every coordinate. The graphs can be identical. The
multiset argument also works for the empty tuple, so it does not require `_hk`. -/
public theorem replacement_bijection (k : ℕ) (_hk : 1 ≤ k) (G H : Graph) (r : ℕ)
    (v : Fin k → Fin G.order) (w : Fin k → Fin H.order) :
    tupleColor G k (r + 1) v = tupleColor H k (r + 1) w ↔
      tupleColor G k r v = tupleColor H k r w ∧
        ∃ e : Fin G.order ≃ Fin H.order, ∀ z i,
          tupleColor G k r (update v i z) = tupleColor H k r (update w i (e z)) :=
  successor

private lemma permute_coordinates (r : ℕ) (v : Fin k → Fin G.order) (w : Fin k → Fin H.order)
    (h : tupleColor G k r v = tupleColor H k r w) (π : Equiv.Perm (Fin k)) :
    tupleColor G k r (v ∘ π) = tupleColor H k r (w ∘ π) := by
  induction r generalizing v w with
  | zero =>
    simp only [tupleColor, TupleColor, Prod.mk.injEq] at h ⊢
    exact ⟨funext fun i => funext fun j => congrFun (congrFun h.1 (π i)) (π j),
      funext fun i => funext fun j => congrFun (congrFun h.2 (π i)) (π j)⟩
  | succ r ih =>
    obtain ⟨h₀, e, he⟩ := successor.mp h
    refine successor.mpr ⟨ih v w h₀, e, fun z i => ?_⟩
    rw [← update_comp_eq_of_injective v π.injective, ← update_comp_eq_of_injective w π.injective]
    exact ih _ _ (he z (π i))

/-- **Permutation of tuple coordinates.** For `k ≥ 1`, two `k`-tuples of equal color at round
`r` still have equal color after the same permutation of their positions, whether their graphs
are different or the same. The proof works in every arity, including zero, without `_hk`. -/
public theorem tupleColor_permute (k : ℕ) (_hk : 1 ≤ k) (G H : Graph) (r : ℕ)
    (v : Fin k → Fin G.order) (w : Fin k → Fin H.order)
    (h : tupleColor G k r v = tupleColor H k r w) (π : Equiv.Perm (Fin k)) :
    tupleColor G k r (v ∘ π) = tupleColor H k r (w ∘ π) :=
  permute_coordinates r v w h π

/-- Color a tagged tuple in its own graph, even when `G.order = H.order`. -/
@[expose] public def taggedColor (G H : Graph) (k r : ℕ) :
    (Fin k → Fin G.order) ⊕ (Fin k → Fin H.order) → TupleColor k r :=
  Sum.elim (tupleColor G k r) (tupleColor H k r)

private lemma earlier {v : Fin k → Fin G.order} {w : Fin k → Fin H.order}
    (hs : s ≤ r) (h : tupleColor G k r v = tupleColor H k r w) :
    tupleColor G k s v = tupleColor H k s w := by
  induction r, hs using Nat.le_induction with
  | base => exact h
  | succ r _ ih => exact ih (successor.mp h).1

-- The one-step implication at s supplies a matching on replacements at s. At each later
-- round, apply the induction hypothesis to every such replacement with that same matching.
private lemma stable_pair
    (h : ∀ v w, tupleColor G k s v = tupleColor H k s w →
      tupleColor G k (s + 1) v = tupleColor H k (s + 1) w) (hr : s ≤ r) :
    ∀ v w, tupleColor G k s v = tupleColor H k s w → tupleColor G k r v = tupleColor H k r w := by
  induction r, hr using Nat.le_induction with
  | base => exact fun _ _ hvw => hvw
  | succ r _ ih =>
    intro v w hvw
    obtain ⟨e, he⟩ := (successor.mp (h v w hvw)).2
    exact successor.mpr ⟨ih v w hvw, e, fun z i => ih _ _ (he z i)⟩

private lemma transport
    (hs : ∀ v w, tupleColor G k s v = tupleColor G k s w →
      tupleColor G k (s + 1) v = tupleColor G k (s + 1) w)
    (h : ∃ v w, tupleColor G k (s + k + 1) v = tupleColor H k (s + k + 1) w) :
    (∀ r, tupleHistogram G k r = tupleHistogram H k r) ∧
      ∀ r ≥ s, ∀ x y, taggedColor G H k s x = taggedColor G H k s y →
        taggedColor G H k r x = taggedColor G H k r y := by
  obtain ⟨v, w, hvw⟩ := h
  rw [Nat.add_right_comm] at hvw
  obtain ⟨e, he⟩ := match_coordinates (r := s + 1) (id : Fin k → Fin k) injective_id v w hvw
  have hem (a : Fin k → Fin G.order) :
      tupleColor G k (s + 1) a = tupleColor H k (s + 1) (e a) := by
    obtain ⟨x, y, hxy, hcoord, _⟩ := he a
    have hx : x = a := funext fun i => (hcoord i).1
    have hy : y = e a := funext fun i => (hcoord i).2
    rwa [hx, hy] at hxy
  have rep (x : (Fin k → Fin G.order) ⊕ (Fin k → Fin H.order)) :
      ∃ a, tupleColor G k s a = taggedColor G H k s x ∧
        tupleColor G k (s + 1) a = taggedColor G H k (s + 1) x := by
    rcases x with a | b
    · exact ⟨a, rfl, rfl⟩
    · obtain ⟨a, rfl⟩ := e.surjective b
      exact ⟨a, (successor.mp (hem a)).1, hem a⟩
  have step (x y) (hxy : taggedColor G H k s x = taggedColor G H k s y) :
      taggedColor G H k (s + 1) x = taggedColor G H k (s + 1) y := by
    obtain ⟨a, ha, ha'⟩ := rep x
    obtain ⟨b, hb, hb'⟩ := rep y
    exact ha'.symm.trans ((hs a b (ha.trans (hxy.trans hb.symm))).trans hb')
  have stable (r : ℕ) (hr : s ≤ r) : ∀ x y, taggedColor G H k s x = taggedColor G H k s y →
      taggedColor G H k r x = taggedColor G H k r y := by
    rintro (v | v) (w | w) h
    · exact stable_pair (G := G) (H := G) hs hr v w h
    · exact stable_pair (G := G) (H := H) (fun a b => step (.inl a) (.inr b)) hr v w h
    · exact stable_pair (G := H) (H := G) (fun a b => step (.inr a) (.inl b)) hr v w h
    · exact stable_pair (G := H) (H := H) (fun a b => step (.inr a) (.inr b)) hr v w h
  refine ⟨fun r => ?_, stable⟩
  have heq : tupleColor G k r = tupleColor H k r ∘ e := by
    funext a
    rcases le_total r s with hr | hr
    · exact earlier (hr.trans (Nat.le_succ s)) (hem a)
    · exact stable r hr (.inl a) (.inr (e a)) (successor.mp (hem a)).1
  rw [tupleHistogram, tupleHistogram, heq, ← Multiset.map_map, Multiset.map_univ_val_equiv]

/-- **Equality of all tuple histograms from one later match.** Let `k ≥ 1`. Suppose round `s`
color equality within `G` implies round `s + 1` equality there. If some tuple of `G` and some
tuple of `H` match at round `s + k + 1`, the two graphs have equal tuple histograms at every
round. No stability on `H` or equality of the orders is required. The proof also handles the
empty tuple, so it does not need `_hk`. -/
public theorem tupleHistogram_eq_of_match (k : ℕ) (_hk : 1 ≤ k) (G H : Graph) (s : ℕ)
    (hs : ∀ v w, tupleColor G k s v = tupleColor G k s w →
      tupleColor G k (s + 1) v = tupleColor G k (s + 1) w)
    (h : ∃ v w, tupleColor G k (s + k + 1) v = tupleColor H k (s + k + 1) w) :
    ∀ r : ℕ, tupleHistogram G k r = tupleHistogram H k r :=
  (transport hs h).1

/-- **Stability on the tagged union of tuples.** For `k ≥ 1`, suppose round `s` color equality
within `G` implies equality at `s + 1` and a pair of tuples across `G` and `H` matches at
`s + k + 1`. Any two tagged tuples with equal round-`s` colors agree at every round `r ≥ s`,
even if both lie in `H`. Each tag selects its own graph, including when the vertex sets agree.
The argument extends to arity zero and does not require `_hk`. -/
public theorem one_sided_stability (k : ℕ) (_hk : 1 ≤ k) (G H : Graph) (s : ℕ)
    (hs : ∀ v w, tupleColor G k s v = tupleColor G k s w →
      tupleColor G k (s + 1) v = tupleColor G k (s + 1) w)
    (h : ∃ v w, tupleColor G k (s + k + 1) v = tupleColor H k (s + k + 1) w) :
    ∀ r ≥ s, ∀ x y : (Fin k → Fin G.order) ⊕ (Fin k → Fin H.order),
      taggedColor G H k s x = taggedColor G H k s y →
        taggedColor G H k r x = taggedColor G H k r y :=
  (transport hs h).2

end CSLibExt.Computability.WLIdentification
