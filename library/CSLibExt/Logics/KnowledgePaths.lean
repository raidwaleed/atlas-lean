/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Cslib.Foundations.Relation.RelatesInSteps
public import CSLibExt.Logics.Epistemic.CommonKnowledgeStages
public import Mathlib.Data.Set.Lattice.Image
public import Mathlib.Logic.Function.Iterate
public import Mathlib.Order.Bounds.Defs

/-!
# Box iterates and the two path conventions for common knowledge

`Relation.RelatesInSteps` counts edges, not distinct worlds. `Relation.TransGen` allows
all positive lengths, while `Relation.ReflTransGen` also tests the starting world.
This difference matters even at a world with no successors.
-/

open Set Relation Cslib.Epistemic

namespace KnowledgePaths

variable {W : Type*}

/-- The box of `X` under `R` consists of worlds whose every `R`-successor lies in `X`. -/
@[expose] public def box (R : W → W → Prop) (X : Set W) : Set W :=
  {w | ∀ v, R w v → v ∈ X}

variable (R : W → W → Prop) (X : Set W)

private theorem box_mono : Monotone (box R) :=
  fun _ _ h _ hw v hv => h (hw v hv)

private theorem box_iInter {ι : Sort*} (F : ι → Set W) :
    box R (⋂ i, F i) = ⋂ i, box R (F i) := by
  ext w
  constructor
  · exact fun h => mem_iInter.mpr fun i v hv => mem_iInter.mp (h v hv) i
  · exact fun h v hv => mem_iInter.mpr fun i => mem_iInter.mp h i v hv

private theorem box_sInter (S : Set (Set W)) : box R (⋂₀ S) = ⋂₀ (box R '' S) := by
  rw [sInter_eq_biInter, sInter_image, box_iInter]
  simp_rw [box_iInter]

private theorem box_iterate (n : ℕ) :
    (box R)^[n] X = {w | ∀ z, RelatesInSteps R w z n → z ∈ X} := by
  induction n with
  | zero => ext w; simp [RelatesInSteps.zero_iff]
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih]
    ext w
    constructor
    · intro h z hz
      obtain ⟨v, hv, hvz⟩ := hz.succ'
      exact h v hv z hvz
    · intro h v hv z hvz
      exact h z (RelatesInSteps.succ'_iff.mpr ⟨v, hv, hvz⟩)

private theorem all_eq_inter : box (ReflTransGen R) X = X ∩ box (TransGen R) X := by
  ext w
  constructor
  · exact fun h => ⟨h w .refl, fun z hz => h z hz.to_reflTransGen⟩
  · intro h z hz
    rcases reflTransGen_iff_eq_or_transGen.mp hz with rfl | hpath
    · exact h.1
    · exact h.2 z hpath

private theorem positive_eq_box : box (TransGen R) X = box R (box (ReflTransGen R) X) := by
  ext w
  constructor
  · exact fun h v hv z hz => h z (TransGen.head' hv hz)
  · intro h z hz
    obtain ⟨v, hv, hvz⟩ := TransGen.head'_iff.mp hz
    exact h v hv z hvz

private theorem all_eq_iterates : box (ReflTransGen R) X = ⋂ n : ℕ, (box R)^[n] X := by
  simp_rw [box_iterate]
  ext w
  constructor
  · exact fun h => mem_iInter.mpr fun _ z hz => h z hz.reflTransGen
  · intro h z hz
    obtain ⟨n, hn⟩ := hz.relatesInSteps
    exact mem_iInter.mp h n z hn

private theorem all_greatest :
    IsGreatest {Y | X ∩ box R Y = Y} (box (ReflTransGen R) X) := by
  constructor
  · change X ∩ box R (box (ReflTransGen R) X) = box (ReflTransGen R) X
    rw [← positive_eq_box, ← all_eq_inter]
  · intro Y hY w hw z hz
    change X ∩ box R Y = Y at hY
    have step {v : W} (hv : v ∈ Y) : v ∈ X ∩ box R Y := hY.symm ▸ hv
    have hy : z ∈ Y := by
      induction hz with
      | refl => exact hw
      | tail _ h ih => exact (step ih).2 _ h
    exact (step hy).1

-- A fixed point Y of the positive-step operator gives a fixed point X ∩ Y of the other one.
private theorem positive_greatest :
    IsGreatest {Y | box R (X ∩ Y) = Y} (box (TransGen R) X) := by
  constructor
  · change box R (X ∩ box (TransGen R) X) = box (TransGen R) X
    rw [← all_eq_inter, ← positive_eq_box]
  · intro Y hY
    change box R (X ∩ Y) = Y at hY
    have h : X ∩ Y ⊆ box (ReflTransGen R) X :=
      (all_greatest R X).2 (show X ∩ box R (X ∩ Y) = X ∩ Y by rw [hY])
    rw [← hY, positive_eq_box]
    exact box_mono R h

private theorem terminal (w : W) (h : ∀ v, ¬ R w v) :
    w ∈ box (TransGen R) X ∧ (w ∈ box (ReflTransGen R) X ↔ w ∈ X) := by
  have hp : w ∈ box (TransGen R) X := by
    rw [positive_eq_box]
    exact fun v hv => (h v hv).elim
  rw [all_eq_inter, mem_inter_iff, and_iff_left hp]
  exact ⟨hp, Iff.rfl⟩

/-- **Iterates of the box operator of a relation and paths.** For any binary relation `R`,
box preserves arbitrary intersections, including the empty intersection, and is monotone.
Its `n`th iterate tests membership in `X` at the end of every path of exactly `n` edges.
Worlds may repeat. Testing all positive lengths gives the greatest fixed point `A` of
`Y ↦ box R (X ∩ Y)`. Including length zero gives the greatest fixed point `C` of
`Y ↦ X ∩ box R Y`. They satisfy `C = X ∩ A` and `A = box R C`.

At a world without successors the positive test is vacuous and the other tests `X`.
Thus for the empty relation `A` is universal and `C = X`. For a transitive relation
one step suffices for `A`, and for a reflexive relation `A = C`.

The statement and proof for arbitrary relations are derived here. The reference is
background on iterated group knowledge and paths only.

Source: [J. Y. Halpern and Y. Moses, *Knowledge and Common Knowledge in a Distributed
Environment*, Journal of the ACM 37(3), 549–587
(1990, §6)][halpern1990knowledge] (not read; unverified). -/
public theorem both_path_conventions :
    let B := box R
    let A := box (TransGen R) X
    let C := box (ReflTransGen R) X
    Monotone B ∧ B univ = univ ∧ (∀ S : Set (Set W), B (⋂₀ S) = ⋂₀ (B '' S)) ∧
    (∀ n, B^[n] X = {w | ∀ z, RelatesInSteps R w z n → z ∈ X}) ∧
    A = (⋂ n : ℕ, B^[n + 1] X) ∧ C = (⋂ n : ℕ, B^[n] X) ∧
    IsGreatest {Y | B (X ∩ Y) = Y} A ∧ IsGreatest {Y | X ∩ B Y = Y} C ∧
    C = X ∩ A ∧ A = B C ∧ (∀ w, (∀ z, ¬ R w z) → w ∈ A ∧ (w ∈ C ↔ w ∈ X)) ∧
    ((∀ w z, ¬ R w z) → A = univ ∧ C = X) ∧
    ((∀ x y z, R x y → R y z → R x z) → A = B X) ∧ ((∀ w, R w w) → C = A) := by
  refine ⟨box_mono R, eq_univ_of_forall (fun _ _ _ => trivial), box_sInter R, box_iterate R X,
    ?_, all_eq_iterates R X, positive_greatest R X, all_greatest R X, all_eq_inter R X,
    positive_eq_box R X, terminal R X, ?_, ?_, ?_⟩
  · rw [positive_eq_box, all_eq_iterates, box_iInter]
    simp_rw [Function.iterate_succ_apply']
  · intro h
    exact ⟨eq_univ_of_forall fun w => (terminal R X w (h w)).1,
      Set.ext fun w => (terminal R X w (h w)).2⟩
  · intro ht
    let : IsTrans W R := ⟨ht⟩
    rw [transGen_eq_self]
  · intro hr
    let : Std.Refl R := ⟨hr⟩
    rw [reflTransGen_eq_transGen]

/-- **Common knowledge as a greatest fixed point.** In an epistemic model with arbitrary
accessibility relations, let `R` be the union `groupRel M G` for a possibly empty group
`G`. Write `E` for `everyoneKnows M G`. For an event `P`, requiring `P` at the end of
every positive-length group path gives the intersection `A` of the positive iterates of
`E` on `P`, the greatest fixed point of `Y ↦ E (P ∩ Y)`. Allowing zero steps as in
`Cslib.Epistemic.Sat` gives `C = P ∩ A`, and `A = E C`.

For the empty group `A` is universal and `C = P`. At a world with no group successor,
`A` holds and `C` is equivalent to `P`. For a singleton group with a transitive relation,
`A = E P`. If `R` is reflexive, then `C = A`. In particular `R` is reflexive for any
nonempty group whose members all have reflexive relations.

These statements for arbitrary frames are derived here using `Cslib.Epistemic.Model`,
`groupRel` and `everyoneKnows`. The article below concerns view-based knowledge.

Source: [J. Y. Halpern and Y. Moses, *Knowledge and Common Knowledge in a Distributed
Environment*, Journal of the ACM 37(3), 549–587 (1990, arXiv:cs/0006009v1, §6, p. 13,
clauses (d)–(f), and p. 14, group steps and positive iteration; Appendix A, pp. 37–39,
greatest fixed points and common knowledge)][halpern1990knowledge] (not read; unverified).

Source: R. Fagin, J. Y. Halpern, Y. Moses and M. Y. Vardi, *Reasoning About Knowledge*,
MIT Press, 1995, further reading only (not read; unverified). -/
public theorem common_knowledge_greatest_fixed_point {Atom Agent : Type*}
    (M : Model W Atom Agent) (G : Set Agent) (P : Set W) :
    let R := groupRel M G
    let E := everyoneKnows M G
    let A := box (TransGen R) P
    let C := box (ReflTransGen R) P
    E = box R ∧ A = (⋂ n : ℕ, E^[n + 1] P) ∧
    IsGreatest {Y | E (P ∩ Y) = Y} A ∧ C = P ∩ A ∧ A = E C ∧
    (G = ∅ → A = univ ∧ C = P) ∧
    (∀ w, (∀ v, ¬ R w v) → w ∈ A ∧ (w ∈ C ↔ w ∈ P)) ∧
    (∀ i, G = {i} → (∀ x y z, M.rel i x y → M.rel i y z → M.rel i x z) → A = E P) ∧
    ((∀ w, R w w) → C = A) ∧
    (G.Nonempty → (∀ i ∈ G, ∀ w, M.rel i w w) → ∀ w, R w w) := by
  obtain ⟨_, _, _, _, ha, _, hfix, _, hc, hb, ht, he, htr, hr⟩ :=
    both_path_conventions (groupRel M G) P
  refine ⟨rfl, ha, hfix, hc, hb, ?_, ht, ?_, hr, ?_⟩
  · intro hG
    exact he (by simp [groupRel, hG])
  · intro i hi htrans
    apply htr
    simpa only [hi, groupRel, mem_singleton_iff, exists_eq_left] using htrans
  · rintro ⟨i, hi⟩ h w
    exact ⟨i, hi, h i hi w⟩

end KnowledgePaths
