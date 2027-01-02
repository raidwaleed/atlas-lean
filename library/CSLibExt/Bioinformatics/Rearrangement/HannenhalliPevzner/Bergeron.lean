/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Sets
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Int.Basic
public import Mathlib.Logic.Relation

/-!
# Safe oriented vertices of an overlap graph

On a finite graph with oriented and unoriented vertices, reversing an oriented vertex `v` toggles
the orientation of the closed neighbourhood of `v` and complements the edges inside it. The *score*
of an oriented vertex is the number of oriented vertices after the reversal, `T + U - O - 1`, where
`T` is the number of oriented vertices and `U`, `O` the numbers of unoriented and oriented
neighbours of the vertex. For an oriented vertex of maximal score, no component with an edge of
the new graph that meets the neighbourhood of `v` is entirely unoriented (`no_new_unoriented`).

## References

* [A. Bergeron, *A very elementary presentation of the Hannenhalli–Pevzner theory*
  (Theorem 1)][bergeron2001hp]
-/

@[expose] public section

namespace Cslib.Bioinformatics.Rearrangement.HannenhalliPevzner

variable {V : Type*} [Fintype V]

open Classical in
/-- The unoriented neighbours of `u`. -/
noncomputable def uNbrs (Q : V → V → Prop) (o : V → Prop) (u : V) : Finset V :=
  Finset.univ.filter fun t => Q u t ∧ ¬ o t

open Classical in
/-- The oriented neighbours of `u`. -/
noncomputable def oNbrs (Q : V → V → Prop) (o : V → Prop) (u : V) : Finset V :=
  Finset.univ.filter fun t => Q u t ∧ o t

open Classical in
/-- The number of oriented vertices after reversing an oriented vertex `u`, when `Q` is
loopless. -/
noncomputable def score (Q : V → V → Prop) (o : V → Prop) (u : V) : ℤ :=
  ({t | o t} : Set V).toFinset.card + (uNbrs Q o u).card - (oNbrs Q o u).card - 1

theorem mem_uNbrs {Q : V → V → Prop} {o : V → Prop} {u t : V} :
    t ∈ uNbrs Q o u ↔ Q u t ∧ ¬ o t := by
  classical
  unfold uNbrs; simp only [Finset.mem_filter, Finset.mem_univ, true_and]

theorem mem_oNbrs {Q : V → V → Prop} {o : V → Prop} {u t : V} :
    t ∈ oNbrs Q o u ↔ Q u t ∧ o t := by
  classical
  unfold oNbrs; simp only [Finset.mem_filter, Finset.mem_univ, true_and]

/-- **A vertex of maximal score creates no unoriented component with an edge.** Here `Q` and `Q'`
are the adjacency before and after the reversal of `v`, `o` and `o'` the orientation, and `X` the
closed neighbourhood of `v`: the adjacency of two vertices of `X` is complemented, the
orientation of a vertex of `X` is toggled, and nothing else changes.

Source: [A. Bergeron, *A very elementary presentation of the Hannenhalli–Pevzner theory*
(Theorem 1)][bergeron2001hp]. The statement for this abstract graph, and its proof after the
source's, are derived here. -/
theorem no_new_unoriented {Q Q' : V → V → Prop} {o o' X : V → Prop} {v : V}
    (hsymm : ∀ s t, Q s t → Q t s) (hirr : ∀ s, ¬ Q s s) (hirr' : ∀ s, ¬ Q' s s)
    (hQ' : ∀ s t, s ≠ t → (Q' s t ↔ (Q s t ↔ ¬ (X s ∧ X t))))
    (ho' : ∀ t, o' t ↔ (o t ↔ ¬ X t))
    (hX : ∀ t, X t ↔ (t = v ∨ Q v t)) (hv : o v)
    (hmax : ∀ u, o u → score Q o u ≤ score Q o v)
    {w : V} (hw : X w) (hnb : ∃ s, Q' w s) :
    ∃ t, Relation.ReflTransGen Q' w t ∧ o' t := by
  classical
  by_contra hall
  push Not at hall
  obtain ⟨s, hs⟩ := hnb
  have hws : w ≠ s := fun e => hirr' w (e ▸ hs)
  have hq := (hQ' w s hws).mp hs
  have hXs := hX s
  -- Since `v` is isolated after the reversal, the edge to `s` rules out `w = v`.
  have hwv : w ≠ v := by grind only
  have hvw : Q v w := ((hX w).mp hw).resolve_left hwv
  have hoW : o w := by grind only [ho' w, hall w Relation.ReflTransGen.refl]
  have hnbr (t : V) (ht : Q' w t) : ¬ o' t := hall t (Relation.ReflTransGen.single ht)
  -- Every unoriented neighbour of `v` must already be adjacent to `w`.
  have hUsub : uNbrs Q o v ⊆ uNbrs Q o w := by
    intro t ht
    rw [mem_uNbrs] at ht ⊢
    grind only [hX t, hQ' w t, ho' t, hnbr t]
  -- Compare oriented neighbours after removing the endpoints of the edge `vw`.
  have hOsub : (oNbrs Q o w).erase v ⊆ (oNbrs Q o v).erase w := by
    intro t ht
    rw [Finset.mem_erase, mem_oNbrs] at ht ⊢
    grind only [hirr w, hX t, hQ' w t, ho' t, hnbr t]
  have hwO : w ∈ oNbrs Q o v := mem_oNbrs.mpr ⟨hvw, hoW⟩
  have hvO : v ∈ oNbrs Q o w := mem_oNbrs.mpr ⟨hsymm _ _ hvw, hv⟩
  -- Maximality of the score forces equality in both inclusions.
  have c1 := Finset.card_le_card hUsub
  have c2 := Finset.card_le_card hOsub
  have cv := Finset.card_erase_add_one hvO
  have cw := Finset.card_erase_add_one hwO
  have hmw := hmax w hoW
  unfold score at hmw
  have hUeq := Finset.eq_of_subset_of_card_le hUsub (by omega)
  have hOeq := Finset.eq_of_subset_of_card_le hOsub (by omega)
  -- At `s` these equalities give `Q w s ↔ X s`, contradicting the switched edge.
  have hU : s ∈ uNbrs Q o v ↔ s ∈ uNbrs Q o w := by rw [hUeq]
  have hO : s ∈ (oNbrs Q o w).erase v ↔ s ∈ (oNbrs Q o v).erase w := by rw [hOeq]
  simp only [Finset.mem_erase, mem_uNbrs, mem_oNbrs] at hU hO hvO
  grind only

end Cslib.Bioinformatics.Rearrangement.HannenhalliPevzner
