/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.Coprod.Basic
public import Mathlib.GroupTheory.FreeGroup.Basic
import MathlibExt.GroupTheory.FreeGroupImplicitFunction.Internal.FreeGroupLemmas
import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.GroupTheory.FreeGroup.Center
import Mathlib.GroupTheory.FreeGroup.CyclicallyReduced
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Order.OrderIsoNat

/-!
# Algebraic sets and finite tests over groups

For equations on a fixed variable set `X`, the finite subsystem property permits induction
on solution sets ordered by strict inclusion. This gives both a finite irreducible decomposition
and a finite choice of tests from any family of finite lists of inequations. Neither choice is
asserted to be computable. In finitely many variables the property holds for free groups and
linear groups over commutative Noetherian rings.

For free groups, irreducibility is equivalent to the simultaneous nonvanishing criterion.
In the nonabelian case, algebraic sets are closed under binary unions. In rank at most one,
interpolation between two solutions avoids finitely many exceptional integer parameters.

## References

* G. Baumslag, A. Myasnikov and V. Remeslennikov, *Algebraic geometry over groups I. Algebraic
  sets and ideal theory*, J. Algebra 219 (1999), for the setting of algebraic sets over groups.
* V. S. Guba, *Equivalence of infinite systems of equations in free groups and semigroups to
  finite subsystems*, Mat. Zametki (1986), for equational Noetherianity.

The consequences formalized here make no claim of independence or priority.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.GroupEquations

open Monoid (Coprod)
open scoped commutatorElement

variable {G X Y ι : Type*} [Group G]

/-- Common solutions of a system of equations in the variables `X` over a group `G`.
Each equation is a word in the free product of `G` with the free group on `X`. Evaluation
fixes the coefficients in `G` and uses the assignment on `X`; the required value is one. -/
def solutionSet (S : Set (Coprod G (FreeGroup X))) : Set (X → G) :=
  {x | ∀ w ∈ S, Coprod.lift (MonoidHom.id G) (FreeGroup.lift x) w = 1}

/-- A set of assignments is algebraic if it is the solution set of a system of group
equations with coefficients. The system may be infinite. -/
def IsAlgebraicSet (V : Set (X → G)) : Prop := ∃ S : Set (Coprod G (FreeGroup X)), V = solutionSet S

/-- An irreducible algebraic set is a nonempty solution set that is not the union of two
proper solution subsets, with coefficients in the same group. -/
def IsIrreducibleSet (V : Set (X → G)) : Prop :=
  IsAlgebraicSet V ∧ V.Nonempty ∧
    ∀ Y Z, IsAlgebraicSet Y → IsAlgebraicSet Z → V = Y ∪ Z → V = Y ∨ V = Z

/-- The finite subsystem property for equations in a fixed variable set `X` over a group `G`:
every system with coefficients in `G` has a finite subsystem with the same solutions. -/
def HasFiniteSubsystems (G X : Type*) [Group G] : Prop :=
  ∀ S : Set (Coprod G (FreeGroup X)), ∃ S₀ ⊆ S, S₀.Finite ∧ solutionSet S₀ = solutionSet S

-- A strictly descending sequence would contradict the finite subsystem property.
private theorem wellFoundedLT_isAlgebraic (hN : HasFiniteSubsystems G X) :
    WellFoundedLT {V : Set (X → G) // IsAlgebraicSet V} := by
  rw [WellFoundedLT, RelEmbedding.wellFounded_iff_isEmpty]
  refine ⟨fun a => ?_⟩
  have hanti {i j : ℕ} (hij : i ≤ j) : (a j).1 ⊆ (a i).1 := by
    rcases hij.eq_or_lt with rfl | h
    · exact subset_rfl
    · exact (a.map_rel_iff.mpr h).le
  let I (i : ℕ) : Set (Coprod G (FreeGroup X)) :=
    {w | ∀ x ∈ (a i).1, Coprod.lift (MonoidHom.id G) (FreeGroup.lift x) w = 1}
  obtain ⟨S₀, hS₀, hfin, h⟩ := hN (⋃ i, I i)
  have hdir : Directed (· ⊆ ·) I := fun i j =>
    ⟨max i j, fun w hw x hx => hw x (hanti (le_max_left i j) hx),
      fun w hw x hx => hw x (hanti (le_max_right i j) hx)⟩
  obtain ⟨N, hN'⟩ := hdir.exists_mem_subset_of_finset_subset_biUnion
    (s := hfin.toFinset) (by simpa using hS₀)
  refine (a.map_rel_iff.mpr (Nat.lt_succ_self N)).not_ge fun x hx => ?_
  obtain ⟨T, hT⟩ := (a (N + 1)).2
  rw [hT]
  have hx' : x ∈ solutionSet (⋃ i, I i) :=
    h ▸ fun v hv => hN' (by simpa using hv) x hx
  exact fun w hw => hx' w
    (Set.mem_iUnion.mpr ⟨N + 1, fun y hy => (hT ▸ hy : y ∈ solutionSet T) w hw⟩)

/-- **Finite irreducible decomposition for group equations.** Suppose every system with
coefficients in `G` in the variables `X` has a finite subsystem with the same solutions.
Then every such solution set is a finite union of irreducible algebraic sets. If the solution
set is empty, the list is empty. This need not be an irredundant decomposition. -/
theorem exists_irreducible_decomposition (hN : HasFiniteSubsystems G X)
    (S : Set (Coprod G (FreeGroup X))) :
    ∃ L : List (Set (X → G)), (∀ V ∈ L, IsIrreducibleSet V) ∧ solutionSet S = ⋃ V ∈ L, V := by
  have := wellFoundedLT_isAlgebraic hN
  have key (V : {V : Set (X → G) // IsAlgebraicSet V}) :
      ∃ L : List (Set (X → G)), (∀ Y ∈ L, IsIrreducibleSet Y) ∧ V.1 = ⋃ Y ∈ L, Y := by
    induction V using this.induction with
    | _ V ih =>
      by_cases hX : IsIrreducibleSet V.1
      · exact ⟨[V.1], by simpa using hX, by simp⟩
      rcases V.1.eq_empty_or_nonempty with h0 | h0
      · exact ⟨[], by simp, by simp [h0]⟩
      have h : ¬ ∀ Y Z, IsAlgebraicSet Y → IsAlgebraicSet Z → V.1 = Y ∪ Z → V.1 = Y ∨ V.1 = Z :=
        fun h => hX ⟨V.2, h0, h⟩
      push Not at h
      obtain ⟨Y, Z, hY, hZ, hYZ, h1, h2⟩ := h
      obtain ⟨L, hL, hL'⟩ := ih ⟨Y, hY⟩
        (lt_of_le_of_ne (show Y ⊆ V.1 from hYZ ▸ Set.subset_union_left)
          (Subtype.coe_ne_coe.mp (Ne.symm h1)))
      obtain ⟨M, hM, hM'⟩ := ih ⟨Z, hZ⟩
        (lt_of_le_of_ne (show Z ⊆ V.1 from hYZ ▸ Set.subset_union_right)
          (Subtype.coe_ne_coe.mp (Ne.symm h2)))
      refine ⟨L ++ M, fun W hW => (List.mem_append.mp hW).elim (hL W) (hM W), ?_⟩
      rw [hYZ, show Y = _ from hL', show Z = _ from hM']
      ext x
      simp [or_and_right, exists_or]
  exact key ⟨solutionSet S, S, rfl⟩

/-- **Finite detection for systems of inequations.** Suppose every system of equations with
coefficients in `G` in the variables `X` has an equivalent finite subsystem. Let `f` be any
family of finite lists of words in those variables and coefficients. A list passes at an
assignment if every word on it has value different from one. A finite subfamily suffices:
at each assignment, some list passes if and only if some list in the subfamily passes. -/
theorem exists_finset_inequations (hN : HasFiniteSubsystems G X)
    (f : ι → List (Coprod G (FreeGroup X))) :
    ∃ F : Finset ι, ∀ x : X → G,
      (∃ i, ∀ w ∈ f i, Coprod.lift (MonoidHom.id G) (FreeGroup.lift x) w ≠ 1) ↔
        ∃ i ∈ F, ∀ w ∈ f i, Coprod.lift (MonoidHom.id G) (FreeGroup.lift x) w ≠ 1 := by
  classical
  have := wellFoundedLT_isAlgebraic hN
  let pass (i : ι) (x : X → G) :=
    ∀ w ∈ f i, Coprod.lift (MonoidHom.id G) (FreeGroup.lift x) w ≠ 1
  have key (V : {V : Set (X → G) // IsAlgebraicSet V}) :
      ∃ F : Finset ι, ∀ x ∈ V.1, (∃ i, pass i x) → ∃ i ∈ F, pass i x := by
    induction V using this.induction with
    | _ V ih =>
      by_cases h : ∃ x ∈ V.1, ∃ i, pass i x
      · obtain ⟨x, hx, i, hi⟩ := h
        -- The chosen list covers all but a finite union of proper solution subsets.
        obtain ⟨S, hS⟩ := V.2
        have smaller (w : {w // w ∈ f i}) :
            (⟨solutionSet (insert w.val S), _, rfl⟩ : {Y // IsAlgebraicSet Y}) < V := by
          apply lt_of_le_of_ne
          · change solutionSet (insert w.val S) ⊆ V.1
            rw [hS]
            exact fun _ hy u hu => hy u (Set.mem_insert_of_mem _ hu)
          · intro he
            have hv : solutionSet (insert w.val S) = V.1 := congrArg Subtype.val he
            exact hi w.val w.property ((hv.symm ▸ hx : x ∈ solutionSet (insert w.val S))
              _ (Set.mem_insert _ _))
        choose F hF using fun w => ih _ (smaller w)
        let _ := (f i).finite_toSet.fintype
        refine ⟨insert i (Finset.univ.biUnion F), fun y hy hp => ?_⟩
        by_cases hiy : pass i y
        · exact ⟨i, Finset.mem_insert_self _ _, hiy⟩
        unfold pass at hiy
        push Not at hiy
        obtain ⟨w, hw, he⟩ := hiy
        have hw' : y ∈ solutionSet (insert w S) := by
          rw [hS] at hy
          exact fun u hu => (Set.mem_insert_iff.mp hu).elim (fun h => h ▸ he) (hy u)
        obtain ⟨j, hj, hpass⟩ := hF ⟨w, hw⟩ y hw' hp
        exact ⟨j, Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr
          ⟨⟨w, hw⟩, Finset.mem_univ _, hj⟩), hpass⟩
      · exact ⟨∅, fun x hx h' => (h ⟨x, hx, h'⟩).elim⟩
  obtain ⟨F, hF⟩ := key ⟨solutionSet ∅, ∅, rfl⟩
  exact ⟨F, fun x => ⟨hF x (by simp [solutionSet]), fun ⟨i, _, hi⟩ => ⟨i, hi⟩⟩⟩

/-- **Finite selection of substitutions.** Suppose that systems of equations in `X` with
coefficients in `G` have equivalent finite subsystems. Fix a finite list of words in another
variable set `Y` over `G`. Consider any family of substitutions for `Y` by words in `X` over
`G`. At every assignment of `X`, if one substitution makes every word on the list nontrivial,
then a substitution from a single fixed finite subfamily does so. This applies finite detection
to the lists obtained by substitution. -/
theorem exists_finset_substitutions (hN : HasFiniteSubsystems G X)
    (σ : ι → Y → Coprod G (FreeGroup X))
    (W : List (Coprod G (FreeGroup Y))) :
    ∃ F : Finset ι, ∀ x : X → G,
      let eval := fun i => Coprod.lift (MonoidHom.id G) (FreeGroup.lift fun j =>
        Coprod.lift (MonoidHom.id G) (FreeGroup.lift x) (σ i j))
      (∃ i, ∀ w ∈ W, eval i w ≠ 1) ↔ ∃ i ∈ F, ∀ w ∈ W, eval i w ≠ 1 := by
  let subst (i : ι) : Coprod G (FreeGroup Y) →* Coprod G (FreeGroup X) :=
    Coprod.lift Coprod.inl (FreeGroup.lift (σ i))
  obtain ⟨F, hF⟩ := exists_finset_inequations hN (fun i => W.map (subst i))
  refine ⟨F, fun x => ?_⟩
  have he (i : ι) : (Coprod.lift (MonoidHom.id G) (FreeGroup.lift x)).comp (subst i) =
      Coprod.lift (MonoidHom.id G) (FreeGroup.lift fun j =>
        Coprod.lift (MonoidHom.id G) (FreeGroup.lift x) (σ i j)) := by
    apply Coprod.hom_ext
    · rfl
    · apply FreeGroup.ext_hom
      intro j
      simp [subst]
  simpa only [List.forall_mem_map, ← MonoidHom.comp_apply, he] using hF x

variable {α β : Type*}

local notation "evalAt " x:max => Coprod.lift (MonoidHom.id _) (FreeGroup.lift x)

/- A nontrivial element cannot commute with all conjugates of another one. -/
private theorem exists_not_commute_conj [Nontrivial α] {u v : FreeGroup α}
    (hu : u ≠ 1) (hv : v ≠ 1) : ∃ g, ¬ Commute u (g * v * g⁻¹) := by
  by_contra! h
  have huv : Commute u v := by simpa using h 1
  have hg (g : FreeGroup α) : Commute g v :=
    FreeGroupImplicitFunction.Internal.commute_of_commute_conj hv
      (IsFreeGroup.commute_trans (h g).symm huv hu)
  have hmem : v ∈ Subgroup.center (FreeGroup α) :=
    Subgroup.mem_center_iff.mpr fun g => (hg g).eq
  rw [FreeGroup.center_eq_bot_of_nontrivial, Subgroup.mem_bot] at hmem
  exact hv hmem

/- Over a nonabelian free group the union of two algebraic sets is algebraic. -/
private theorem IsAlgebraicSet.union [Nontrivial α] {Y Z : Set (β → FreeGroup α)}
    (hY : IsAlgebraicSet Y) (hZ : IsAlgebraicSet Z) : IsAlgebraicSet (Y ∪ Z) := by
  obtain ⟨A, rfl⟩ := hY
  obtain ⟨B, rfl⟩ := hZ
  refine ⟨{w | ∃ u ∈ A, ∃ v ∈ B, ∃ g : FreeGroup α,
    w = ⁅u, Coprod.inl g * v * (Coprod.inl g)⁻¹⁆}, ?_⟩
  ext x
  constructor
  · rintro (h | h) _ ⟨u, hu, v, hv, g, rfl⟩
    · simp [_root_.map_commutatorElement, h u hu]
    · simp [_root_.map_commutatorElement, h v hv]
  · intro h
    by_contra hx
    simp only [Set.mem_union, not_or, solutionSet, Set.mem_ofPred_eq, not_forall] at hx
    obtain ⟨⟨u, hu, hu1⟩, ⟨v, hv, hv1⟩⟩ := hx
    obtain ⟨g, hgc⟩ := exists_not_commute_conj hu1 hv1
    apply hgc
    have := h _ ⟨u, hu, v, hv, g, rfl⟩
    simpa [_root_.map_commutatorElement, commutatorElement_eq_one_iff_commute] using this

/- The points of an algebraic set at which one of finitely many words vanishes form an algebraic
set, over a nonabelian free group. -/
private theorem isAlgebraic_exists_mem [Nontrivial α]
    (S : Set (Coprod (FreeGroup α) (FreeGroup β)))
    (ws : List (Coprod (FreeGroup α) (FreeGroup β))) :
    IsAlgebraicSet {x ∈ solutionSet S |
      ∃ w ∈ ws, (evalAt x) w = 1} := by
  induction ws with
  | nil =>
    obtain ⟨i, -⟩ := exists_pair_ne α
    refine ⟨{Coprod.inl (FreeGroup.of i)}, ?_⟩
    ext x
    simp [solutionSet]
  | cons w ws ih =>
    have h : IsAlgebraicSet (solutionSet (insert w S)) := ⟨_, rfl⟩
    convert h.union ih using 1
    ext x
    simp [solutionSet, and_comm, or_and_right, exists_or]

/- Over an abelian free group, finitely many words, none vanishing on all of an algebraic set,
have a common point of it where none vanishes. -/
private theorem exists_common_of_subsingleton [Subsingleton α]
    (S : Set (Coprod (FreeGroup α) (FreeGroup β))) (hS : (solutionSet S).Nonempty)
    (ws : List (Coprod (FreeGroup α) (FreeGroup β)))
    (h : ∀ w ∈ ws, ∃ x ∈ solutionSet S, (evalAt x) w ≠ 1) :
    ∃ x ∈ solutionSet S, ∀ w ∈ ws, (evalAt x) w ≠ 1 := by
  induction ws with
  | nil => exact ⟨hS.some, hS.some_mem, by simp⟩
  | cons w ws ih =>
    obtain ⟨x, hx, h1⟩ := ih fun w' hw' => h w' (List.mem_cons_of_mem _ hw')
    obtain ⟨y, hy, h2⟩ := h w List.mem_cons_self
    let z (m : ℤ) : β → FreeGroup α := fun i => x i * ((x i)⁻¹ * y i) ^ m
    have hz (m : ℤ) (u : Coprod (FreeGroup α) (FreeGroup β)) :
        (evalAt (z m)) u = (evalAt x) u * (((evalAt x) u)⁻¹ * (evalAt y) u) ^ m := by
      have : IsMulCommutative (FreeGroup α) :=
        FreeGroup.isMulCommutative_iff_subsingleton.2 inferInstance
      let _ : CommGroup (FreeGroup α) := { mul_comm := mul_comm' }
      let f (x : β → FreeGroup α) : Coprod (FreeGroup α) (FreeGroup β) →* FreeGroup α :=
        evalAt x
      have h : f (z m) = f x * ((f x)⁻¹ * f y) ^ m := by
        apply Coprod.hom_ext
        · ext a; simp [f]
        · apply FreeGroup.ext_hom
          intro j
          simp [z, f]
      exact DFunLike.congr_fun h u
    have hzS (m : ℤ) : z m ∈ solutionSet S := fun u hu => by
      rw [hz, hx u hu, hy u hu]
      simp
    have hfin (u : Coprod (FreeGroup α) (FreeGroup β)) (hu : (evalAt x) u ≠ 1 ∨
        (evalAt y) u ≠ 1) :
        {m : ℤ | (evalAt (z m)) u = 1}.Finite := by
      refine Set.Subsingleton.finite fun m hm m' hm' => ?_
      simp only [Set.mem_ofPred_eq, hz] at hm hm'
      by_contra hne
      have hB : ((evalAt x) u)⁻¹ * (evalAt y) u = 1 := by
        by_contra hB
        exact hne (IsMulTorsionFree.zpow_right_injective hB (mul_left_cancel (hm.trans hm'.symm)))
      rw [hB, one_zpow, mul_one] at hm
      rw [hm, inv_one, one_mul] at hB
      exact hu.elim (· hm) (· hB)
    have hall : (⋃ u ∈ {u | u ∈ w :: ws},
        {m : ℤ | (evalAt (z m)) u = 1}).Finite := by
      refine (List.finite_toSet _).biUnion fun u hu => hfin u ?_
      rcases List.mem_cons.mp hu with rfl | hu
      · exact Or.inr h2
      · exact Or.inl (h1 u hu)
    obtain ⟨m, hm⟩ := hall.exists_notMem
    exact ⟨z m, hzS m, fun u hu h => hm (Set.mem_biUnion hu h)⟩

/-- **Irreducibility by simultaneous nonvanishing.** Let `S` be a system of equations in
variables `β` with constants in the free group on `α`. Its solution set
is irreducible if and only if the following condition holds for every finite
list of words in those variables and constants. If each word is nontrivial at some solution,
possibly different for each word, there is one solution at which all are nontrivial. The
variable set and the rank of the group need not be finite. The empty list requires a solution. -/
theorem isIrreducibleSet_solutionSet_iff
    (S : Set (Coprod (FreeGroup α) (FreeGroup β))) :
    IsIrreducibleSet (solutionSet S) ↔ ∀ ws : List (Coprod (FreeGroup α) (FreeGroup β)),
      (∀ w ∈ ws, ∃ x ∈ solutionSet S, (evalAt x) w ≠ 1) →
      ∃ x ∈ solutionSet S, ∀ w ∈ ws, (evalAt x) w ≠ 1 := by
  constructor
  · intro hX ws
    have hS := hX.2.1
    rcases subsingleton_or_nontrivial α with hr | hr
    · exact exists_common_of_subsingleton S hS ws
    induction ws with
    | nil => exact fun _ => ⟨hS.some, hS.some_mem, by simp⟩
    | cons w ws ih =>
      intro h
      obtain ⟨x, hx, h1⟩ := ih fun w' hw' => h w' (List.mem_cons_of_mem _ hw')
      obtain ⟨y, hy, h2⟩ := h w List.mem_cons_self
      by_contra! hcon
      rcases hX.2.2 (solutionSet (insert w S)) _ ⟨_, rfl⟩ (isAlgebraic_exists_mem S ws) (by
        ext z
        refine ⟨fun hz => ?_, ?_⟩
        · obtain ⟨w', hw', hzw⟩ := hcon z hz
          rcases List.mem_cons.mp hw' with rfl | hw'
          · exact Or.inl fun u hu => hu.elim (· ▸ hzw) (hz u)
          · exact Or.inr ⟨hz, w', hw', hzw⟩
        · rintro (hz | hz)
          · exact fun u hu => hz u (Set.mem_insert_of_mem _ hu)
          · exact hz.1) with h | h
      · exact h2 ((h ▸ hy : y ∈ solutionSet (insert w S)) w (Set.mem_insert _ _))
      · obtain ⟨-, w', hw', hxw⟩ := h ▸ hx
        exact h1 w' hw' hxw
  · intro h
    obtain ⟨z, hz, -⟩ := h [] (by simp)
    refine ⟨⟨S, rfl⟩, ⟨z, hz⟩, ?_⟩
    rintro _ _ ⟨A, rfl⟩ ⟨B, rfl⟩ hAB
    by_contra! hne
    have hex {T : Set (Coprod (FreeGroup α) (FreeGroup β))} (hle : solutionSet T ⊆ solutionSet S)
        (hT : solutionSet S ≠ solutionSet T) :
        ∃ w ∈ T, ∃ x ∈ solutionSet S, (evalAt x) w ≠ 1 := by
      by_contra! hcon
      exact hT (Set.Subset.antisymm (fun x hx w hw => hcon w hw x hx) hle)
    obtain ⟨u, hu, hu'⟩ := hex (hAB ▸ Set.subset_union_left) hne.1
    obtain ⟨v, hv, hv'⟩ := hex (hAB ▸ Set.subset_union_right) hne.2
    obtain ⟨x, hx, hxw⟩ := h [u, v] (by simp [hu', hv'])
    rcases hAB ▸ hx with hx | hx
    · exact hxw u (by simp) (hx u hu)
    · exact hxw v (by simp) (hx v hv)

end MathlibExt.GroupTheory.GroupEquations
