/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Databases.InclusionDependencies

/-!
# Finite and unrestricted implication for pure sets of dependencies

Over a countably infinite value domain, finite implication and unrestricted implication coincide
when the hypotheses and the conclusion are all functional dependencies, and when they are all
inclusion dependencies (`finitelyImplies_iff_implies_fd_ind`). For mixed sets the two notions
can differ: see `Dependency.exists_finitelyImplies_not_implies`.

## Proof

Unrestricted implication always gives finite implication
(`Dependency.finitelyImplies_of_implies`). For the converse, a counter-model `I` is replaced by a
finite one.

* Functional dependencies. Keep only the two rows of `I` that violate the conclusion. A
  functional dependency that holds in an extent holds in each of its subsets, so the hypotheses
  survive.
* Inclusion dependencies. Let `t` be a source row of the conclusion with no matching target row.
  Apply to every value of `I` the function that fixes the values of `t` and sends all other
  values to one value `c` that does not occur in `t`; there is such a `c` because the domain is
  infinite. Inclusion dependencies are preserved when a function is applied to all values, and
  the new instance has finitely many values, hence finitely many rows. The row `t` is unchanged,
  and a target row matching it afterwards already matched it before.

Both arguments build the finite counter-model directly, without a completeness theorem for
derivation rules.

## References

* S. Abiteboul, R. Hull and V. Vianu, *Foundations of Databases*, Addison-Wesley, 1995,
  Theorem 9.2.3.
-/

@[expose] public section

namespace Cslib.Databases

universe u v

/-- A functional dependency that holds in a relation holds in each of its subsets. -/
private theorem fd_holdsIn_of_subset {A V : Type*} {f : FD A} {r r' : Set (A → V)}
    (h : f.HoldsIn r) (hr : r' ⊆ r) : f.HoldsIn r' :=
  fun t ht w hw => h t (hr ht) w (hr hw)

/-- An inclusion dependency that holds in an instance still holds after a function is applied to
all values. -/
private theorem ind_holdsIn_map {S : RelationalSchema.{u, v}} {V W : Type*} {d : IND S}
    {I : S.Instance V} (h : d.HoldsIn I) (φ : V → W) :
    d.HoldsIn (S := S) fun R => (φ ∘ ·) '' I R := by
  rw [IND.holdsIn_iff_exists_row] at h ⊢
  rintro _ ⟨t, ht, rfl⟩
  obtain ⟨s, hs, he⟩ := h t ht
  exact ⟨φ ∘ s, ⟨s, hs, rfl⟩, fun i => congrArg φ (he i)⟩

/-- Applying a function with finite range to all values of an instance gives an instance with
finite extents. -/
private theorem isFinite_map {S : RelationalSchema.{u, v}} {V W : Type*} (I : S.Instance V)
    {φ : V → W} (hφ : (Set.range φ).Finite) :
    RelationalSchema.Instance.IsFinite (S := S) fun R => (φ ∘ ·) '' I R := by
  intro R
  refine (Set.Finite.pi' fun _ : S.Attr R => hφ).subset ?_
  rintro _ ⟨t, -, rfl⟩ a
  exact ⟨t a, rfl⟩

/-- For functional dependencies, finite implication gives unrestricted implication, over any
value domain. -/
private theorem implies_of_finitelyImplies_fd {S : RelationalSchema.{u, v}} {V : Type*}
    {F : Set (Dependency S)} {R : S.Name} {f : FD (S.Attr R)}
    (hF : ∀ d ∈ F, ∃ (R' : S.Name) (f' : FD (S.Attr R')), d = Dependency.functional R' f')
    (h : Dependency.FinitelyImplies V F (Dependency.functional R f)) :
    Dependency.Implies V F (Dependency.functional R f) := by
  intro I hI t ht w hw
  let T : Set (Σ P, S.Attr P → V) := {⟨R, t⟩, ⟨R, w⟩}
  have hT : T.Finite := Set.toFinite _
  let J : S.Instance V := fun P => {x | x ∈ I P ∧ ⟨P, x⟩ ∈ T}
  have hJ : J.IsFinite := fun P =>
    (hT.preimage (f := Sigma.mk P) sigma_mk_injective.injOn).subset fun x hx => hx.2
  refine h J hJ (fun d hd => ?_) t ⟨ht, Or.inl rfl⟩ w ⟨hw, Or.inr rfl⟩
  obtain ⟨R', f', rfl⟩ := hF d hd
  exact fd_holdsIn_of_subset (hI _ hd) fun x hx => hx.1

/-- For inclusion dependencies, finite implication gives unrestricted implication, over any
infinite value domain. -/
private theorem implies_of_finitelyImplies_ind {S : RelationalSchema.{u, v}} {V : Type*}
    [Infinite V] {F : Set (Dependency S)} {d : IND S}
    (hF : ∀ g ∈ F, ∃ (d' : IND S), g = Dependency.inclusion d')
    (h : Dependency.FinitelyImplies V F (Dependency.inclusion d)) :
    Dependency.Implies V F (Dependency.inclusion d) := by
  classical
  intro I hI
  refine (d.holdsIn_iff_exists_row I).2 fun t ht => ?_
  obtain ⟨c, hc⟩ := (Set.finite_range t).exists_notMem
  let φ : V → V := fun x => if x ∈ Set.range t then x else c
  have hφ : (Set.range φ).Finite := by
    refine ((Set.finite_range t).insert c).subset ?_
    rintro _ ⟨x, rfl⟩
    by_cases hx : x ∈ Set.range t
    · exact Or.inr (by simpa only [φ, ite_eq_left hx] using hx)
    · exact Or.inl (ite_eq_right hx)
  let J : S.Instance V := fun R => (φ ∘ ·) '' I R
  have hd : d.HoldsIn J := h J (isFinite_map I hφ) fun g hg => by
    obtain ⟨d', rfl⟩ := hF g hg
    exact ind_holdsIn_map (hI _ hg) φ
  obtain ⟨_, ⟨s, hs, rfl⟩, he⟩ := (d.holdsIn_iff_exists_row J).1 hd _ ⟨t, ht, rfl⟩
  refine ⟨s, hs, fun i => ?_⟩
  have hi : φ (t (d.lhs i)) = φ (s (d.rhs i)) := he i
  have ht' : φ (t (d.lhs i)) = t (d.lhs i) := ite_eq_left ⟨_, rfl⟩
  rw [ht'] at hi
  by_cases hx : s (d.rhs i) ∈ Set.range t
  · exact hi.trans (ite_eq_left hx)
  · exact absurd ⟨_, hi.trans (ite_eq_right hx)⟩ hc

/-- **Finite and unrestricted implication coincide for functional and inclusion dependencies.**
Fix a countably infinite value domain `V` and a finite schema `S`. Both finite implication
(`Dependency.FinitelyImplies`) and unrestricted implication (`Dependency.Implies`) use the same
satisfaction relation (`Dependency.HoldsIn`) for schema dependencies. For every set `F` of
functional dependencies on `S` and every functional dependency `σ` on `S`, `F` finitely implies
`σ` if and only if `F` implies `σ` without restriction; the same equivalence holds when all
the hypotheses and the conclusion are inclusion dependencies.

Source: S. Abiteboul, R. Hull and V. Vianu, *Foundations of Databases*, Addison-Wesley, 1995,
Theorem 9.2.3. The book also covers join dependencies, which this statement leaves out; for
functional dependencies alone the two-tuple argument follows the completeness proof of
Theorem 8.2.11. -/
public theorem finitelyImplies_iff_implies_fd_ind
    (S : RelationalSchema.{u, v}) (V : Type) (hV : Nonempty (ℕ ≃ V)) :
    (∀ (F : Set (Dependency S)) (R : S.Name) (f : FD (S.Attr R)),
      (∀ d ∈ F, ∃ (R' : S.Name) (f' : FD (S.Attr R')), d = Dependency.functional R' f') →
      (Dependency.FinitelyImplies V F (Dependency.functional R f) ↔
        Dependency.Implies V F (Dependency.functional R f))) ∧
    ∀ (F : Set (Dependency S)) (d : IND S),
      (∀ g ∈ F, ∃ (d' : IND S), g = Dependency.inclusion d') →
      (Dependency.FinitelyImplies V F (Dependency.inclusion d) ↔
        Dependency.Implies V F (Dependency.inclusion d)) := by
  obtain ⟨e⟩ := hV
  have : Infinite V := Infinite.of_injective e e.injective
  exact ⟨fun F R f hF => ⟨implies_of_finitelyImplies_fd hF, Dependency.finitelyImplies_of_implies⟩,
    fun F d hF => ⟨implies_of_finitelyImplies_ind hF, Dependency.finitelyImplies_of_implies⟩⟩

end Cslib.Databases
