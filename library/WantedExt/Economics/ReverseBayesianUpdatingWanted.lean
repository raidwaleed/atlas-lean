/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Economics.ExpectedUtility.VonNeumannMorgenstern
public import Mathlib.Basic.Real.Basic
public import Mathlib.Geometry.Convex.ConvexSpace.Module

/-!
# Reverse Bayesian updating after the discovery of new consequences

The statement of Theorem 1 of E. Karni and M.-L. Vierø, American Economic Review 103(7) (2013),
2790–2810, for an expansion by new consequences. The full reference stands at the theorem.

Feasible acts `F` and consequences `C` are finite types. A conceivable state is a function `F → C`,
and a conceivable act assigns a lottery on `C` to every state. When new consequences are
discovered, an embedding `ι : C ↪ C'` views old consequences as new ones, and an equivalence
`e : F' ≃ F` identifies the labels of the feasible acts. A preference is a relation `R` on acts,
and `R f g` reads: `f` is weakly preferred to `g`.

## Main definitions

* `PreferenceAxioms`: Axioms A.1 to A.5 for one preference.
* `invariantRiskPreferences` and `awarenessConsistency`: Axioms A.6 and A.7, which link the
  preferences before and after the discovery.
* `Representation` and `RepresentationUniqueness`: expected-utility representations and their
  uniqueness.

Lotteries are mixed with `MathlibExt.Economics.ExpectedUtility.mix`. A lottery on `C` is viewed as
a lottery on `C'` with `StdSimplex.map`, which gives mass zero to the new consequences.

## Main statement

* `reverse_bayesian_updating`: the axioms are equivalent to a pair of representations in which the
  new utility extends the old one and probability ratios between old nonnull states are preserved.
-/

@[expose] public noncomputable section

namespace WantedExt.Economics.ReverseBayesianUpdatingWanted

open Convexity

/-- A lottery on `C`: a probability distribution on `C` with finite support. -/
abbrev Lottery (C : Type*) := StdSimplex ℝ C

/-- A conceivable act: it assigns a lottery on the consequences `C` to every conceivable state
`s : F → C`. -/
abbrev Act (F C : Type*) := (F → C) → Lottery C

/-- The statewise mixture of two acts, with value `α f(s) + (1 - α) g(s)` at the state `s`. -/
def mixAct {F C : Type*} (α : Set.Icc (0 : ℝ) 1) (f g : Act F C) : Act F C :=
  fun s => MathlibExt.Economics.ExpectedUtility.mix α.val α.property.1 α.property.2 (f s) (g s)

/-- The act with the value `p` at every state. -/
def constantAct {F C : Type*} (p : Lottery C) : Act F C :=
  fun _ => p

open Classical in
/-- The act `f` with its values on the event `E` replaced by the lottery `p`. -/
def patch {F C : Type*} (f : Act F C) (E : Set (F → C)) (p : Lottery C) : Act F C :=
  E.piecewise (fun _ => p) f

/-- Strict preference: `x` is weakly preferred to `y`, and `y` is not weakly preferred to `x`. -/
def strictPreference {X : Type*} (R : X → X → Prop) (x y : X) : Prop :=
  R x y ∧ ¬ R y x

/-- A null event `E`: replacing the values of any act on `E` by one lottery or by another gives
two indifferent acts. -/
def nullEvent {F C : Type*} (R : Act F C → Act F C → Prop)
    (E : Set (F → C)) : Prop :=
  ∀ (f : Act F C) (p q : Lottery C),
    R (patch f E p) (patch f E q) ∧ R (patch f E q) (patch f E p)

/-- The feasible state space: the states `s` for which the event `{s}` is not null. -/
def feasibleStates {F C : Type*} (R : Act F C → Act F C → Prop) : Set (F → C) :=
  {s | ¬ nullEvent R {s}}

/-- Axioms A.1 to A.5 for one preference: weak order (`complete` and `transitive`), Archimedean
property, independence, monotonicity on nonnull events, and nontriviality. -/
structure PreferenceAxioms {F C : Type*} (R : Act F C → Act F C → Prop) : Prop where
  complete : ∀ f g, R f g ∨ R g f
  transitive : ∀ f g h, R f g → R g h → R f h
  archimedean : ∀ f g h, strictPreference R f g → strictPreference R g h →
    ∃ α β : Set.Icc (0 : ℝ) 1,
      0 < (α : ℝ) ∧ (α : ℝ) < 1 ∧ 0 < (β : ℝ) ∧ (β : ℝ) < 1 ∧
        strictPreference R (mixAct α f h) g ∧ strictPreference R g (mixAct β f h)
  independence : ∀ (α : Set.Icc (0 : ℝ) 1), 0 < (α : ℝ) →
    ∀ f g h, R f g ↔ R (mixAct α f h) (mixAct α g h)
  monotonicity : ∀ (f : Act F C) (p q : Lottery C) (E : Set (F → C)),
    ¬ nullEvent R E → (R (patch f E p) (patch f E q) ↔
      R (constantAct p) (constantAct q))
  nontriviality : ∃ f g, strictPreference R f g

/-- The old state `s` as a state after the discovery: the feasible act `a` yields `ι (s (e a))`. -/
def liftState {F F' C C' : Type*} (e : F' ≃ F) (ι : C ↪ C') (s : F → C) : F' → C' :=
  fun a => ι (s (e a))

/-- Axiom A.6, invariant risk preferences: the two preferences rank the constant acts with
lotteries on the old consequences in the same way. -/
def invariantRiskPreferences {F F' C C' : Type*} (ι : C ↪ C')
    (R : Act F C → Act F C → Prop) (R' : Act F' C' → Act F' C' → Prop) : Prop :=
  ∀ p q : Lottery C, R (constantAct p) (constantAct q) ↔
    R' (constantAct (p.map ι)) (constantAct (q.map ι))

/-- Axiom A.7, awareness consistency: if `f'` and `g'` take the values of `f` and `g` at the old
nonnull states and agree with each other at all other nonnull states, then `f` and `g` are ranked
as `f'` and `g'` are. -/
def awarenessConsistency {F F' C C' : Type*} (e : F' ≃ F) (ι : C ↪ C')
    (R : Act F C → Act F C → Prop) (R' : Act F' C' → Act F' C' → Prop) : Prop :=
  ∀ (f g : Act F C) (f' g' : Act F' C'),
    (∀ s ∈ feasibleStates R, f' (liftState e ι s) = (f s).map ι) →
    (∀ s ∈ feasibleStates R, g' (liftState e ι s) = (g s).map ι) →
    (∀ t ∈ feasibleStates R', t ∉ liftState e ι '' feasibleStates R → f' t = g' t) →
    (R f g ↔ R' f' g')

open Classical in
/-- The expected utility of the act `f`: the sum over the states `s` of `U (f s)` times the
probability of `s` under `π`. -/
def expectedUtility {F C : Type*} [Fintype F] [Fintype C]
    (U : Lottery C → ℝ) (π : Lottery (F → C)) (f : Act F C) : ℝ :=
  ∑ s : F → C, U (f s) * π.weights s

/-- An expected-utility representation of `R`: a nonconstant affine utility `U` on lotteries and a
probability `π` on states such that `f` is weakly preferred to `g` exactly when the expected
utility of `f` is at least that of `g`. -/
structure Representation {F C : Type*} [Fintype F] [Fintype C]
    (R : Act F C → Act F C → Prop) (U : Lottery C → ℝ)
    (π : Lottery (F → C)) : Prop where
  affine : IsAffineMap ℝ U
  nonconstant : ∃ p q, U p ≠ U q
  represents : ∀ f g, R f g ↔ expectedUtility U π g ≤ expectedUtility U π f

/-- Every representation of `R` has the state probability `π`, and its utility is a positive
affine transformation of `U`. -/
structure RepresentationUniqueness {F C : Type*} [Fintype F] [Fintype C]
    (R : Act F C → Act F C → Prop) (U : Lottery C → ℝ)
    (π : Lottery (F → C)) : Prop where
  probability_unique : ∀ (V : Lottery C → ℝ) (ρ : Lottery (F → C)),
    Representation R V ρ → ρ = π
  utility_unique : ∀ (V : Lottery C → ℝ) (ρ : Lottery (F → C)),
    Representation R V ρ → ∃ a b : ℝ, 0 < a ∧ ∀ p, V p = a * U p + b

open Classical in
/-- The probability of the event `E` under the distribution `π`. -/
def eventProbability {X : Type*} (π : Lottery X) (E : Set X) : ℝ :=
  π.weights.sum (fun s w => if s ∈ E then w else 0)

/-- **Discovering new consequences: reverse Bayesian updating.** For nonempty finite feasible-act
and consequence types, extend consequences along a proper embedding and identify the expanded
feasible-act labels with the old labels by an equivalence. Old states embed by composition, and
old lotteries extend by assigning zero mass to new consequences. Suppose every old nonnull state
remains nonnull after expansion. Weak order, Archimedean continuity, independence, monotonicity
and nontriviality for both preferences, together with invariant risk preferences and awareness
consistency, are equivalent to nonconstant affine expected-utility representations with all the
following refinements: expanded utility extends old utility; each utility is unique up
to a positive affine transformation; each state distribution is unique and assigns mass one to its
nonnull states; and probability ratios between old nonnull states are preserved.

Source: E. Karni and M.-L. Vierø, "‘Reverse Bayesianism’: a choice-based theory of growing
awareness",
American Economic Review 103(7) (2013), 2790–2810, Section IV.A, Theorem 1 and equations (4)–(6),
with definitions and axioms from Sections II–III and the normalization in Appendix A.
https://doi.org/10.1257/aer.103.7.2790 -/
theorem_wanted reverse_bayesian_updating
    (F F' C C' : Type*) [Fintype F] [Fintype F'] [Fintype C] [Fintype C']
    [Nonempty F] [Nonempty F'] [Nonempty C] [Nonempty C']
    (e : F' ≃ F) (ι : C ↪ C') (hproper : ∃ c' : C', c' ∉ Set.range ι)
    (R : Act F C → Act F C → Prop) (R' : Act F' C' → Act F' C' → Prop)
    (hfeasible : liftState e ι '' feasibleStates R ⊆ feasibleStates R') :
    (PreferenceAxioms R ∧ PreferenceAxioms R' ∧
      invariantRiskPreferences ι R R' ∧ awarenessConsistency e ι R R') ↔
    ∃ (U : Lottery C → ℝ) (U' : Lottery C' → ℝ)
      (π : Lottery (F → C)) (π' : Lottery (F' → C')),
      Representation R U π ∧ Representation R' U' π' ∧
      (∀ p : Lottery C, U' (p.map ι) = U p) ∧
      RepresentationUniqueness R U π ∧ RepresentationUniqueness R' U' π' ∧
      eventProbability π (feasibleStates R) = 1 ∧
      eventProbability π' (feasibleStates R') = 1 ∧
      ∀ s ∈ feasibleStates R, ∀ t ∈ feasibleStates R,
        π.weights s / π.weights t =
          π'.weights (liftState e ι s) / π'.weights (liftState e ι t)

end WantedExt.Economics.ReverseBayesianUpdatingWanted
