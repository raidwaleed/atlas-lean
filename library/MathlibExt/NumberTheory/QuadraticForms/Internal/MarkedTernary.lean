/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.NumberTheory.Padics.PadicIntegers
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# The 290 theorem, first part: from local conditions to an integral representation

This is the map of the first part of the proof of the 290 theorem, chapters A and 1 to 5. Its last
section is about this file. Chapters 6 to 9 and the theorem are the second part, with their map in
the theorem's file, `MathlibExt/NumberTheory/TwoNinetyTheorem.lean`.

## What this part proves

Take a positive definite real matrix whose quadratic form has integer values on integer vectors,
and let `m` be the number to represent. This part turns the question into congruences for a
finite list of forms, in three steps.

* **Four vectors in the given form (1).** Suppose that the form represents 1, 2, 3, 5 and the test
  norms of the stages below. Then some four integral vectors in it have a polar matrix that extends
  one of 35 listed ternary matrices `T`. `findExtension` gives this extension `A`, a form in four
  variables whose values are twice values of the given form. So `A` need only take the value `2m`;
  we then say that `A` represents `m`.
* **A row of a finite table (3).** `Keys.select` finds the row with the key of `A` among 9,165, and
  `Extension.sameKey.represents` carries a representation of `m` from the row to `A`.
* **A vector for `m` on the row (2, 4, 5).** Fix the fourth coordinate `w` and complete the square
  (A). We need a ternary vector of a prescribed norm **and** residue. Local solutions give the
  norm and a transported residue on a possibly different lattice, called a receiver (2). The
  neighbour tests (4–5) get us back to the original ternary matrix with the prescribed residue.

With the plans verified in 5, the last step ends in `Neighbour.singleton_represents`,
`Neighbour.odd_represents` and `Plan.represents`: the row represents `m` if some `w` meets the
following conditions.

* The signed residual `g` of A is negative. This gives a real point in 2.
* At this `w`, the equation for `m` has a solution over the p-adic integers for each prime
  `p ∣ det T`. These solutions give the rational point in 2 and its residue.
* The mark at `w` is unique in the sense of A. This is used when a vector is back on `T` and its
  residue is only some image of the mark (2, 4).
* `g` passes one of the neighbour tests of the stage. This brings the vector back to `T` in 5. The
  21 stages whose family has one member need no test: their only receiver is `T` itself.

The second part shows that for each row and each squarefree `m` outside a list of exceptions such
a `w` exists, or gives a vector outright.

Chapter paths are relative to `library/MathlibExt/NumberTheory/QuadraticForms/Internal/`. Names of
declarations are given by their endings: `Plan.represents`, for example, is
`Neighbour.Plan.represents` in the namespace `NumberTheory.QuadraticForms.Internal`. Names that
begin with `TernaryGenus` are in the library's `MathlibExt.NumberTheory`. In each chapter, `Needed
for` lists the chapters that use one of its declarations by name, even if they import its files
only through others. It leaves out those that depend on it only through another chapter.

## A. The equation and the mark

An extension `A` has ternary polar matrix `T`, column of pairings `b` and fourth norm
`t`. For `x ∈ ℤ³` and `w ∈ ℤ`, `A.value x w = xᵀ T x + 2w bᵀ x + 2t w²` must equal
**twice** the target `m`. Write `d = det T`, `D = 2td - bᵀ adj(T) b` for the bordered
determinant, and `g = D w² - 2dm` for the signed residual. For symmetric `T` with `d ≠ 0`,
completing the square with `y = d x + w adj(T) b` gives the problem `A.marked m w`:

* `yᵀ T y = -d g`;
* `y ≡ w adj(T) b (mod d)` coordinatewise. This residue is the mark.

The congruence makes the recovered `x` integral; `Extension.value_of_marked` proves the
return direction. `Extension.uniqueMark` says that the mark is unique up to integral
isometries of `T`: for every residue `z` with `T z ≡ 0 (mod d)` that has the mark's norm
modulo `2d²` and its additive order modulo `d`, one of them takes `z` to the mark.

A stage specifies `T`, a test norm and the allowed direct divisors. It admits `A`
(`Stage.admits`) if `A` has its matrix and its test norm and `D > 0`. It also lists signed
prime tests where no move at two is used: just the empty test for the 21 stages that need no
neighbour, and nonempty ones for four others. The ten stages that also move at two take their
tests from the plans in 5. The other shared tools expand three-coordinate arithmetic, solve a
linear congruence and encode sets of indices or residues as bit masks.

- Main statements: `stages`, `Stage.admits`, `Extension.value_of_marked`, `Extension.uniqueMark`
- Files: `TernaryStages.lean`, `MarkedTernary.lean`, `TernaryArithmetic.lean`,
  `PeriodicMask.lean`
- Needed for: all

## 1. Choosing an extension inside the given form

Integrality gives even diagonal values for the polar pairing, hence integral pairings
by polarisation. Start with norms 1 and 2; take 5 if the pairing vanishes and 3 otherwise.
Bounds on the pairings and the checked changes of generators in `InitialTriple` give a
listed ternary stage. Adjoin a vector of its test norm. If the bordered determinant is
zero, `DependentExtension` forces a switch to `stage4`, where the obstruction cannot
recur. The result has `T` positive definite with even diagonal, `D > 0`, and every
`A.value x w` is twice the original form's value on an integral vector.

- Main statement: `findExtension`
- Files: `Escalation.lean`, `IntegralGram.lean`, `InitialTriple.lean`, `DependentExtension.lean`
- Needed for: the theorem

## 2. Finding a receiving lattice

From here on `T` is positive definite with even diagonal. Its stage has a checked
receiving family (so `d` is even and at most 80). Suppose `g < 0` and `A.value x w = 2m`
at this `w` has a solution over the p-adic integers for each prime `p ∣ d`. The sign
gives a real point on the ternary quadric. Any other prime is odd, since `d` is even, and there
the form of `T` represents every integer (`TernaryGenus.exists_padic_of_not_dvd`).
`Extension.initialPoint` now gives a rational point by Hasse–Minkowski. Using
`Quadric.weakApproximation`, `Extension.approximate` imposes the prescribed local cosets;
`rationalPoint_of_approximated` gives a denominator coprime to `d`. `LocalSlope` also
provides the one-variable lifting test used in 4 and 6 to prove local solubility.

Choose `l > 0` coprime to `d` with `l² ∣ g` (`l = 1` always works). `Extension.receive_of_point`
clears the denominator of the point divided by `l`, by the descent through neighbouring lattices
in `TernaryGenus.exists_neighbor_descent`. This **changes the lattice** but preserves the
determinant, transports the mark and makes the vector divisible by `l`. Reduce to a
bounded triple. The certificate for each enumerated candidate either changes basis into
the family or rules it out by a radical residue that could not be transported. Thus a
member carries the data (`Extension.carries`). See `Neighbour.classified_point` in 5 for the
calls in order. If that member is `T` itself, the vector has the right norm, but its residue is
only the image of the mark under a rational isometry. `Extension.marked_of_return` replaces it
by a marked point, provided that the mark is unique.

- Main statements: `Receiver.classified_sound`, `Receiver.entries_checked`, `Extension.approximate`,
  `Extension.receive_of_point`, `Extension.carries.reduce`, `Extension.marked_of_return`
- Files: `ReceiverCertificate.lean`, `ReceiverTable.lean`, `BoundedTriple.lean`,
  `ReceiverSearch.lean`, `ReduceReceiver.lean`, `MarkTransport.lean`, `ClearDenominator.lean`,
  `RationalCoordinates.lean`, `ApproximateCoset.lean`, `QuadricApproximation.lean`,
  `QuadricParameters.lean`, `InitialPoint.lean`, `LocalSlope.lean`
- Needed for: 3, 4, 5, 6

## 3. Replacing an extension by a canonical row

For fixed positive definite `T`, the key consists of `D` and the mark at `w = 1` up to
sign. Equality of keys preserves `g` and identifies the marks up to sign for every `w`.
Negate `y` if necessary, then use chapter A. No local certificates need to be transferred.

For an admitted extension, `Keys.normalise` bounds the three pairings and reverses the
fourth vector if necessary. `KeysA` through `KeysG` check the resulting half-box. With
`D` fixed, `Folded.tag_sound` converts a match of folded linear residues into a match of
shift classes up to sign, using checked separation on a spanning finite grid. `Keys.select`
returns a table, an in-range row and the key equality. At some stages no linear residue is
needed: among the residues `z` with `T z ≡ 0 (mod d)`, the norm modulo `2d²` alone fixes the
class up to sign. `Folded.scalar_sound` extracts this fact from the check of the keys. It is
the scalar grid check of 6, 8 and 9.

The same grid also serves to prove `Extension.uniqueMark` for 6. `MarkGrid.unique` proves it
for the marks whose bit is set in the grid's `good`, and 6 uses only those. An unset bit says
nothing about its mark.

- Main statements: `Keys.select`, `Extension.sameKey.represents`, `MarkGrid.unique`,
  `Folded.scalar_sound`
- Files: `AllKeys.lean`, `CanonicalExtension.lean`, `NormaliseKeys.lean`,
  `KeyPolynomial.lean`, `MarkGrid.lean`, `MarkOrbits.lean`, `OrbitTable.lean`,
  `FoldedKeys.lean`, `FoldedGrid.lean`, `KeySearch.lean`, `KeysA.lean`, `KeysB.lean`,
  `KeysC.lean`, `KeysD.lean`, `KeysE.lean`, `KeysF.lean`, `KeysG.lean`
- Needed for: 5, 6, 7, 8, 9, the theorem

## 4. Moving a vector between receivers

The vertices of a neighbour diagram are the forms in the family from chapter 2, with
`T` at vertex zero. The other forms are checked to be symmetric with the determinant of `T`
(`Diagram.aligned`). An edge gives a rational isometry `P/p`; to move an integral vector
`y` along it, `P y` must be divisible by `p`. A label specifies an edge. Incidence is
the condition on `y` that makes it usable. A rule has one slot per listed signed prime:
a positive slot asks for one incident label, a negative slot for two distinct labels.

For vectors of norm `-d g` on a non-target vertex, a checked chart at an odd prime
`p ∤ d` gives at least one label if `g` is a square modulo `p`, and at least two for a
nonzero square (`Chart.incident`). At two, with `d` twice an odd integer, the checked
incidence table and even pairings give at least one if `4 ∣ g` and at least two if
`8 ∣ g - 1` (`Dyadic.incident_two_lines`). The halving lemmas and the seeds, which
`Dyadic.seeds_of_mem` gives for the ten stages that move at two, prepare the stronger
starting condition for an immediate move at two in 5.

In the diagram of the ternary matrix of `A`, `Diagram.root.move` takes a point in transit
from a vertex whose form is not `T` across an available incident edge. Before the first move
at two, the vector carries a lift of the original mark. Afterwards we retain even pairings
and the exact norm, but need the radical condition and the mark's order only modulo the odd
part of `d`. On reaching `T`, parity and the norm recover the missing information at two.
`Transit.finish` uses orbit uniqueness to recover the mark. For a checked channel on a move
to another non-target vertex, `Channel.push` supplies the reverse label and transports
labels at supported side primes.

- Main statements: `Diagram.root.move`, `Channel.push`, `Transit.finish`, `Dyadic.seeds_of_mem`
- Files: `RootMovement.lean`, `NeighbourMoves.lean`, `IncidentMoves.lean`, `ChartedSlot.lean`,
  `PrimeBlock.lean`, `NeighbourDiagram.lean`, `RuleNetwork.lean`, `DyadicIncidence.lean`,
  `DyadicArrows.lean`, `DyadicChecks.lean`, `DyadicFrame.lean`, `ParityMark.lean`,
  `OddMark.lean`, `MixedMoves.lean`, `HalfResidual.lean`, `HalfEquation.lean`,
  `ReceiveFour.lean`, `DyadicSeeds.lean`, `ProjectiveTransport.lean`, `NeighbourChannels.lean`
- Needed for: 5, 6, 8, 9

## 5. Why a verified plan forces a return

Assume the sign and local hypotheses of chapter 2 and that the mark is unique (A).
`Neighbour.classified_point` puts a vector in the family. In a one-member family this
already suffices. Otherwise a plan specifies simultaneous rules and whether an immediate
move at two is allowed. There are three ways to return:

* For `l` as in 2 on the stage's direct list, the common divisor makes a checked move
  to `T` usable from every other vertex.
* An immediate move at two requires a plan enabling it and a checked edge to `T` from
  every other vertex. With `d` twice an odd integer, the dyadic seeds and `g` zero or
  four modulo sixteen, `Neighbour.classified_four` solves a halved equation and doubles
  the classified vector. Its pairings are divisible by four, so all three labels work.
* For a simultaneous rule whose slots are available and pass the tests in 4, take
  `l = 1`. Suppose there is no marked point on `T`. A genuine point in transit must
  then lie off the target and admit simultaneous label choices. The reverse and side
  labels in 4 give partial choices after a move; `TestCase.complete` fills in missing
  second labels. Adding slots and pruning incompatible tuples therefore cannot erase
  all genuine choices. A checked schedule uses only slots of the rule and ends empty:
  a contradiction (`Schedule.returns`).

The `PrimeData` files give the diagrams, the `Channels` files the changes of labels.
`MixedPlansA` through `MixedPlansD` apply `Plan.solves_of_verified` to these data and
the elimination schedules for the 14 non-singleton stages. `Plan.represents` uses chapter A
to turn the marked point into a representation. `DischargeRules` gives the versions for
singleton families and for plans using only odd primes.

- Main statements: `Plan.solves_of_verified`, `Plan.represents`, `Neighbour.singleton_represents`,
  `Neighbour.odd_represents`
- Files: `PlanTransfer.lean`, `CollectReceiver.lean`, `RootChoices.lean`, `TileLookup.lean`,
  `TileCheck.lean`, `RootRefutation.lean`, `CombineRefutations.lean`, `PrimeDataA.lean`,
  `PrimeDataB.lean`, `PrimeDataC.lean`, `PrimeDataD.lean`, `ChannelsA.lean`, `ChannelsB.lean`,
  `ChannelsC.lean`, `ChannelsD.lean`, `MixedPlansA.lean`, `MixedPlansB.lean`,
  `MixedPlansC.lean`, `MixedPlansD.lean`, `DischargeRules.lean`
- Needed for: 6, 7, 8, 9

## References

The theorem and the escalation are due to M. Bhargava and J. Hanke, *Universal quadratic forms and
the 290-Theorem*, preprint (2011). As in the paper, the proof here starts with an escalation to
forms in four variables. From there on it takes another route: instead of computing with modular
forms, it moves between neighbouring ternary forms and checks a finite table.

Earlier work: Chang Su, *A Lean 4 formalization of the Bhargava–Hanke 290 theorem*, Zenodo (2026)
(not read; unverified). This formalization makes no claim of independence or priority.

## This file

The first lemmas are used throughout: adjugates, pulling a form back and one linear congruence.
The rest states the problem of chapter A: extensions, their values and residuals, local
solubility, the mark and what a receiving matrix has to carry. The matrices represent the polar
form, so diagonal entries are twice the norms.
-/

open Matrix

@[expose] public section

namespace NumberTheory.QuadraticForms.Internal

theorem mulVec_adjugate_mulVec (T : Matrix (Fin 3) (Fin 3) ℤ) (x : Fin 3 → ℤ) :
    T *ᵥ T.adjugate *ᵥ x = T.det • x := by
  rw [← cramer_eq_adjugate_mulVec, mulVec_cramer]

theorem adjugate_mulVec_mulVec (T : Matrix (Fin 3) (Fin 3) ℤ) (x : Fin 3 → ℤ) :
    T.adjugate *ᵥ T *ᵥ x = T.det • x := by
  rw [mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec]

/- Pairing two images under `P` is pairing the vectors for the form pulled back along `P`. -/
theorem pull_pairing (B P : Matrix (Fin 3) (Fin 3) ℤ) (x y : Fin 3 → ℤ) :
    (P *ᵥ x) ⬝ᵥ B *ᵥ P *ᵥ y = x ⬝ᵥ (Pᵀ * B * P) *ᵥ y := by
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec x Pᵀ, vecMul_transpose]

/- A rational isometry `R / r` preserves the value of a vector with integral image. -/
theorem scaled_value {B C R : Matrix (Fin 3) (Fin 3) ℤ} {r : ℤ} {y z : Fin 3 → ℤ} (hr : r ≠ 0)
    (hR : Rᵀ * C * R = r ^ 2 • B) (hy : R *ᵥ y = r • z) : z ⬝ᵥ C *ᵥ z = y ⬝ᵥ B *ᵥ y := by
  have h := pull_pairing C R y y
  rw [hR, hy, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_mulVec, dotProduct_smul] at h
  simp only [smul_eq_mul] at h
  exact mul_left_cancel₀ (pow_ne_zero 2 hr) (by linear_combination h)

/- A linear congruence whose coefficient is a unit has a solution among the least residues. -/
theorem solve_congruence {a r : ℤ} (ha : IsCoprime a r) (hr : 0 < r) (z : ℤ) :
    ∃ y : ℕ, (y : ℤ) < r ∧ r ∣ a * y - z := by
  obtain ⟨u, v, h⟩ := ha
  obtain ⟨y, hy, he⟩ := Int.existsUnique_equiv_nat (u * z) hr
  refine ⟨y, hy, ?_⟩
  convert dvd_sub (he.symm.dvd.mul_left a) (dvd_mul_left r (v * z)) using 1
  linear_combination z * h

/- The integral data of a ternary form extended by one vector. -/
structure Extension where
  /- The matrix of the polar form on the first three vectors. -/
  T : Matrix (Fin 3) (Fin 3) ℤ
  /- The three pairings with the fourth vector. -/
  b : Fin 3 → ℤ
  /- The quadratic value of the fourth vector. -/
  t : ℤ

namespace Extension

/- Twice the quadratic value on the four coordinates. -/
def value (A : Extension) (x : Fin 3 → ℤ) (w : ℤ) : ℤ :=
  x ⬝ᵥ A.T *ᵥ x + 2 * w * (A.b ⬝ᵥ x) + 2 * A.t * w ^ 2

/- Numerator of the shift in the ternary variables. -/
def shift (A : Extension) (w : ℤ) : Fin 3 → ℤ := w • (A.T.adjugate *ᵥ A.b)

/- Determinant of the bordered matrix. -/
def discriminant (A : Extension) : ℤ :=
  2 * A.t * A.T.det - A.b ⬝ᵥ A.T.adjugate *ᵥ A.b

/- The signed residual after completing the square. -/
def residual (A : Extension) (m : ℕ) (w : ℤ) : ℤ :=
  A.discriminant * w ^ 2 - 2 * A.T.det * m

/- Local solubility at a single prime, in the original coordinates. -/
def solubleAt (A : Extension) (p : ℕ) [Fact p.Prime] (m : ℕ) (w : ℤ) : Prop :=
  ∃ x : Fin 3 → ℤ_[p], x ⬝ᵥ (A.T.map fun a => (a : ℤ_[p])) *ᵥ x +
    2 * w * ((fun i => (A.b i : ℤ_[p])) ⬝ᵥ x) + 2 * A.t * (w : ℤ_[p]) ^ 2 = 2 * m

/- An integral solution at each prime dividing the ternary determinant. -/
def locallySoluble (A : Extension) (m : ℕ) (w : ℤ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], (p : ℤ) ∣ A.T.det → A.solubleAt p m w

/- The vector `y` on `B` carries the image of the shift under a rational isometry whose
denominator is prime to the determinant. -/
def lifted (A : Extension) (w : ℤ) (B : Matrix (Fin 3) (Fin 3) ℤ) (y : Fin 3 → ℤ) : Prop :=
  ∃ (P : Matrix (Fin 3) (Fin 3) ℤ) (a : ℤ), 0 < a ∧ IsCoprime a A.T.det ∧
    Pᵀ * B * P = a ^ 2 • A.T ∧ ∀ i, A.T.det ∣ a * y i - (P *ᵥ A.shift w) i

/- A receiving matrix carrying a vector with the transported residue, the required norm and the
common divisor `l`. -/
def carries (A : Extension) (m : ℕ) (w l : ℤ) (B : Matrix (Fin 3) (Fin 3) ℤ) : Prop :=
  B.PosDef ∧ (∀ i, 2 ∣ B i i) ∧ B.det = A.T.det ∧
    ∃ y : Fin 3 → ℤ, A.lifted w B y ∧ y ⬝ᵥ B *ᵥ y = -A.T.det * A.residual m w ∧ ∀ i, l ∣ y i

/- A representation in the original ternary lattice with the prescribed shift. -/
def marked (A : Extension) (m : ℕ) (w : ℤ) : Prop :=
  ∃ y : Fin 3 → ℤ, y ⬝ᵥ A.T *ᵥ y = -A.T.det * A.residual m w ∧
    ∀ i, A.T.det ∣ y i - A.shift w i

/- The shift belongs to the radical of the ternary matrix modulo its determinant. -/
theorem shift_radical (A : Extension) (w : ℤ) : ∀ i, A.T.det ∣ (A.T *ᵥ A.shift w) i := by
  rw [shift, mulVec_smul, mulVec_adjugate_mulVec]
  exact fun i => (dvd_mul_right _ (A.b i)).mul_left w

/- For a symmetric ternary part of nonzero determinant, a marked point gives an integral `x`
with `A.value x w = 2 * m`. -/
theorem value_of_marked (A : Extension) (hs : A.T.IsSymm) (hd : A.T.det ≠ 0)
    (m : ℕ) (w : ℤ) (h : A.marked m w) : ∃ x : Fin 3 → ℤ, A.value x w = 2 * m := by
  obtain ⟨y, hy, hdiv⟩ := h
  choose x hx using hdiv
  refine ⟨x, ?_⟩
  let u := A.T.adjugate *ᵥ A.b
  have hu : A.T *ᵥ u = A.T.det • A.b := mulVec_adjugate_mulVec _ _
  have hx' : y = A.T.det • x + w • u := by
    funext i
    exact (sub_eq_iff_eq_add.mp (hx i))
  have hux : u ⬝ᵥ A.T *ᵥ x = A.T.det * (A.b ⬝ᵥ x) := by
    rw [hs.dotProduct_mulVec_comm, hu, dotProduct_smul, dotProduct_comm, smul_eq_mul]
  have hsq : y ⬝ᵥ A.T *ᵥ y = A.T.det ^ 2 * A.value x w - A.T.det * A.discriminant * w ^ 2 := by
    rw [hx']
    simp only [mulVec_add, mulVec_smul, hu, add_dotProduct, dotProduct_add, smul_dotProduct,
      dotProduct_smul, smul_eq_mul, hux, dotProduct_comm x A.b, dotProduct_comm u A.b]
    unfold value discriminant
    dsimp [u]
    ring
  apply mul_left_cancel₀ (pow_ne_zero 2 hd)
  unfold residual at hy
  linear_combination hy - hsq

end Extension

end NumberTheory.QuadraticForms.Internal
