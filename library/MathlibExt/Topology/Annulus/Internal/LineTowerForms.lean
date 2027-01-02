/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Annulus.Internal.FormStep
public import MathlibExt.Topology.Annulus.Internal.IsometryStep
public import MathlibExt.Topology.Annulus.Internal.EuclideanUnits
import MathlibExt.Topology.Annulus.Internal.ReachPoint
/-!
# Forms over products of the line

Nonsingular forms over the product of an odd number of lines are stably hyperbolic, and isometries
of hyperbolic modules over the product of an even number of lines are reachable. The first statement
is the vanishing of the even-dimensional quadratic L-groups of bounded integer modules over
Euclidean spaces of odd dimension; see A. Ranicki, *Lower K- and L-theory*, London Math. Soc.
Lecture Note Series 178 (1992). It is formalized here.
-/

@[expose] public section

open Set Function Module

namespace MathlibExt.Topology.Annulus.Internal

open MathlibExt.LinearAlgebra.BoundedMatrix

-- Every nonsingular form over `X` is stably hyperbolic.
@[nolint docBlame]
def FormsTriv (X : Type) [PseudoMetricSpace X] (ε : ℤ) : Prop :=
  ∀ (M : Type) [AddCommGroup M] (A : Geo X M) (θ : BHom A A), IsNonsing ε θ → Triv ε θ

-- Every isometry of hyperbolic modules over `X` is reachable.
@[nolint docBlame]
def IsosReach (X : Type) [PseudoMetricSpace X] (ε : ℤ) : Prop :=
  ∀ (M N : Type) [AddCommGroup M] [AddCommGroup N] (A : Geo X M) (B : Geo X N) (U : HIso (-ε) A B),
    Reach U

-- Isometries over a point are reachable.
private theorem isosReach_point {ε : ℤ} (hε : ε * ε = 1) : IsosReach Unit ε :=
    fun M N _ _ A B U => by
  classical
  have h1 : ∀ {L : Type} [AddCommGroup L] (C : Geo Unit L), Finite C.ι := fun C => by
    have h2 := C.lf () 0
    exact Set.finite_univ_iff.1 (h2.subset fun i _ => (dist_self _).le)
  have _ := h1 A
  have _ := h1 B
  have _ := Fintype.ofFinite A.ι
  have _ := Fintype.ofFinite B.ι
  exact reach_of_finite hε U

-- Isometries over an even number of lines are reachable, and forms over an odd number of lines are
-- stably hyperbolic.
theorem tower_forms (m : ℕ) :
    (let _ := (LineTower (2 * m)).2; ∀ ε : ℤ, ε * ε = 1 → IsosReach (LineTower (2 * m)).1 ε) ∧
      (let _ := (LineTower (2 * m + 1)).2; ∀ ε : ℤ, ε * ε = 1 → FormsTriv (LineTower (2 * m + 1)).1
        ε) := by
  have hstep : ∀ m, (let _ := (LineTower (2 * m)).2; ∀ ε : ℤ, ε * ε = 1 →
    IsosReach (LineTower (2 * m)).1 ε) →
      (let _ := (LineTower (2 * m + 1)).2; ∀ ε : ℤ, ε * ε = 1 → FormsTriv (LineTower (2 * m + 1)).1
        ε) := by
    intro m h _ ε hε M _ A θ hθ
    let _ := (LineTower (2 * m)).2
    exact triv_prod_real (X := (LineTower (2 * m)).1) hε (fun A' B' U' => h ε hε _ _ A' B' U')
      (idempotents_tower (2 * m) 0) θ hθ
  induction m with
  | zero => exact ⟨fun ε hε => isosReach_point hε, hstep 0 fun ε hε => isosReach_point hε⟩
  | succ m ih =>
    have h : (let _ := (LineTower (2 * (m + 1))).2; ∀ ε : ℤ, ε * ε = 1 →
        IsosReach (LineTower (2 * (m + 1))).1 ε) := by
      intro _ ε hε M N _ _ A B U
      let _ := (LineTower (2 * m + 1)).2
      exact reach_prod_real (X := (LineTower (2 * m + 1)).1) hε
        (fun A' θ hθ => ih.2 (-ε) (by rw [neg_mul_neg, hε]) _ A' θ hθ)
          (idempotents_tower (2 * m + 1) 0) U
    exact ⟨h, hstep _ h⟩

end MathlibExt.Topology.Annulus.Internal
