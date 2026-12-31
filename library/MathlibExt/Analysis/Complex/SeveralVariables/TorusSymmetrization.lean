/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.HermitianLocalChernModels
import Mathlib.MeasureTheory.Integral.CircleAverage
import Mathlib.Topology.Order.Compact

/-!
# Torus maxima on Reinhardt domains

The maximum is taken over independent rotations of the complex coordinates. Functions are
written on the ambient space, but the results on a rotation-invariant set use only their
values there. Plurisubharmonicity uses the continuous real-valued line-disc submean test.
-/

@[expose] public section

namespace TorusSymmetrization

open Set Metric
open MathlibExt.AlgebraicGeometry.HermitianLocalChernModels (Space IsPlurisubharmonic)

variable {n : ℕ}

/-- The coordinate torus in $\mathbb C^n$ consists of tuples with all moduli equal to one. -/
def torus (n : ℕ) : Set (Space n) := {w | ∀ i, ‖w i‖ = 1}

/-- A set $U$ is invariant under coordinate rotations if $wz$ belongs to $U$ for every
$z\in U$ and $w$ in the coordinate torus, with multiplication taken coordinatewise. -/
def IsRotationInvariant (U : Set (Space n)) : Prop :=
  ∀ w ∈ torus n, ∀ z ∈ U, w * z ∈ U

/-- The supremum of $u(wz)$ over the coordinate torus at $z\in\mathbb C^n$. This uses the
real supremum, with value zero if the set of values is unbounded above. -/
noncomputable def orbitMax (u : Space n → ℝ) (z : Space n) : ℝ :=
  sSup ((fun w => u (w * z)) '' torus n)

/-- A real function exhausts $U$ if for every real $c$ the closure of its strict sublevel
$\{z\in U : u(z) < c\}$ in the ambient $\mathbb C^n$ is compact and contained in $U$. -/
def Exhausts (u : Space n → ℝ) (U : Set (Space n)) : Prop :=
  ∀ c : ℝ, let K := closure {z ∈ U | u z < c}; IsCompact K ∧ K ⊆ U

private theorem isCompact_torus (n : ℕ) : IsCompact (torus n) := by
  simpa only [torus, mem_sphere, dist_zero_right] using
    (isCompact_pi_infinite fun _ : Fin n => isCompact_sphere (0 : ℂ) 1)

variable {U : Set (Space n)} {u : Space n → ℝ}

private theorem continuousOn_orbitMax (hU : IsRotationInvariant U) (hu : ContinuousOn u U) :
    ContinuousOn (orbitMax u) U := by
  have : CompactSpace (torus n) := isCompact_iff_compactSpace.mp (isCompact_torus n)
  let f (z : U) := (torus n).domRestrict fun w => u (w * z.val)
  have hf : Continuous (Function.uncurry f) :=
    hu.comp_continuous (f := fun p : U × torus n => p.2.val * p.1.val)
      (by fun_prop) (fun p => hU _ p.2.property _ p.1.property)
  apply continuousOn_iff_continuous_domRestrict.mpr
  change Continuous fun z : U => sSup ((fun w => u (w * z.val)) '' torus n)
  simpa only [f, image_univ, range_domRestrict] using
    (isCompact_univ.continuous_sSup (f := f) hf)

private theorem one_mem_torus : (1 : Space n) ∈ torus n := fun i => by simp

private theorem orbitMax_spec (hU : IsRotationInvariant U) (hu : ContinuousOn u U)
    {z : Space n} (hz : z ∈ U) :
    (∃ w ∈ torus n, orbitMax u z = u (w * z)) ∧
    ∀ w ∈ torus n, u (w * z) ≤ orbitMax u z := by
  have hc : ContinuousOn (fun w => u (w * z)) (torus n) :=
    hu.comp' (f := fun w => w * z) (by fun_prop) (fun w hw => hU w hw z hz)
  obtain ⟨w, hw, he, hle⟩ :=
    (isCompact_torus n).exists_sSup_image_eq_and_ge ⟨1, one_mem_torus⟩ hc
  exact ⟨⟨w, hw, he⟩, fun v hv => (hle v hv).trans_eq he.symm⟩

private theorem orbitMax_mul (u : Space n → ℝ) {w : Space n} (hw : w ∈ torus n) (z : Space n) :
    orbitMax u (w * z) = orbitMax u z := by
  unfold orbitMax
  apply congrArg sSup
  ext a
  constructor
  · rintro ⟨v, hv, rfl⟩
    refine ⟨v * w, fun i => ?_, congrArg u (mul_assoc v w z)⟩
    rw [Pi.mul_apply, norm_mul, hv i, hw i, one_mul]
  · rintro ⟨v, hv, rfl⟩
    have hdiv : v / w * w = v := by
      funext i
      exact div_mul_cancel₀ _ (norm_ne_zero_iff.mp ((hw i).trans_ne one_ne_zero))
    refine ⟨v / w, fun i => ?_, by simp only [← mul_assoc, hdiv]⟩
    rw [Pi.div_apply, norm_div, hv i, hw i, div_one]

/-- **Maximum over coordinate rotations.** Let $U\subseteq\mathbb C^n$ be invariant under
coordinate rotations and $u$ real-valued and continuous on $U$. For every $z\in U$ the
supremum of $u(wz)$ over tuples $w$ of unit-modulus coordinates is attained. The maximum is
continuous on $U$ and invariant under the same rotations. If the ambient closure of each
strict sublevel of $u$ in $U$ is compact and contained in $U$, the maximum has that property
as well. -/
theorem orbitMax_continuous_invariant_exhausts (U : Set (Space n)) (u : Space n → ℝ)
    (hU : IsRotationInvariant U) (hu : ContinuousOn u U) :
    (∀ z ∈ U, ∃ w ∈ torus n, orbitMax u z = u (w * z)) ∧
    ContinuousOn (orbitMax u) U ∧
    (∀ w ∈ torus n, ∀ z ∈ U, orbitMax u (w * z) = orbitMax u z) ∧
    (Exhausts u U → Exhausts (orbitMax u) U) := by
  refine ⟨fun _ hz => (orbitMax_spec hU hu hz).1, continuousOn_orbitMax hU hu,
    fun _ hw z _ => orbitMax_mul u hw z, ?_⟩
  intro he c
  have hsub : closure {z ∈ U | orbitMax u z < c} ⊆ closure {z ∈ U | u z < c} := by
    apply closure_mono
    rintro z ⟨hz, hlt⟩
    have hle := (orbitMax_spec hU hu hz).2 1 one_mem_torus
    rw [one_mul] at hle
    exact ⟨hz, hle.trans_lt hlt⟩
  exact ⟨(he c).1.of_isClosed_subset isClosed_closure hsub, hsub.trans (he c).2⟩

/-- **Torus maxima of continuous functions on Reinhardt domains.** For a nonempty connected
open Reinhardt domain $U\subseteq\mathbb C^n$ with $n\ge 1$ and a continuous real function
$u$ on $U$, the maximum of $u(wz)$ over coordinate rotations $w$ is attained at each $z\in U$.
It is continuous and rotation invariant on $U$, and is an exhaustion if $u$ is: the closure
of every strict sublevel in the ambient space is compact and contained in $U$. Completeness
is not assumed. Positive dimension, openness and connectedness (including nonemptiness)
specify the domain here but are not needed for the general assertion.

Source: [J. Lebl, *Tasty Bits of Several Complex Variables* (v4.5, §1.2, p. 25; §2.5,
Definition 2.5.3, p. 92)][lebl2026scv] (not read; unverified), for the conventions only.
The maximum result is derived here. -/
theorem orbitMax_of_reinhardt (U : Set (Space n)) (u : Space n → ℝ) (_hn : 1 ≤ n)
    (_hopen : IsOpen U) (_hconnected : IsConnected U) (hU : IsRotationInvariant U)
    (hu : ContinuousOn u U) :
    (∀ z ∈ U, ∃ w ∈ torus n, orbitMax u z = u (w * z)) ∧
    ContinuousOn (orbitMax u) U ∧
    (∀ w ∈ torus n, ∀ z ∈ U, orbitMax u (w * z) = orbitMax u z) ∧
    (Exhausts u U → Exhausts (orbitMax u) U) :=
  orbitMax_continuous_invariant_exhausts U u hU hu

/-- **Preservation of the complex-line submean inequality.** On a rotation-invariant subset
$U$ of $\mathbb C^n$, let $u$ be continuous and real-valued and satisfy the submean inequality
on every closed complex line disc contained in $U$. Its maximum over coordinate rotations
is again continuous and plurisubharmonic in this sense, is rotation invariant and is an
exhaustion if $u$ is. The circle integrability and submean tests include every direction
and every positive radius. -/
theorem orbitMax_lineSubmean (U : Set (Space n)) (u : Space n → ℝ)
    (hU : IsRotationInvariant U) (hu : IsPlurisubharmonic u U) :
    IsPlurisubharmonic (orbitMax u) U ∧
    (∀ w ∈ torus n, ∀ z ∈ U, orbitMax u (w * z) = orbitMax u z) ∧
    (Exhausts u U → Exhausts (orbitMax u) U) := by
  obtain ⟨hmax, hc, hrot, he⟩ := orbitMax_continuous_invariant_exhausts U u hU hu.1
  refine ⟨⟨hc, ?_⟩, hrot, he⟩
  intro z b r hr hdisc
  have hz : z ∈ U := by simpa using hdisc 0 (by simpa using hr.le)
  obtain ⟨w, hw, hcenter⟩ := hmax z hz
  have hd (t : ℂ) (ht : ‖t‖ ≤ r) : w * z + t • (w * b) ∈ U := by
    rw [← mul_smul_comm, ← mul_add]
    exact hU w hw _ (hdisc t ht)
  obtain ⟨hi, hmean⟩ := hu.2 (w * z) (w * b) r hr hd
  have hi' : CircleIntegrable (fun t : ℂ => orbitMax u (z + t • b)) 0 r := by
    apply ContinuousOn.circleIntegrable hr.le
    apply hc.comp' (f := fun t : ℂ => z + t • b) (by fun_prop)
    intro t ht
    exact hdisc t (by simpa [mem_closedBall, dist_zero_right] using sphere_subset_closedBall ht)
  refine ⟨hi', ?_⟩
  rw [hcenter]
  refine hmean.trans (Real.circleAverage_mono hi hi' ?_)
  intro t ht
  have ht' : ‖t‖ = r := by simpa [mem_sphere, dist_zero_right, abs_of_pos hr] using ht
  rw [← mul_smul_comm, ← mul_add]
  exact (orbitMax_spec hU hu.1 (hdisc t ht'.le)).2 w hw

/-- **Torus symmetrization of continuous plurisubharmonic exhaustions.** For $n\ge 1$ let
$U\subseteq\mathbb C^n$ be a nonempty connected open Reinhardt domain, not necessarily
complete. If $u$ is continuous, real-valued and plurisubharmonic on $U$, the maximum of
$u(wz)$ over coordinate rotations is continuous, plurisubharmonic and rotation invariant.
Plurisubharmonicity means the submean inequality on each complex line disc with closure
in $U$. If the ambient closures of the strict sublevels of $u$ in $U$ are compact and
contained in $U$, the same holds for the maximum. Positive dimension, openness and
connectedness (including nonemptiness) are only needed to specify the domain convention.

Source: [J. Lebl, *Tasty Bits of Several Complex Variables* (v4.5, §1.2, p. 25; §2.4,
Definition 2.4.8, pp. 83–84; §2.5, Definition 2.5.3, p. 92)][lebl2026scv]
(not read; unverified), for the conventions only. The symmetrization result is derived here. -/
theorem orbitMax_lineSubmean_of_reinhardt (U : Set (Space n)) (u : Space n → ℝ) (_hn : 1 ≤ n)
    (_hopen : IsOpen U) (_hconnected : IsConnected U) (hU : IsRotationInvariant U)
    (hu : IsPlurisubharmonic u U) :
    IsPlurisubharmonic (orbitMax u) U ∧
    (∀ w ∈ torus n, ∀ z ∈ U, orbitMax u (w * z) = orbitMax u z) ∧
    (Exhausts u U → Exhausts (orbitMax u) U) :=
  orbitMax_lineSubmean U u hU hu

end TorusSymmetrization
