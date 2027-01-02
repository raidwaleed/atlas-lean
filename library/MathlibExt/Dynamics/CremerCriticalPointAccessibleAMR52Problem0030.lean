/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Dynamics.QuadraticCremerShared
import Mathlib.Analysis.Complex.BorelCaratheodory
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import MathlibExt.Analysis.Complex.Bloch
import MathlibExt.Analysis.Complex.DiskMoments
import MathlibExt.Analysis.Complex.Hurwitz
import MathlibExt.Analysis.Complex.InjectiveHolomorphic
import MathlibExt.Analysis.Complex.KoebeQuarter
import MathlibExt.Analysis.Complex.LogOnBall
import MathlibExt.Analysis.Complex.NormalFamilies
import MathlibExt.Dynamics.CubicParameterJordanBoundary.Crossing
import MathlibExt.Dynamics.CubicParameterJordanBoundary.Degree
import MathlibExt.Dynamics.CubicParameterJordanBoundary.LengthArea
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Matrix.Gershgorin
import Mathlib.NumberTheory.DiophantineApproximation.Basic
import Mathlib.RingTheory.Complex
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.Tactic
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-!
# The critical point of a Cremer quadratic polynomial is not accessible (Milnor, Problem 5; Kiwi)

Milnor, Problems on local connectivity, in B. Bielefeld and M. Lyubich (eds.), Problems in
holomorphic dynamics (Stony Brook, 1992), Problem 5: can the critical point of a Cremer polynomial
`P(z) = z² + e^{2πiα} z` be accessible from the complement of its Julia set? Kiwi proved that it
cannot. This file proves that result.

## Main definitions

* `IsAccessible α z`: `z` is the endpoint of a path whose other points avoid the Julia set of `P_α`.
* `cremerCriticalPointAccessible`: for some Cremer parameter `α` the critical point of `P_α` is
  accessible.

## Main results

* `cremerCriticalPointAccessible_refuted`: `cremerCriticalPointAccessible` is false.

## Proof outline

Write `Q z = z² + l z` with `|l| = 1` and `l` not a root of unity, `K` for the filled Julia set and
`c = -l/2` for the critical point. Assume that `Q` is not linearizable at `0` and that a path
off the Julia set ends at `c`.

1. *Attracting cycles.* Inverse branches along an attracting cycle are bounded, so its basin
   contains the critical value; hence there is at most one attracting cycle. Perturbing `Q` near `0`
   and another non-repelling cycle would give two, so every cycle other than `{0}` is repelling.
2. *`K` has no interior.* The means of the maps `l⁻ʲ Qʲ` show that `0` is not an interior point, and
   Koebe's one-quarter theorem then gives `c ∈ K`. A component of the interior of `K` that is
   mapped into itself by an iterate `T` contains no periodic point by step 1. A nonconstant limit of
   iterates of `T` gives a nowhere vanishing invariant vector field, which is impossible, and if the
   iterates tend to a boundary point, this point is `0`, which is excluded with a logarithm on the
   component and Bloch's theorem. For a wandering component, a bounded function `μ` carried by the
   grand orbit of two discs with distinct centers, satisfying `μ Q' = (μ ∘ Q) conj Q'` and
   integral zero, has a Cauchy
   transform `v` with `v ∘ Q = Q' v`. So `v` vanishes off `K`, hence on the Julia set, which
   contradicts the choice of `μ` on the discs.
3. *Rays.* So the path runs in the complement of `K`, which is parametrized by the right half plane
   through the Böttcher map. A length and area estimate shows that an external ray lands at `c`.
   Every repelling periodic point is the landing point of a periodic ray.
4. *No small cycles.* The ray landing at `c` and its image under `z ↦ -l - z` separate the plane, so
   the angles of the rays landing at cycles near `0` lie in an open half circle. Two different
   cycles of the doubling map do not fit there. So some disc about `0` contains no cycle except
   `{0}`.
5. *Arithmetic.* For a primitive `q`-th root of unity `ζ` the `q`-th iterate of `z² + ζ z` is
   `z + a z^(q+1) + ⋯` with `a ≠ 0` by step 1. As `a` is an algebraic integer, `|a|` is not too
   small, and without small cycles this bounds `|l^q - 1|` from below by `exp (-C q^d)`.
6. *Linearization.* Without small cycles, the quotient `(Q^q z - z) / z` has no zeros near `0`. Its
   logarithm is controlled at the times `q` of best approximation, and this gives a sequence of
   coordinates in which `Q` is closer and closer to the rotation `z ↦ l z`, on discs of radius
   bounded below. A limit linearizes `Q` at `0`, a contradiction.

## References

* J. Milnor, Problems on local connectivity, in B. Bielefeld and M. Lyubich (eds.), Problems in
  holomorphic dynamics (Stony Brook, 1992), arXiv:math/9205209, Problem 5,
  https://www.math.stonybrook.edu/open-problems-dynamical-systems. UnsolvedMath record UM-05300030
  (`AMR-052-0030`), dataset ulamai/UnsolvedMath v1.8.0, CC BY 4.0.
* J. Kiwi, Non-accessible critical points of Cremer polynomials, Ergodic Theory Dynam. Systems 20
  (2000); arXiv:math/9502235, https://doi.org/10.1017/S0143385700000754. The proof given here is not
  the one of this paper.
-/

namespace MathlibExt.Dynamics.CremerCriticalPointAccessibleAMR52Problem0030Wanted

@[expose] public section

open Complex

/-- The point `z` is accessible from the complement of the Julia set of `P_α`: it is the endpoint
of a path whose other points avoid the Julia set. -/
def IsAccessible (α : ℝ) (z : ℂ) : Prop :=
  ∃ γ : ℝ → ℂ, ContinuousOn γ (Set.Icc 0 1) ∧ (∀ t ∈ Set.Ico (0 : ℝ) 1, γ t ∉ juliaSet α) ∧
    γ 1 = z

/-- The proposition Milnor's question asks about: for some Cremer parameter `α`, the critical point
`-λ/2` of `P_α` is accessible from the complement of the Julia set. -/
def cremerCriticalPointAccessible : Prop :=
  ∃ α : ℝ, IsCremer α ∧ IsAccessible α (-(multiplier α) / 2)

end

/-! ### The quadratic polynomial and its filled Julia set -/

section

open Set Metric Filter Topology Complex

namespace Cr

/-- The quadratic polynomial. -/
private noncomputable def Q (l z : ℂ) : ℂ := z ^ 2 + l * z

/-- The filled Julia set. -/
private def K (l : ℂ) : Set ℂ := {z | ∃ R : ℝ, ∀ k : ℕ, ‖(Q l)^[k] z‖ ≤ R}

/-- Linearizability at `0`. -/
private def Lin (l : ℂ) : Prop :=
  ∃ (φ : ℂ → ℂ) (r : ℝ), 0 < r ∧ DifferentiableOn ℂ φ (ball 0 r) ∧
    φ 0 = 0 ∧ deriv φ 0 = 1 ∧ ∀ z ∈ ball (0 : ℂ) r, Q l (φ z) = φ (l * z)

/-- Every cycle inside `ball 0 r` is `{0}`. -/
private def NoSmall (l : ℂ) (r : ℝ) : Prop :=
  ∀ (z : ℂ) (m : ℕ), 0 < m → (Q l)^[m] z = z → (∀ j, ‖(Q l)^[j] z‖ < r) → z = 0

variable {l : ℂ}

/-- `0` is a fixed point. -/
private theorem Q_zero (l : ℂ) : Q l 0 = 0 := by simp [Q]

/-- `0` is fixed by all iterates. -/
private theorem iter_zero (l : ℂ) (n : ℕ) : (Q l)^[n] 0 = 0 := Function.iterate_fixed (Q_zero l) n

/-- The derivative of `Q l` at `z` is `2 z + l`. -/
private theorem hasDerivAt_Q (l z : ℂ) : HasDerivAt (Q l) (2 * z + l) z := by
  have h1 : HasDerivAt (fun x : ℂ => x ^ 2) (2 * z) z := by simpa using hasDerivAt_pow 2 z
  have h2 : HasDerivAt (fun x : ℂ => l * x) l z := by simpa using (hasDerivAt_id z).const_mul l
  exact h1.add h2

/-- The derivative of `Q l`. -/
private theorem deriv_Q (l z : ℂ) : deriv (Q l) z = 2 * z + l := (hasDerivAt_Q l z).deriv

/-- `Q l` is entire. -/
private theorem differentiable_Q (l : ℂ) : Differentiable ℂ (Q l) :=
  fun z => (hasDerivAt_Q l z).differentiableAt

/-- `Q l` is continuous. -/
private theorem continuous_Q (l : ℂ) : Continuous (Q l) := (differentiable_Q l).continuous

/-- The iterates of `Q l` are entire. -/
private theorem differentiable_iter (l : ℂ) (n : ℕ) : Differentiable ℂ (Q l)^[n] :=
  (differentiable_Q l).iterate n

/-- The iterates of `Q l` are continuous. -/
private theorem continuous_iter (l : ℂ) (n : ℕ) : Continuous (Q l)^[n] := (continuous_Q l).iterate n

/-- The two preimages: `Q l z - Q l w = (z - w) (z + w + l)`. -/
private theorem Q_sub_Q (l z w : ℂ) : Q l z - Q l w = (z - w) * (z + w + l) := by unfold Q; ring

/-- Two points have the same image if and only if they are equal or symmetric about `-l / 2`. -/
private theorem Q_eq_Q_iff {l z w : ℂ} : Q l z = Q l w ↔ z = w ∨ z = -l - w := by
  rw [← sub_eq_zero, Q_sub_Q, mul_eq_zero, sub_eq_zero]
  constructor <;> rintro (h | h)
  · exact .inl h
  · right; linear_combination h
  · exact .inl h
  · right; rw [h]; ring

/-- `Q l` is invariant under the symmetry about `-l / 2`. -/
private theorem Q_sigma (l z : ℂ) : Q l (-l - z) = Q l z := by unfold Q; ring

/-- `Q l` is a square centred at the critical point plus the critical value. -/
private theorem Q_eq_sq (l z : ℂ) : Q l z = (z - -l / 2) ^ 2 + -l ^ 2 / 4 := by unfold Q; ring

/-- Points of norm more than `2` escape with a definite factor when `‖l‖ ≤ 1`. -/
private theorem norm_Q_ge (hl : ‖l‖ ≤ 1) {z : ℂ} (_hz : 2 < ‖z‖) : (‖z‖ - 1) * ‖z‖ ≤ ‖Q l z‖ := by
  have h1 : ‖z ^ 2‖ - ‖l * z‖ ≤ ‖Q l z‖ := by
    unfold Q
    have := norm_sub_norm_le (z ^ 2) (-(l * z))
    simpa using this
  rw [norm_pow, norm_mul] at h1
  nlinarith [norm_nonneg z, mul_le_mul_of_nonneg_right hl (norm_nonneg z)]

/-- Outside the disc of radius `2` the iterates grow geometrically. -/
private theorem norm_iter_ge (hl : ‖l‖ ≤ 1) {z : ℂ} (hz : 2 < ‖z‖) (n : ℕ) :
    (‖z‖ - 1) ^ n * ‖z‖ ≤ ‖(Q l)^[n] z‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    have h1 : 1 ≤ (‖z‖ - 1) ^ n := one_le_pow₀ (by linarith)
    have h2 : ‖z‖ ≤ ‖(Q l)^[n] z‖ := le_trans (by nlinarith) ih
    have h3 := norm_Q_ge hl (lt_of_lt_of_le hz h2)
    calc (‖z‖ - 1) ^ (n + 1) * ‖z‖ = (‖z‖ - 1) * ((‖z‖ - 1) ^ n * ‖z‖) := by ring
      _ ≤ (‖(Q l)^[n] z‖ - 1) * ‖(Q l)^[n] z‖ := by
        apply mul_le_mul (by linarith) ih (by positivity) (by linarith)
      _ ≤ _ := h3

/-- Points of norm more than `2` are not in the filled Julia set. -/
private theorem not_mem_K_of_two_lt (hl : ‖l‖ ≤ 1) {z : ℂ} (hz : 2 < ‖z‖) : z ∉ K l := by
  rintro ⟨R, hR⟩
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt R (show 1 < ‖z‖ - 1 by linarith)
  have h1 := norm_iter_ge hl hz n
  have h2 := hR n
  have h3 : 0 < (‖z‖ - 1) ^ n := by apply pow_pos; linarith
  nlinarith

/-- The filled Julia set lies in the closed disc of radius `2`. -/
private theorem K_subset (hl : ‖l‖ ≤ 1) : K l ⊆ closedBall 0 2 := fun z hz => by
  rw [mem_closedBall_zero_iff]
  by_contra h
  exact not_mem_K_of_two_lt hl (not_le.1 h) hz

/-- The filled Julia set is completely invariant. -/
private theorem Q_mem_K_iff {l z : ℂ} : Q l z ∈ K l ↔ z ∈ K l := by
  constructor
  · rintro ⟨R, hR⟩
    refine ⟨max R ‖z‖, fun k => ?_⟩
    cases k with
    | zero => simp
    | succ k => rw [Function.iterate_succ_apply]; exact (hR k).trans (le_max_left _ _)
  · rintro ⟨R, hR⟩
    exact ⟨R, fun k => by rw [← Function.iterate_succ_apply]; exact hR (k + 1)⟩

/-- The filled Julia set is completely invariant under the iterates. -/
private theorem iter_mem_K_iff {l z : ℂ} (n : ℕ) : (Q l)^[n] z ∈ K l ↔ z ∈ K l := by
  induction n with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply', Q_mem_K_iff, ih]

/-- A point is in the filled Julia set if and only if its orbit stays in the closed disc of
radius `2`. -/
private theorem mem_K_iff (hl : ‖l‖ ≤ 1) {z : ℂ} : z ∈ K l ↔ ∀ k, ‖(Q l)^[k] z‖ ≤ 2 :=
  ⟨fun h k => by simpa using K_subset hl ((iter_mem_K_iff k).2 h), fun h => ⟨2, h⟩⟩

/-- `0` is in the filled Julia set. -/
private theorem zero_mem_K (l : ℂ) : (0 : ℂ) ∈ K l := ⟨0, fun k => by simp [iter_zero]⟩

/-- The filled Julia set is symmetric about `-l / 2`. -/
private theorem sigma_mem_K_iff {l z : ℂ} : -l - z ∈ K l ↔ z ∈ K l := by
  rw [← Q_mem_K_iff, Q_sigma, Q_mem_K_iff]

/-- The filled Julia set as an intersection of preimages of the closed disc of radius `2`. -/
private theorem K_eq_iInter (hl : ‖l‖ ≤ 1) : K l = ⋂ k, (Q l)^[k] ⁻¹' closedBall 0 2 := by
  ext z; simp [mem_K_iff hl]

/-- The filled Julia set is closed. -/
private theorem isClosed_K (hl : ‖l‖ ≤ 1) : IsClosed (K l) := by
  rw [K_eq_iInter hl]
  exact isClosed_iInter fun k => isClosed_closedBall.preimage (continuous_iter l k)

/-- The filled Julia set is compact. -/
private theorem isCompact_K (hl : ‖l‖ ≤ 1) : IsCompact (K l) :=
  (isCompact_closedBall (0 : ℂ) 2).of_isClosed_subset (isClosed_K hl) (K_subset hl)

/-- `Q l` is an open map. -/
private theorem isOpenMap_Q (l : ℂ) : IsOpenMap (Q l) := by
  rcases (differentiable_Q l).differentiableOn.analyticOnNhd isOpen_univ |>.is_constant_or_isOpen
    isPreconnected_univ with h | h
  · exfalso
    obtain ⟨w, hw⟩ := h
    have h0 := hw 0 trivial
    have h1 := hw 1 trivial
    have h2 := hw 2 trivial
    unfold Q at h0 h1 h2
    have : (2 : ℂ) = 0 := by linear_combination h2 - 2 * h1 + h0
    norm_num at this
  · intro s hs; exact h s (subset_univ _) hs

/-- `Q l` is surjective. -/
private theorem surjective_Q (l : ℂ) : Function.Surjective (Q l) := fun y => by
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (y + l ^ 2 / 4) (n := 2) (by norm_num)
  exact ⟨s - l / 2, by unfold Q; linear_combination hs⟩

end Cr
end

/-! ### The Böttcher parametrization and components of the interior: definitions -/

section

open Set Metric Filter Topology Complex

namespace Cr

/-- Böttcher parametrisation of `Kᶜ` by the right half plane. -/
private structure Bott (l : ℂ) (E : ℂ → ℂ) : Prop where
  diff : DifferentiableOn ℂ E {w | 0 < w.re}
  notMem : ∀ w, 0 < w.re → E w ∉ K l
  surj : ∀ z, z ∉ K l → ∃ w, 0 < w.re ∧ E w = z
  eq_iff : ∀ w w', 0 < w.re → 0 < w'.re →
    (E w = E w' ↔ ∃ n : ℤ, w - w' = 2 * Real.pi * I * n)
  conj : ∀ w, 0 < w.re → Q l (E w) = E (2 * w)
  symm : ∀ w, 0 < w.re → E (w + Real.pi * I) = -l - E w
  growth : ∃ M : ℝ, ∀ w, 0 < w.re → ‖E w - exp w‖ ≤ M

/-- The component of `x` in the interior of the filled Julia set. -/
private noncomputable abbrev Comp (l x : ℂ) : Set ℂ := connectedComponentIn (interior (K l)) x

end Cr
end

/-! ### Attracting cycles: uniqueness, and repulsion of the other cycles -/

section

open Set Metric Filter Topology Complex

namespace Cr.Att

/-- Near an attracting fixed point the iterates converge to it. -/
private theorem exists_ball_tendsto {F : ℂ → ℂ} {z a : ℂ} (hF : HasDerivAt F a z) (hz : F z = z)
    (ha : ‖a‖ < 1) :
    ∃ ε > 0, ∀ x ∈ ball z ε, Tendsto (fun n => F^[n] x) atTop (𝓝 z) := by
  obtain ⟨c, hac, hc⟩ := exists_between ha
  have hc0 : 0 ≤ c := (norm_nonneg a).trans hac.le
  have h1 : ∀ᶠ x in 𝓝 z, ‖F x - F z - (x - z) • a‖ ≤ (c - ‖a‖) * ‖x - z‖ :=
    (hasDerivAt_iff_isLittleO.1 hF).def (sub_pos.2 hac)
  obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff_ball.1 h1
  have h2 : ∀ x ∈ ball z ε, ‖F x - z‖ ≤ c * ‖x - z‖ := fun x hx => by
    have h3 := hb x hx
    rw [hz] at h3
    have h4 := norm_add_le (F x - z - (x - z) • a) ((x - z) • a)
    rw [sub_add_cancel, norm_smul] at h4
    linarith
  refine ⟨ε, hε, fun x hx => ?_⟩
  have h5 : ∀ n, ‖F^[n] x - z‖ ≤ c ^ n * ‖x - z‖ := fun n => by
    induction n with
    | zero => simp
    | succ n ih =>
      have h6 : F^[n] x ∈ ball z ε := by
        rw [mem_ball_iff_norm] at hx ⊢
        exact (ih.trans (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ hc0 hc.le))).trans_lt hx
      rw [Function.iterate_succ_apply', pow_succ', mul_assoc]
      exact (h2 _ h6).trans (mul_le_mul_of_nonneg_left ih hc0)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) h5 ?_
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hc0 hc).mul_const ‖x - z‖

/-- The data of a map `v + κ ^ 2` whose inverse branches are controlled on `ball 0 3`. -/
private structure Setup (κ ρ : ℂ → ℂ) (v : ℂ) (S : ℝ) : Prop where
  pos : 0 < S
  sq_ge : 3 + ‖v‖ ≤ S ^ 2
  diff : Differentiable ℂ κ
  inj : InjOn κ (ball 0 3)
  diff_inv : DifferentiableOn ℂ ρ (ball 0 S)
  maps_inv : MapsTo ρ (ball 0 S) (ball 0 3)
  right_inv : ∀ s ∈ ball (0 : ℂ) S, κ (ρ s) = s

/-- The points having an iterate under `f` that converges to `z` under `f^[m]`. -/
private def Basin (f : ℂ → ℂ) (m : ℕ) (z : ℂ) : Set ℂ :=
  {x | ∃ i, Tendsto (fun n => f^[m * n + i] x) atTop (𝓝 z)}

/-- The basin is backward invariant. -/
private theorem mem_basin_of_iterate {f : ℂ → ℂ} {m : ℕ} {z x : ℂ} (k : ℕ)
    (h : f^[k] x ∈ Basin f m z) : x ∈ Basin f m z := by
  obtain ⟨i, hi⟩ := h
  refine ⟨i + k, hi.congr fun n => ?_⟩
  rw [← add_assoc, Function.iterate_add_apply f (m * n + i) k]

variable {κ ρ f : ℂ → ℂ} {v : ℂ} {S : ℝ}

/-- One inverse branch: lift `g` through `f = v + κ ^ 2` with a prescribed value at `z`. -/
private theorem lift_step (H : Setup κ ρ v S) (hf : ∀ x, f x = v + κ x ^ 2) {z p : ℂ} {ε : ℝ}
    (hε : 0 < ε) {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g (ball z ε))
    (hgm : MapsTo g (ball z ε) (ball 0 3)) (hgv : ∀ x ∈ ball z ε, g x ≠ v)
    (hp : p ∈ ball (0 : ℂ) 3) (hpg : f p = g z) :
    ∃ G : ℂ → ℂ, DifferentiableOn ℂ G (ball z ε) ∧ MapsTo G (ball z ε) (ball 0 3) ∧
      (∀ x ∈ ball z ε, f (G x) = g x) ∧ G z = p := by
  have hz : z ∈ ball z ε := mem_ball_self hε
  have h0 : ∀ x ∈ ball z ε, g x - v ≠ 0 := fun x hx => sub_ne_zero.2 (hgv x hx)
  obtain ⟨L, hL, -, hLe⟩ := MathlibExt.Analysis.Complex.exists_log_of_ne_zero_on_ball z ε
    (fun x => g x - v) (hg.sub_const v) h0 (Complex.log (g z - v)) (exp_log (h0 z hz)) hz
  have hsq : ∀ x ∈ ball z ε, exp (L x / 2) ^ 2 = g x - v := fun x hx => by
    rw [← exp_nat_mul, ← hLe x hx]
    congr 1
    push_cast
    ring
  have hsd : DifferentiableOn ℂ (fun x => exp (L x / 2)) (ball z ε) := (hL.div_const 2).cexp
  have hsz : exp (L z / 2) = κ p ∨ exp (L z / 2) = -κ p := by
    apply sq_eq_sq_iff_eq_or_eq_neg.1
    rw [hsq z hz, ← hpg, hf]
    ring
  obtain ⟨s, hs, hs2, hs1⟩ : ∃ s : ℂ → ℂ, DifferentiableOn ℂ s (ball z ε) ∧
      (∀ x ∈ ball z ε, s x ^ 2 = g x - v) ∧ s z = κ p := by
    rcases hsz with h | h
    · exact ⟨_, hsd, hsq, h⟩
    · refine ⟨fun x => -exp (L x / 2), hsd.neg, fun x hx => ?_, ?_⟩
      · rw [neg_sq, hsq x hx]
      · simp only [h, neg_neg]
  have hsS : MapsTo s (ball z ε) (ball 0 S) := fun x hx => by
    have h1 : ‖g x‖ < 3 := mem_ball_zero_iff.1 (hgm hx)
    have h2 : ‖s x‖ ^ 2 < S ^ 2 := by
      rw [← norm_pow, hs2 x hx]
      linarith [norm_sub_le (g x) v, H.sq_ge]
    exact mem_ball_zero_iff.2 (lt_of_pow_lt_pow_left₀ 2 H.pos.le h2)
  refine ⟨fun x => ρ (s x), H.diff_inv.comp hs hsS, fun x hx => H.maps_inv (hsS hx),
    fun x hx => ?_, ?_⟩
  · rw [hf, H.right_inv _ (hsS hx), hs2 x hx]
    ring
  · exact H.inj (H.maps_inv (hsS hz)) hp ((H.right_inv _ (hsS hz)).trans hs1)

/-- If `v` is not in the basin of the cycle of `z`, all inverse branches exist on a disc. -/
private theorem exists_branch (H : Setup κ ρ v S) (hf : ∀ x, f x = v + κ x ^ 2) {z : ℂ} {m : ℕ}
    (hz : f^[m + 1] z = z) (hzb : ∀ j, f^[j] z ∈ ball (0 : ℂ) 3) {ε : ℝ} (hε : 0 < ε)
    (hε3 : ball z ε ⊆ ball 0 3) (hεB : ball z ε ⊆ Basin f (m + 1) z)
    (hv : v ∉ Basin f (m + 1) z) (k : ℕ) :
    ∃ g : ℂ → ℂ, DifferentiableOn ℂ g (ball z ε) ∧ MapsTo g (ball z ε) (ball 0 3) ∧
      (∀ x ∈ ball z ε, f^[k] (g x) = x) ∧ g z = f^[m * k] z := by
  induction k with
  | zero => exact ⟨id, differentiableOn_id, hε3, fun _ _ => rfl, rfl⟩
  | succ k ih =>
    obtain ⟨g, hg, hgm, hgk, hgz⟩ := ih
    have hgv : ∀ x ∈ ball z ε, g x ≠ v := fun x hx h =>
      hv (h ▸ mem_basin_of_iterate k (by rw [hgk x hx]; exact hεB hx))
    have hp : f (f^[m * (k + 1)] z) = g z := by
      rw [hgz, ← Function.iterate_succ_apply' f, show (m * (k + 1)).succ = m * k + (m + 1) by
        rw [Nat.succ_eq_add_one]; ring, Function.iterate_add_apply, hz]
    obtain ⟨G, hG, hGm, hGf, hGz⟩ := lift_step H hf hε hg hgm hgv (hzb _) hp
    refine ⟨G, hG, hGm, fun x hx => ?_, hGz⟩
    rw [Function.iterate_succ_apply, hGf x hx, hgk x hx]

/-- The critical value lies in the basin of every attracting cycle in `ball 0 3`. -/
private theorem critical_mem_basin (H : Setup κ ρ v S) (hf : ∀ x, f x = v + κ x ^ 2) {z : ℂ} {m : ℕ}
    (hm : 0 < m) (hz : f^[m] z = z) (hzb : ∀ j, f^[j] z ∈ ball (0 : ℂ) 3)
    (hd : ‖deriv f^[m] z‖ < 1) : v ∈ Basin f m z := by
  by_contra hv
  have hfd : Differentiable ℂ f := by
    rw [funext hf]
    exact (H.diff.pow 2).const_add v
  have hF : HasDerivAt f^[m] (deriv f^[m] z) z := (hfd.iterate m z).hasDerivAt
  set a := deriv f^[m] z
  obtain ⟨δ, hδ, hδB⟩ := exists_ball_tendsto hF hz hd
  obtain ⟨η, hη, hη3⟩ := Metric.isOpen_iff.1 isOpen_ball z (hzb 0)
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  have hε : 0 < min δ η := lt_min hδ hη
  have hB : ball z (min δ η) ⊆ Basin f (m + 1) z := fun x hx => ⟨0, by
    simpa only [add_zero, Function.iterate_mul] using
      hδB x (ball_subset_ball (min_le_left _ _) hx)⟩
  have h1 : ∀ j : ℕ, 1 ≤ ‖a‖ ^ j * (6 / min δ η) := fun j => by
    obtain ⟨g, hg, hgm, hgk, hgz⟩ := exists_branch H hf hz hzb hε
      ((ball_subset_ball (min_le_right _ _)).trans hη3) hB hv ((m + 1) * j)
    have hgz' : g z = z := by
      rw [hgz, mul_left_comm, Function.iterate_mul]
      exact Function.iterate_fixed hz _
    have h2 : ‖deriv g z‖ ≤ 6 / min δ η := by
      refine norm_deriv_le_div_of_mapsTo_ball hg (fun x hx => ?_) hε
      have h3 := mem_ball_zero_iff.1 (hgm hx)
      have h4 := mem_ball_zero_iff.1 (hgm (mem_ball_self hε))
      rw [mem_closedBall_iff_norm]
      linarith [norm_sub_le (g x) (g z)]
    have h5 : HasDerivAt g (deriv g z) z :=
      (hg.differentiableAt (ball_mem_nhds z hε)).hasDerivAt
    have h6 : HasDerivAt f^[(m + 1) * j] (a ^ j) (g z) := by
      rw [hgz', Function.iterate_mul]
      exact HasDerivAt.iterate z hF hz j
    have h7 : (fun x => f^[(m + 1) * j] (g x)) =ᶠ[𝓝 z] id :=
      Filter.eventually_of_mem (ball_mem_nhds z hε) hgk
    have h8 : a ^ j * deriv g z = 1 :=
      ((h6.comp z h5).congr_of_eventuallyEq h7.symm).unique (hasDerivAt_id z)
    calc (1 : ℝ) = ‖a‖ ^ j * ‖deriv g z‖ := by rw [← norm_pow, ← norm_mul, h8, norm_one]
      _ ≤ _ := mul_le_mul_of_nonneg_left h2 (by positivity)
  have h9 : Tendsto (fun j : ℕ => ‖a‖ ^ j * (6 / min δ η)) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg a) hd).mul_const
      (6 / min δ η)
  exact absurd (ge_of_tendsto' h9 h1) (by norm_num)

/-- A map `v + κ ^ 2` has at most one attracting cycle in `ball 0 3`. -/
private theorem orbit_eq (H : Setup κ ρ v S) (hf : ∀ x, f x = v + κ x ^ 2) {z w : ℂ} {m n : ℕ}
    (hm : 0 < m) (hn : 0 < n) (hz : f^[m] z = z) (hw : f^[n] w = w)
    (hzb : ∀ j, f^[j] z ∈ ball (0 : ℂ) 3) (hwb : ∀ j, f^[j] w ∈ ball (0 : ℂ) 3)
    (hzd : ‖deriv f^[m] z‖ < 1) (hwd : ‖deriv f^[n] w‖ < 1) : ∃ j, f^[j] z = w := by
  obtain ⟨i, hi⟩ := critical_mem_basin H hf hm hz hzb hzd
  obtain ⟨j, hj⟩ := critical_mem_basin H hf hn hw hwb hwd
  have hc : Continuous f := by
    rw [funext hf]
    exact (H.diff.continuous.pow 2).const_add v
  have h1 : Tendsto (fun N => f^[j + (m * (n * N) + i)] v) atTop (𝓝 (f^[j] z)) := by
    simp only [Function.iterate_add_apply f j]
    exact ((hc.iterate j).tendsto z).comp
      (hi.comp (tendsto_id.const_mul_atTop' hn))
  have h2 : Tendsto (fun N => f^[i + (n * (m * N) + j)] v) atTop (𝓝 (f^[i] w)) := by
    simp only [Function.iterate_add_apply f i]
    exact ((hc.iterate i).tendsto w).comp
      (hj.comp (tendsto_id.const_mul_atTop' hm))
  have h3 : f^[j] z = f^[i] w := by
    refine tendsto_nhds_unique h1 (h2.congr fun N => ?_)
    rw [show i + (n * (m * N) + j) = j + (m * (n * N) + i) by ring]
  refine ⟨(n * i - i) + j, ?_⟩
  rw [Function.iterate_add_apply, h3, ← Function.iterate_add_apply,
    Nat.sub_add_cancel (Nat.le_mul_of_pos_left i hn), Function.iterate_mul]
  exact Function.iterate_fixed hw i

/-! ### The quadratic itself -/

/-- Far away `Q l` increases the norm. -/
private theorem norm_lt_norm_Q {l x : ℂ} (hx : ‖l‖ + 1 < ‖x‖) : ‖x‖ < ‖Q l x‖ := by
  have h1 : ‖Q l x‖ = ‖x + l‖ * ‖x‖ := by
    rw [← norm_mul]
    congr 1
    unfold Q
    ring
  have h2 : ‖x‖ - ‖l‖ ≤ ‖x + l‖ := by simpa using norm_sub_norm_le x (-l)
  rw [h1]
  exact lt_mul_of_one_lt_left (by linarith [norm_nonneg l]) (by linarith)

/-- Periodic points of `Q l` have norm at most `‖l‖ + 1`. -/
private theorem norm_le_of_periodic {l z : ℂ} {m : ℕ} (hm : 0 < m) (hz : (Q l)^[m] z = z) :
    ‖z‖ ≤ ‖l‖ + 1 := by
  by_contra! h
  have h1 : ∀ n, ‖z‖ ≤ ‖(Q l)^[n] z‖ ∧ (0 < n → ‖z‖ < ‖(Q l)^[n] z‖) := fun n => by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      have h2 := ih.1.trans_lt (norm_lt_norm_Q (h.trans_le ih.1))
      exact ⟨h2.le, fun _ => h2⟩
  have h3 := (h1 m).2 hm
  rw [hz] at h3
  exact h3.false

/-- The orbit of a periodic point of `Q l` stays in the closed ball of radius `‖l‖ + 1`. -/
private theorem norm_iter_le_of_periodic {l z : ℂ} {m : ℕ} (hm : 0 < m) (hz : (Q l)^[m] z = z)
    (j : ℕ) :
    ‖(Q l)^[j] z‖ ≤ ‖l‖ + 1 := by
  apply norm_le_of_periodic hm
  rw [← Function.iterate_add_apply, add_comm, Function.iterate_add_apply, hz]

/-- `Q l` is the square of an affine map plus the critical value. -/
private theorem Q_eq (l x : ℂ) : Q l x = -l ^ 2 / 4 + (x + l / 2) ^ 2 := by unfold Q; ring

/-- The norm of the critical value. -/
private theorem norm_v (l : ℂ) : ‖-l ^ 2 / 4‖ = ‖l‖ ^ 2 / 4 := by
  rw [norm_div, norm_neg, norm_pow]
  norm_num

/-- `Q l` itself is an admissible map when `‖l‖ ≤ 11 / 10`. -/
private theorem setup_Q {l : ℂ} (hl : ‖l‖ ≤ 11 / 10) :
    Setup (fun x => x + l / 2) (fun s => s - l / 2) (-l ^ 2 / 4) (19 / 10) where
  pos := by norm_num
  sq_ge := by
    rw [norm_v]
    nlinarith [norm_nonneg l]
  diff := differentiable_id.add_const _
  inj := fun _ _ _ _ h => add_right_cancel h
  diff_inv := (differentiable_id.sub_const _).differentiableOn
  maps_inv := fun s hs => by
    rw [mem_ball_zero_iff] at hs ⊢
    have h1 : ‖l / 2‖ = ‖l‖ / 2 := by rw [norm_div]; norm_num
    linarith [norm_sub_le s (l / 2)]
  right_inv := fun s _ => sub_add_cancel s _

/-- A quadratic has at most one attracting cycle. -/
private theorem attracting_unique {l : ℂ} (hl : ‖l‖ ≤ 11 / 10) {z w : ℂ} {m n : ℕ} (hm : 0 < m)
    (hn : 0 < n) (hz : (Q l)^[m] z = z) (hw : (Q l)^[n] w = w) (hzd : ‖deriv (Q l)^[m] z‖ < 1)
    (hwd : ‖deriv (Q l)^[n] w‖ < 1) : ∃ j, (Q l)^[j] z = w :=
  orbit_eq (setup_Q hl) (Q_eq l) hm hn hz hw
    (fun j => mem_ball_zero_iff.2 (by linarith [norm_iter_le_of_periodic hm hz j]))
    (fun j => mem_ball_zero_iff.2 (by linarith [norm_iter_le_of_periodic hn hw j])) hzd hwd

/-! ### The perturbation -/

/-- A polynomial vanishing on a finite set with derivative `-1` there. -/
private theorem exists_poly (N : Finset ℂ) :
    ∃ h : Polynomial ℂ, ∀ p ∈ N, h.eval p = 0 ∧ h.derivative.eval p = -1 := by
  classical
  let L : ℂ → Polynomial ℂ := fun p => Lagrange.basis N id p
  have h1 : ∀ p ∈ N, (L p).eval p = 1 := fun p hp =>
    Lagrange.eval_basis_self (v := id) (injOn_id _) hp
  have h0 : ∀ p, ∀ q ∈ N, p ≠ q → (L p).eval q = 0 := fun p q hq hpq =>
    Lagrange.eval_basis_of_ne (v := id) hpq hq
  refine ⟨-∑ p ∈ N, (Polynomial.X - Polynomial.C p) * L p ^ 2, fun q hq => ⟨?_, ?_⟩⟩
  · rw [Polynomial.eval_neg, Polynomial.eval_finsetSum, neg_eq_zero]
    refine Finset.sum_eq_zero fun p _ => ?_
    by_cases hpq : p = q
    · simp [hpq]
    · simp [h0 p q hq hpq]
  · rw [Polynomial.derivative_neg, Polynomial.eval_neg, Polynomial.derivative_sum,
      Polynomial.eval_finsetSum, Finset.sum_eq_single_of_mem q hq]
    · simp [h1 q hq]
    · intro p _ hpq
      simp [h0 p q hq hpq, Polynomial.derivative_pow]

/-- A small perturbation of a translation covers a disc: solve `x + a + g x = s` in `ball 0 3`. -/
private theorem exists_preimage {g : ℂ → ℂ} {a s : ℂ} (ha : ‖a‖ ≤ 1 / 2) (hs : ‖s‖ < 19 / 10)
    (hg : ∀ x ∈ ball (0 : ℂ) 3, ‖g x‖ ≤ 1 / 10)
    (hgl : ∀ x ∈ ball (0 : ℂ) 3, ∀ y ∈ ball (0 : ℂ) 3, ‖g x - g y‖ ≤ 1 / 2 * ‖x - y‖) :
    ∃ x ∈ ball (0 : ℂ) 3, x + a + g x = s := by
  have hsub : closedBall (0 : ℂ) (5 / 2) ⊆ ball 0 3 := closedBall_subset_ball (by norm_num)
  have hmap : MapsTo (fun x => s - a - g x) (closedBall (0 : ℂ) (5 / 2))
      (closedBall 0 (5 / 2)) := fun x hx => by
    rw [mem_closedBall_zero_iff]
    linarith [norm_sub_le (s - a) (g x), norm_sub_le s a, hg x (hsub hx)]
  have hcon : ContractingWith (1 / 2) (hmap.restrict _ _ _) := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
    rw [Subtype.dist_eq, Subtype.dist_eq, MapsTo.val_restrict_apply, MapsTo.val_restrict_apply,
      dist_eq_norm, dist_comm, dist_eq_norm]
    have h1 := hgl y (hsub y.2) x (hsub x.2)
    rw [show s - a - g x - (s - a - g y) = g y - g x by ring]
    simpa using h1
  obtain ⟨x, hx, hfx, -⟩ := hcon.exists_fixedPoint' isClosed_closedBall.isComplete hmap
    (mem_closedBall_self (by norm_num)) (edist_ne_top _ _)
  refine ⟨x, hsub hx, ?_⟩
  have h2 : s - a - g x = x := hfx
  linear_combination -h2

/-- The perturbed map is admissible. -/
private theorem setup_pert {l : ℂ} (hl : ‖l‖ = 1) {g : ℂ → ℂ} (hgd : Differentiable ℂ g)
    (hg : ∀ x ∈ ball (0 : ℂ) 3, ‖g x‖ ≤ 1 / 10)
    (hgl : ∀ x ∈ ball (0 : ℂ) 3, ∀ y ∈ ball (0 : ℂ) 3, ‖g x - g y‖ ≤ 1 / 2 * ‖x - y‖) :
    ∃ ρ : ℂ → ℂ, Setup (fun x => x + l / 2 + g x) ρ (-l ^ 2 / 4) (19 / 10) := by
  set κ : ℂ → ℂ := fun x => x + l / 2 + g x with hκ
  have hκd : Differentiable ℂ κ := (differentiable_id.add_const _).add hgd
  have hinj : InjOn κ (ball 0 3) := fun x hx y hy h => by
    have h1 : x - y = -(g x - g y) := by
      simp only [hκ] at h
      linear_combination h
    have h2 := hgl x hx y hy
    have h3 : ‖x - y‖ = ‖g x - g y‖ := by rw [h1, norm_neg]
    exact sub_eq_zero.1 (norm_le_zero_iff.1 (by linarith))
  have ha : ‖l / 2‖ ≤ 1 / 2 := by rw [norm_div, hl]; norm_num
  have hsurj : ∀ s ∈ ball (0 : ℂ) (19 / 10), s ∈ κ '' ball 0 3 := fun s hs =>
    exists_preimage ha (mem_ball_zero_iff.1 hs) hg hgl
  refine ⟨Function.invFunOn κ (ball 0 3), by norm_num, ?_, hκd, hinj, fun s hs => ?_,
    fun s hs => Function.invFunOn_mem (hsurj s hs), fun s hs => Function.invFunOn_eq (hsurj s hs)⟩
  · rw [norm_v, hl]
    norm_num
  · obtain ⟨x, hx, rfl⟩ := hsurj s hs
    exact (Complex.hasDerivAt_invFunOn isOpen_ball hκd.differentiableOn hinj
      hx).differentiableAt.differentiableWithinAt

/-- The chain rule along an orbit on which `F` agrees with `Q l` and has scaled derivatives. -/
private theorem hasDerivAt_iterate_scaled {F : ℂ → ℂ} {l z t : ℂ}
    (hF : ∀ j, F ((Q l)^[j] z) = Q l ((Q l)^[j] z))
    (hF' : ∀ j, HasDerivAt F ((2 * (Q l)^[j] z + l) * t) ((Q l)^[j] z)) (n : ℕ) :
    F^[n] z = (Q l)^[n] z ∧ HasDerivAt F^[n] (deriv (Q l)^[n] z * t ^ n) z := by
  induction n with
  | zero => simpa using hasDerivAt_id z
  | succ n ih =>
    have h1 : F^[n + 1] z = (Q l)^[n + 1] z := by
      rw [Function.iterate_succ_apply', ih.1, hF, Function.iterate_succ_apply']
    have h2 : deriv (Q l)^[n + 1] z = (2 * (Q l)^[n] z + l) * deriv (Q l)^[n] z := by
      rw [Function.iterate_succ']
      exact ((hasDerivAt_Q l _).comp z (differentiable_iter l n z).hasDerivAt).deriv
    refine ⟨h1, ?_⟩
    rw [Function.iterate_succ', h2]
    have h3 := hF' n
    rw [← ih.1] at h3
    have h4 := h3.comp z ih.2
    rw [ih.1] at h4
    convert h4 using 1
    ring

/-- A perturbation vanishing on `N` with derivative `-τ` there, small on `ball 0 3`. -/
private theorem exists_pert (N : Finset ℂ) :
    ∃ (g : ℂ → ℂ) (τ : ℝ), 0 < τ ∧ τ < 1 ∧ Differentiable ℂ g ∧
      (∀ x ∈ ball (0 : ℂ) 3, ‖g x‖ ≤ 1 / 10) ∧
      (∀ x ∈ ball (0 : ℂ) 3, ∀ y ∈ ball (0 : ℂ) 3, ‖g x - g y‖ ≤ 1 / 2 * ‖x - y‖) ∧
      ∀ p ∈ N, g p = 0 ∧ HasDerivAt g (-τ) p := by
  obtain ⟨h, hh⟩ := exists_poly N
  obtain ⟨M₀, hM₀⟩ := (isCompact_closedBall (0 : ℂ) 3).exists_bound_of_continuousOn
    h.continuous.continuousOn
  obtain ⟨M₁, hM₁⟩ := (isCompact_closedBall (0 : ℂ) 3).exists_bound_of_continuousOn
    h.derivative.continuous.continuousOn
  set M := max 1 (max M₀ M₁) with hM
  have hMpos : 0 < M := lt_max_of_lt_left one_pos
  have hM0 : M₀ ≤ M := (le_max_left _ _).trans (le_max_right _ _)
  have hM1 : M₁ ≤ M := (le_max_right _ _).trans (le_max_right _ _)
  set τ : ℝ := 1 / (10 * M) with hτ
  have hτ0 : 0 < τ := by positivity
  have hτM : τ * M = 1 / 10 := by rw [hτ]; field_simp
  have hτ1 : τ < 1 := by
    have : τ * 1 ≤ τ * M := mul_le_mul_of_nonneg_left (le_max_left _ _) hτ0.le
    linarith
  have hnτ : ‖(τ : ℂ)‖ = τ := by rw [Complex.norm_real, Real.norm_of_nonneg hτ0.le]
  have hd : ∀ x, HasDerivAt (fun x => (τ : ℂ) * h.eval x) (τ * h.derivative.eval x) x :=
    fun x => (h.hasDerivAt x).const_mul _
  have hb : ∀ {u b : ℝ}, u ≤ b → b ≤ M → τ * u ≤ 1 / 10 := fun h1 h2 =>
    (mul_le_mul_of_nonneg_left (h1.trans h2) hτ0.le).trans hτM.le
  refine ⟨fun x => τ * h.eval x, τ, hτ0, hτ1, fun x => (hd x).differentiableAt, fun x hx => ?_,
    fun x hx y hy => ?_, fun p hp => ⟨by simp only [(hh p hp).1, mul_zero], ?_⟩⟩
  · rw [norm_mul, hnτ]
    exact hb (hM₀ x (ball_subset_closedBall hx)) hM0
  · have h1 := (convex_ball (0 : ℂ) 3).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun u _ => (hd u).hasDerivWithinAt) (C := 1 / 10) (fun u hu => by
        rw [norm_mul, hnτ]
        exact hb (hM₁ u (ball_subset_closedBall hu)) hM1) hy hx
    linarith [norm_nonneg (x - y)]
  · have h2 := hd p
    rwa [(hh p hp).2, mul_neg_one] at h2

/-- If `0` is neutral, every other cycle is repelling. -/
private theorem repelling_of_ne_zero {l : ℂ} (hl : ‖l‖ = 1) {z : ℂ} {m : ℕ} (hm : 0 < m)
    (hz : (Q l)^[m] z = z) (hz0 : z ≠ 0) : 1 < ‖deriv (Q l)^[m] z‖ := by
  classical
  by_contra! hd
  set N : Finset ℂ := insert 0 ((Finset.range m).image fun j => (Q l)^[j] z)
  have hzN : ∀ j, (Q l)^[j] z ∈ N := fun j => by
    have h1 : (Q l)^[j % m] z = (Q l)^[j] z := Function.IsPeriodicPt.iterate_mod_apply hz j
    rw [← h1]
    exact Finset.mem_insert_of_mem
      (Finset.mem_image_of_mem _ (Finset.mem_range.2 (Nat.mod_lt j hm)))
  have h0N : ∀ j, (Q l)^[j] 0 ∈ N := fun j => by
    rw [iter_zero]
    exact Finset.mem_insert_self _ _
  obtain ⟨g, τ, hτ0, hτ1, hgd, hg, hgl, hgN⟩ := exists_pert N
  obtain ⟨ρ, H⟩ := setup_pert hl hgd hg hgl
  set F : ℂ → ℂ := fun x => -l ^ 2 / 4 + (x + l / 2 + g x) ^ 2 with hF
  have hFN : ∀ p ∈ N, F p = Q l p := fun p hp => by
    rw [Q_eq, hF]
    simp only [(hgN p hp).1, add_zero]
  have hFN' : ∀ p ∈ N, HasDerivAt F ((2 * p + l) * (1 - τ : ℝ)) p := fun p hp => by
    have h1 : HasDerivAt (fun x => x + l / 2 + g x) (1 + -τ) p :=
      ((hasDerivAt_id p).add_const (l / 2)).add (hgN p hp).2
    refine ((h1.fun_pow 2).const_add (-l ^ 2 / 4)).congr_deriv ?_
    rw [(hgN p hp).1]
    push_cast
    ring
  have hτn : ‖((1 - τ : ℝ) : ℂ)‖ = 1 - τ := by
    rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  have hz' := hasDerivAt_iterate_scaled (fun j => hFN _ (hzN j)) (fun j => hFN' _ (hzN j))
  have h0' := hasDerivAt_iterate_scaled (fun j => hFN _ (h0N j)) (fun j => hFN' _ (h0N j))
  have hle2 : ∀ {y : ℂ}, ‖y‖ ≤ ‖l‖ + 1 → y ∈ ball (0 : ℂ) 3 := fun h =>
    mem_ball_zero_iff.2 (by linarith)
  obtain ⟨j, hj⟩ := orbit_eq H (f := F) (fun _ => rfl) hm one_pos (z := z) (w := 0)
    ((hz' m).1.trans hz) ((h0' 1).1.trans (iter_zero l 1))
    (fun j => by rw [(hz' j).1]; exact hle2 (norm_iter_le_of_periodic hm hz j))
    (fun j => by rw [(h0' j).1, iter_zero]; exact mem_ball_self (by norm_num))
    (by
      rw [(hz' m).2.deriv, norm_mul, norm_pow, hτn]
      exact (mul_le_of_le_one_left (by positivity) hd).trans_lt
        (pow_lt_one₀ (by linarith) (by linarith) hm.ne'))
    (by
      rw [(h0' 1).2.deriv, norm_mul, norm_pow, hτn, Function.iterate_one, deriv_Q, mul_zero,
        zero_add, hl, one_mul, pow_one]
      linarith)
  rw [(hz' j).1] at hj
  apply hz0
  have h2 : (Q l)^[m * j] z = z := by
    rw [Function.iterate_mul]
    exact Function.iterate_fixed hz j
  rw [← h2, ← Nat.sub_add_cancel (Nat.le_mul_of_pos_left j hm), Function.iterate_add_apply, hj,
    iter_zero]

end Cr.Att
end

/-! ### Iterates as polynomials in the multiplier and the variable -/

section

open Set Metric Filter Topology Complex

namespace Cr.Mul

open Polynomial Finset

/-- The iterate `(Q x)^[q]` as a polynomial. -/
private noncomputable def F {R : Type*} [CommRing R] (x : R) : ℕ → R[X]
  | 0 => X
  | q + 1 => F x q ^ 2 + C x * F x q

/-- Recursion for `F`. -/
private theorem F_succ {R : Type*} [CommRing R] (x : R) (q : ℕ) :
    F x (q + 1) = F x q ^ 2 + C x * F x q := rfl

/-- `F` commutes with ring homomorphisms. -/
private theorem F_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (x : R) (q : ℕ) :
    (F x q).map f = F (f x) q := by
  induction q with
  | zero => simp [F]
  | succ q ih => simp [F_succ, ih]

/-- Evaluation of `F` is the iterate. -/
private theorem F_eval (x z : ℂ) (q : ℕ) : (F x q).eval z = (Q x)^[q] z := by
  induction q with
  | zero => simp [F]
  | succ q ih => rw [Function.iterate_succ_apply', F_succ, ← ih]; simp [Q]

/-- The derivative of the iterate is the value of the derivative polynomial. -/
private theorem F_deriv (x z : ℂ) (q : ℕ) : deriv (Q x)^[q] z = (derivative (F x q)).eval z := by
  rw [← Polynomial.deriv]
  congr 1
  funext w
  exact (F_eval x w q).symm

/-- The constant coefficient of `F x q` is zero. -/
private theorem F_coeff_zero {R : Type*} [CommRing R] (x : R) (q : ℕ) : (F x q).coeff 0 = 0 := by
  induction q with
  | zero => simp [F]
  | succ q ih => rw [F_succ, coeff_add, sq, mul_coeff_zero, coeff_C_mul, ih]; simp

/-- The linear coefficient of `F x q` is `x ^ q`. -/
private theorem F_coeff_one {R : Type*} [CommRing R] (x : R) (q : ℕ) : (F x q).coeff 1 = x ^ q := by
  induction q with
  | zero => simp [F]
  | succ q ih =>
    rw [F_succ, coeff_add, sq, coeff_C_mul, ih, mul_coeff_one, F_coeff_zero]
    ring

/-- `F x q` is monic of degree `2 ^ q`. -/
private theorem F_monic (x : ℂ) (q : ℕ) : (F x q).Monic ∧ (F x q).natDegree = 2 ^ q := by
  induction q with
  | zero => simp [F, monic_X]
  | succ q ih =>
    obtain ⟨hm, hd⟩ := ih
    have h1 : (F x q ^ 2).Monic := hm.pow 2
    have h2 : (F x q ^ 2).natDegree = 2 ^ (q + 1) := by rw [hm.natDegree_pow, hd]; ring
    have h3 : (C x * F x q).natDegree < (F x q ^ 2).natDegree := by
      refine (natDegree_C_mul_le _ _).trans_lt ?_
      rw [h2, hd]
      exact Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self q)
    have h4 : (C x * F x q).degree < (F x q ^ 2).degree := degree_lt_degree h3
    exact ⟨h1.add_of_left h4, by rw [F_succ, natDegree_add_eq_left_of_natDegree_lt h3, h2]⟩

/-- The polynomial `(F x q - X) / X`. -/
private theorem exists_E (x : ℂ) {q : ℕ} (hq : 0 < q) : ∃ E : ℂ[X], E.Monic ∧ F x q - X = X * E ∧
    E.natDegree ≤ 2 ^ q ∧ E.eval 0 = x ^ q - 1 := by
  obtain ⟨hm, hd⟩ := F_monic x q
  have h1 : (X : ℂ[X]) ∣ F x q - X := by rw [X_dvd_iff]; simp [F_coeff_zero]
  obtain ⟨E, hE⟩ := h1
  have h2 : (X : ℂ[X]).natDegree < (F x q).natDegree := by
    rw [hd, natDegree_X]
    exact Nat.one_lt_two_pow hq.ne'
  have h3 : (F x q - X).Monic := hm.sub_of_left (degree_lt_degree h2)
  have h4 : (F x q - X).natDegree = 2 ^ q := by
    rw [natDegree_sub_eq_left_of_natDegree_lt h2, hd]
  have h5 : E.Monic := monic_X.of_mul_monic_left (hE ▸ h3)
  refine ⟨E, h5, hE, ?_, ?_⟩
  · rw [← h4, hE, monic_X.natDegree_mul h5]; omega
  · rw [← coeff_zero_eq_eval_zero, ← coeff_X_mul, ← hE]
    simp [F_coeff_one]

/-- Evaluated form of `exists_E`. -/
private theorem E_eval {x : ℂ} {q : ℕ} {E : ℂ[X]} (hE : F x q - X = X * E) (z : ℂ) :
    (Q x)^[q] z - z = z * E.eval z := by
  have := congrArg (eval z) hE
  simpa [F_eval] using this

/-- The coefficients are dominated by those of the iterate with `x = 1`. -/
private theorem F_coeff_le {x : ℂ} (hx : ‖x‖ ≤ 1) (q j : ℕ) :
    ‖(F x q).coeff j‖ ≤ (F (1 : ℝ) q).coeff j := by
  induction q generalizing j with
  | zero => simp only [F, coeff_X]; split_ifs <;> simp
  | succ q ih =>
    rw [F_succ, F_succ, coeff_add, coeff_add, coeff_C_mul, coeff_C_mul, sq, sq, coeff_mul,
      coeff_mul]
    refine (norm_add_le _ _).trans (add_le_add ((norm_sum_le _ _).trans ?_) ?_)
    · refine sum_le_sum fun p _ => ?_
      rw [norm_mul]
      exact mul_le_mul (ih _) (ih _) (norm_nonneg _) ((norm_nonneg _).trans (ih _))
    · rw [norm_mul]
      exact mul_le_mul hx (ih _) (norm_nonneg _) zero_le_one

/-- The iterate with `x = 1` at a small nonnegative real. -/
private theorem F_one_eval {ρ : ℝ} (h0 : 0 ≤ ρ) (q : ℕ) (h : 2 ^ q * ρ ≤ 1) :
    0 ≤ (F (1 : ℝ) q).eval ρ ∧ (F (1 : ℝ) q).eval ρ ≤ 2 ^ q * ρ := by
  induction q with
  | zero => simp [F, h0]
  | succ q ih =>
    have h1 : 2 ^ q * ρ ≤ 1 := le_trans (by
      rw [pow_succ]; nlinarith [mul_nonneg (pow_nonneg (zero_le_two (α := ℝ)) q) h0]) h
    obtain ⟨h2, h3⟩ := ih h1
    have h4 : (F (1 : ℝ) (q + 1)).eval ρ = (F (1 : ℝ) q).eval ρ ^ 2 + (F (1 : ℝ) q).eval ρ := by
      simp [F_succ]
    rw [h4]
    refine ⟨by positivity, ?_⟩
    have h5 : (2 : ℝ) ^ (q + 1) * ρ = 2 * (2 ^ q * ρ) := by ring
    rw [h5]
    nlinarith

/-- The weighted coefficient sum is at most one. -/
private theorem F_sum_le {x : ℂ} (hx : ‖x‖ ≤ 1) (q : ℕ) (N : ℕ) :
    ∑ j ∈ range N, ‖(F x q).coeff j‖ * (1 / 2 ^ q : ℝ) ^ j ≤ 1 := by
  set M := max N ((F (1 : ℝ) q).natDegree + 1)
  have hρ : (0 : ℝ) ≤ 1 / 2 ^ q := by positivity
  have h1 := F_one_eval hρ q (by field_simp; exact le_rfl)
  have h2 : (2 : ℝ) ^ q * (1 / 2 ^ q) = 1 := by field_simp
  rw [h2, eval_eq_sum_range' (n := M) (by omega)] at h1
  refine le_trans ?_ h1.2
  calc _ ≤ ∑ j ∈ range M, ‖(F x q).coeff j‖ * (1 / 2 ^ q : ℝ) ^ j :=
        sum_le_sum_of_subset_of_nonneg (range_mono (le_max_left _ _))
          fun _ _ _ => by positivity
    _ ≤ _ := sum_le_sum fun j _ =>
        mul_le_mul_of_nonneg_right (F_coeff_le hx q j) (by positivity)

/-- An explicit bound for each coefficient of `F x q` when `‖x‖ ≤ 1`. -/
private theorem F_coeff_bound {x : ℂ} (hx : ‖x‖ ≤ 1) (q j : ℕ) : ‖(F x q).coeff j‖ ≤ 2 ^ (q * j) :=
    by
  have h1 := F_sum_le hx q (j + 1)
  have h2 : ‖(F x q).coeff j‖ * (1 / 2 ^ q : ℝ) ^ j ≤ 1 :=
    (single_le_sum (f := fun j => ‖(F x q).coeff j‖ * (1 / 2 ^ q : ℝ) ^ j)
      (fun _ _ => by positivity) (self_mem_range_succ j)).trans h1
  rw [one_div, inv_pow, ← pow_mul, ← div_eq_mul_inv, div_le_one (by positivity)] at h2
  exact h2

/-- Tail bound: a polynomial vanishing to order `m` with weighted coefficient sum at most one. -/
private theorem tail_bound {p : ℂ[X]} {m : ℕ} {ρ : ℝ} (hρ : 0 < ρ) (h0 : ∀ j < m, p.coeff j = 0)
    (h1 : ∑ j ∈ range (p.natDegree + 1), ‖p.coeff j‖ * ρ ^ j ≤ 1) {z : ℂ} (hz : ‖z‖ ≤ ρ) :
    ‖p.eval z‖ ≤ (‖z‖ / ρ) ^ m := by
  have h2 : 0 ≤ ‖z‖ / ρ := by positivity
  have h3 : ‖z‖ / ρ ≤ 1 := (div_le_one hρ).2 hz
  rw [eval_eq_sum_range]
  calc _ ≤ ∑ j ∈ range (p.natDegree + 1), (‖z‖ / ρ) ^ m * (‖p.coeff j‖ * ρ ^ j) := by
        refine (norm_sum_le _ _).trans (sum_le_sum fun j _ => ?_)
        rcases lt_or_ge j m with h | h
        · simp [h0 j h]
        · rw [norm_mul, norm_pow]
          have h4 : ‖z‖ ^ j = (‖z‖ / ρ) ^ j * ρ ^ j := by rw [← mul_pow]; field_simp
          rw [h4, mul_left_comm]
          exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one h2 h3 h) (by positivity)
    _ ≤ (‖z‖ / ρ) ^ m * 1 := by
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = _ := mul_one _

/-- Orbits grow at most by the factor `2` in the unit disc. -/
private theorem iter_norm_le {x : ℂ} (hx : ‖x‖ ≤ 1) {z : ℂ} (q : ℕ) (h : 2 ^ q * ‖z‖ ≤ 1) :
    ‖(Q x)^[q] z‖ ≤ 2 ^ q * ‖z‖ := by
  induction q with
  | zero => simp
  | succ q ih =>
    have h0 : 0 ≤ 2 ^ q * ‖z‖ := by positivity
    have h1 : 2 ^ q * ‖z‖ ≤ 1 := by rw [pow_succ] at h; linarith
    have h2 := ih h1
    rw [Function.iterate_succ_apply', Q]
    refine (norm_add_le _ _).trans ?_
    have h3 : (2 : ℝ) ^ (q + 1) * ‖z‖ = 2 * (2 ^ q * ‖z‖) := by ring
    rw [norm_pow, norm_mul, h3]
    have h4 := norm_nonneg ((Q x)^[q] z)
    have h5 := mul_le_mul_of_nonneg_right hx h4
    nlinarith

/-- Lipschitz dependence of the iterates on the parameter. -/
private theorem iter_sub_le {x y : ℂ} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) {z : ℂ} (q : ℕ)
    (h : 2 ^ q * ‖z‖ ≤ 1) : ‖(Q x)^[q] z - (Q y)^[q] z‖ ≤ 4 ^ q * (‖x - y‖ * ‖z‖) := by
  induction q with
  | zero => simpa using by positivity
  | succ q ih =>
    have h0 : 0 ≤ 2 ^ q * ‖z‖ := by positivity
    have h1 : 2 ^ q * ‖z‖ ≤ 1 := by rw [pow_succ] at h; linarith
    have h2 := ih h1
    have hu := (iter_norm_le hx q h1).trans h1
    have hv := iter_norm_le hy q h1
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    generalize (Q x)^[q] z = u at *
    generalize (Q y)^[q] z = v at *
    have h3 : Q x u - Q y v = (u - v) * (u + v + x) + (x - y) * v := by unfold Q; ring
    have h4 : ‖u + v + x‖ ≤ 3 := by
      refine (norm_add_le _ _).trans ?_
      linarith [norm_add_le u v, hv.trans h1]
    have h5 : (2 : ℝ) ^ q ≤ 4 ^ q := pow_le_pow_left₀ (by norm_num) (by norm_num) q
    have h6 : ‖x - y‖ * ‖v‖ ≤ 4 ^ q * (‖x - y‖ * ‖z‖) := by
      calc ‖x - y‖ * ‖v‖ ≤ ‖x - y‖ * (2 ^ q * ‖z‖) := by gcongr
        _ = 2 ^ q * (‖x - y‖ * ‖z‖) := by ring
        _ ≤ _ := by gcongr
    rw [h3]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, pow_succ]
    nlinarith [norm_nonneg (u - v), mul_le_mul_of_nonneg_left h4 (norm_nonneg (u - v))]

end Cr.Mul
end

/-! ### Iterates near a root of unity -/

section

open Set Metric Filter Topology Complex

namespace Cr.Mul

open Polynomial Finset

/-- Each coefficient is Lipschitz in the parameter at `y`, uniformly on the disc of radius `2`. -/
private theorem coeff_lip (y : ℂ) (q j : ℕ) : ∃ L : ℝ, 0 ≤ L ∧ ∀ x : ℂ, ‖x‖ ≤ 2 →
    ‖(F x q).coeff j - (F y q).coeff j‖ ≤ L * ‖x - y‖ := by
  have h1 : ∀ x : ℂ, (F x q).coeff j = ((F (X : ℂ[X]) q).coeff j).eval x := fun x => by
    have := F_map (evalRingHom x) (X : ℂ[X]) q
    rw [coe_evalRingHom, eval_X] at this
    rw [← this, coeff_map, coe_evalRingHom]
  set p := (F (X : ℂ[X]) q).coeff j
  obtain ⟨s, hs⟩ := X_sub_C_dvd_sub_C_eval (a := y) (p := p)
  obtain ⟨L, hL⟩ := (isCompact_closedBall (0 : ℂ) 2).exists_bound_of_continuousOn
    (f := fun x => s.eval x) s.continuous.continuousOn
  refine ⟨L, (norm_nonneg _).trans (hL 0 (by simp)), fun x hx => ?_⟩
  have h2 : p.eval x - p.eval y = (x - y) * s.eval x := by
    have := congrArg (eval x) hs
    simpa using this
  rw [h1, h1, h2, norm_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right (hL x (by simpa using hx)) (norm_nonneg _)

/-- Uniform version of `coeff_lip` over all coefficients. -/
private theorem coeff_lip_all (y : ℂ) (q : ℕ) : ∃ L : ℝ, 0 ≤ L ∧ ∀ x : ℂ, ‖x‖ ≤ 2 → ∀ j,
    ‖(F x q).coeff j - (F y q).coeff j‖ ≤ L * ‖x - y‖ := by
  choose L hL0 hL using coeff_lip y q
  refine ⟨∑ j ∈ range (2 ^ q + 1), L j, sum_nonneg fun j _ => hL0 j, fun x hx j => ?_⟩
  rcases lt_or_ge j (2 ^ q + 1) with h | h
  · refine (hL j x hx).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    exact single_le_sum (fun i _ => hL0 i) (mem_range.2 h)
  · rw [coeff_eq_zero_of_natDegree_lt (by rw [(F_monic x q).2]; omega),
      coeff_eq_zero_of_natDegree_lt (by rw [(F_monic y q).2]; omega), sub_zero, norm_zero]
    exact mul_nonneg (sum_nonneg fun i _ => hL0 i) (norm_nonneg _)

/-- A coefficientwise bound for the values of a polynomial in the unit disc. -/
private theorem eval_bound {W : ℂ[X]} {N r m : ℕ} {A B : ℝ} (hN : W.natDegree < N) (hA : 0 ≤ A)
    (hB : 0 ≤ B) (h0 : ∀ j < r, W.coeff j = 0) (h1 : ∀ j ≤ m, ‖W.coeff j‖ ≤ A)
    (h2 : ∀ j, ‖W.coeff j‖ ≤ A + B) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖W.eval z‖ ≤ N * (A * ‖z‖ ^ r + B * ‖z‖ ^ (m + 1)) := by
  rw [eval_eq_sum_range' hN]
  have hz0 := norm_nonneg z
  refine (norm_sum_le_of_le _ (f := fun j => W.coeff j * z ^ j)
    (n := fun _ => A * ‖z‖ ^ r + B * ‖z‖ ^ (m + 1)) fun j _ => ?_).trans (by simp [mul_add])
  rw [norm_mul, norm_pow]
  rcases lt_or_ge j r with h | h
  · rw [h0 j h]; simp only [norm_zero, zero_mul]; positivity
  have h3 : ‖z‖ ^ j ≤ ‖z‖ ^ r := pow_le_pow_of_le_one hz0 hz h
  rcases le_or_gt j m with h' | h'
  · have := mul_le_mul (h1 j h') h3 (by positivity) hA
    have h4 : 0 ≤ B * ‖z‖ ^ (m + 1) := by positivity
    linarith
  · have h4 : ‖z‖ ^ j ≤ ‖z‖ ^ (m + 1) := pow_le_pow_of_le_one hz0 hz h'
    calc _ ≤ (A + B) * ‖z‖ ^ j := mul_le_mul_of_nonneg_right (h2 j) (by positivity)
      _ = A * ‖z‖ ^ j + B * ‖z‖ ^ j := by ring
      _ ≤ _ := by gcongr

/-- The coefficients of `F x q` minus its two leading terms near a parameter `y`. -/
private theorem W_coeff {x y b : ℂ} {q k : ℕ} (hk : 0 < k) {L B : ℝ}
    (hc : ∀ j, 2 ≤ j → j ≤ k → (F y q).coeff j = 0) (hb : (F y q).coeff (k + 1) = b)
    (hL : ∀ j, ‖(F x q).coeff j - (F y q).coeff j‖ ≤ L * ‖x - y‖)
    (hB : ∀ j, ‖(F y q).coeff j‖ ≤ B) (hLn : 0 ≤ L * ‖x - y‖) :
    (∀ j < 2, (F x q - C (x ^ q) * X - C b * X ^ (k + 1)).coeff j = 0) ∧
    (∀ j ≤ k + 1, ‖(F x q - C (x ^ q) * X - C b * X ^ (k + 1)).coeff j‖ ≤ L * ‖x - y‖) ∧
    ∀ j, ‖(F x q - C (x ^ q) * X - C b * X ^ (k + 1)).coeff j‖ ≤ L * ‖x - y‖ + B := by
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  have e : ∀ j, (F x q - C (x ^ q) * X - C b * X ^ (k + 1)).coeff j =
      (F x q).coeff j - x ^ q * (if 1 = j then 1 else 0) - b * (if j = k + 1 then 1 else 0) := by
    intro j; rw [coeff_sub, coeff_sub, coeff_C_mul, coeff_C_mul, coeff_X, coeff_X_pow]
    simp [eq_comm]
  have e0 : ∀ j < 2, (F x q - C (x ^ q) * X - C b * X ^ (k + 1)).coeff j = 0 := by
    intro j hj
    rw [e]
    interval_cases j
    · simp [F_coeff_zero]
    · simp [F_coeff_one, hk.ne']
  have e1 : ∀ j ≤ k + 1,
      ‖(F x q - C (x ^ q) * X - C b * X ^ (k + 1)).coeff j‖ ≤ L * ‖x - y‖ := by
    intro j hj
    rcases lt_or_ge j 2 with h | h
    · rw [e0 j h, norm_zero]; exact hLn
    · rw [e, ite_eq_right (by omega), mul_zero, sub_zero]
      rcases hj.lt_or_eq with h' | h'
      · rw [ite_eq_right h'.ne, mul_zero]
        have := hL j
        rwa [hc j h (by omega)] at this
      · rw [ite_eq_left h', mul_one, ← hb, h']
        exact hL _
  refine ⟨e0, e1, fun j => ?_⟩
  rcases le_or_gt j (k + 1) with h | h
  · linarith [e1 j h]
  · rw [e, ite_eq_right (by omega), ite_eq_right (by omega), mul_zero, mul_zero, sub_zero, sub_zero]
    calc ‖(F x q).coeff j‖ = ‖((F x q).coeff j - (F y q).coeff j) + (F y q).coeff j‖ := by
          rw [sub_add_cancel]
      _ ≤ _ := (norm_add_le _ _).trans (add_le_add (hL j) (hB j))

/-- Local expansions, at a fixed point `z ≠ 0` of the iterate, of the equation and of the
multiplier. -/
private theorem local_expansion {y b : ℂ} {q k : ℕ} (hk : 0 < k)
    (hc : ∀ j, 2 ≤ j → j ≤ k → (F y q).coeff j = 0) (hb : (F y q).coeff (k + 1) = b) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ x z : ℂ, ‖x‖ ≤ 2 → ‖z‖ ≤ 1 → z ≠ 0 → (Q x)^[q] z = z →
      ‖(x ^ q - 1) + b * z ^ k‖ ≤ D * ‖z‖ * (‖x - y‖ + ‖z‖ ^ k) ∧
      ‖deriv (Q x)^[q] z - x ^ q - (k + 1) * (b * z ^ k)‖ ≤
        D * ‖z‖ * (‖x - y‖ + ‖z‖ ^ k) := by
  obtain ⟨L, hL0, hL⟩ := coeff_lip_all y q
  obtain ⟨B, hB⟩ : ∃ B : ℝ, ∀ j, ‖(F y q).coeff j‖ ≤ B := by
    refine ⟨∑ j ∈ range (2 ^ q + 1), ‖(F y q).coeff j‖, fun j => ?_⟩
    rcases lt_or_ge j (2 ^ q + 1) with h | h
    · exact single_le_sum (f := fun j => ‖(F y q).coeff j‖) (fun i _ => norm_nonneg _)
        (mem_range.2 h)
    · rw [coeff_eq_zero_of_natDegree_lt (by rw [(F_monic y q).2]; omega), norm_zero]
      positivity
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  set N := max (2 ^ q) (k + 1) + 1
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast Nat.le_add_left 1 _
  refine ⟨N * (N * (L + B)) + 1, le_add_of_nonneg_left (by positivity), ?_⟩
  intro x z hx hz hz0 hfix
  have hzp : 0 < ‖z‖ := norm_pos_iff.2 hz0
  have hA : 0 ≤ L * ‖x - y‖ := by positivity
  obtain ⟨w0, w1, w2⟩ := W_coeff hk hc hb (hL x hx) hB hA
  have hd : (F x q - C (x ^ q) * X - C b * X ^ (k + 1)).natDegree < N := by
    have h1 : (C (x ^ q) * X : ℂ[X]).natDegree ≤ 1 :=
      (natDegree_C_mul_le _ _).trans natDegree_X_le
    have h2 : (C b * X ^ (k + 1) : ℂ[X]).natDegree ≤ k + 1 := natDegree_C_mul_X_pow_le _ _
    have h3 := (F_monic x q).2
    have h4 := natDegree_sub_le (F x q - C (x ^ q) * X) (C b * X ^ (k + 1))
    have h5 := natDegree_sub_le (F x q) (C (x ^ q) * X)
    omega
  set W := F x q - C (x ^ q) * X - C b * X ^ (k + 1) with hW
  have key : ∀ M : ℝ, 0 ≤ M → M ≤ N * (N * (L + B)) → M * ‖z‖ * (‖x - y‖ + ‖z‖ ^ k) ≤
      (N * (N * (L + B)) + 1) * ‖z‖ * (‖x - y‖ + ‖z‖ ^ k) := by
    intro M _ hM; gcongr; linarith
  constructor
  · have h1 := eval_bound hd hA hB0 w0 w1 w2 hz
    have h2 : W.eval z = -(z * ((x ^ q - 1) + b * z ^ k)) := by
      simp only [hW, eval_sub, eval_mul, eval_C, eval_X, eval_pow, F_eval, hfix]; ring
    rw [h2, norm_neg, norm_mul] at h1
    have h3 : ‖z‖ * ‖(x ^ q - 1) + b * z ^ k‖ ≤
        ‖z‖ * (N * (L + B) * ‖z‖ * (‖x - y‖ + ‖z‖ ^ k)) := by
      refine h1.trans ?_
      have : ‖z‖ * (N * (L + B) * ‖z‖ * (‖x - y‖ + ‖z‖ ^ k)) = N * (L * ‖x - y‖ * ‖z‖ ^ 2 +
        B * ‖z‖ ^ (k + 1 + 1)) + N * (L * ‖z‖ ^ (k + 2) + B * ‖z‖ ^ 2 * ‖x - y‖) := by ring
      rw [this]
      exact le_add_of_nonneg_right (by positivity)
    refine (le_of_mul_le_mul_left h3 hzp).trans (key _ (by positivity) ?_)
    exact le_mul_of_one_le_left (by positivity) hN1
  · have hd' : (derivative W).natDegree < N := (natDegree_derivative_le W).trans_lt (by omega)
    have hcoef : ∀ j, ‖(derivative W).coeff j‖ ≤ N * ‖W.coeff (j + 1)‖ := by
      intro j
      rcases lt_or_ge j N with h | h
      · rw [coeff_derivative, norm_mul, mul_comm]
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        have : ‖(j : ℂ) + 1‖ = ((j + 1 : ℕ) : ℝ) := by
          rw [← Nat.cast_succ, Complex.norm_natCast]
        rw [this]
        exact_mod_cast h
      · rw [coeff_eq_zero_of_natDegree_lt (hd'.trans_le h), norm_zero]; positivity
    have h1 := eval_bound (r := 1) (m := k) (A := N * (L * ‖x - y‖)) (B := N * B) hd'
      (by positivity) (by positivity)
      (fun j hj => by rw [coeff_derivative, w0 (j + 1) (by omega), zero_mul])
      (fun j hj => (hcoef j).trans (mul_le_mul_of_nonneg_left (w1 _ (by omega)) (by positivity)))
      (fun j => (hcoef j).trans (by
        rw [← mul_add]; exact mul_le_mul_of_nonneg_left (w2 _) (by positivity))) hz
    have h2 : (derivative W).eval z = deriv (Q x)^[q] z - x ^ q - (k + 1) * (b * z ^ k) := by
      rw [F_deriv, hW]
      simp only [derivative_sub, derivative_C_mul, derivative_X, derivative_X_pow, eval_sub,
        eval_mul, eval_C, eval_one, eval_pow, eval_X, Nat.add_sub_cancel]
      push_cast; ring
    rw [h2] at h1
    refine h1.trans (le_trans ?_ (key _ (by positivity) le_rfl))
    have : N * (N * (L + B)) * ‖z‖ * (‖x - y‖ + ‖z‖ ^ k) = N * (N * (L * ‖x - y‖) * ‖z‖ ^ 1 +
      N * B * ‖z‖ ^ (k + 1)) + N * N * (L * ‖z‖ ^ (k + 1) + B * ‖z‖ * ‖x - y‖) := by ring
    rw [this]
    exact le_add_of_nonneg_right (by positivity)

end Cr.Mul
end

/-! ### The first nonzero coefficient at a root of unity -/

section

open Set Metric Filter Topology Complex

namespace Cr.Mul

open Polynomial Finset

/-- An upper bound for `(1 + s) ^ q - 1`, linear in `s`. -/
private theorem pow_sub_one_le {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) (q : ℕ) :
    (1 + s) ^ q - 1 ≤ (2 ^ q - 1) * s := by
  induction q with
  | zero => simp
  | succ q ih =>
    have h2 : (1 : ℝ) ≤ 2 ^ q := one_le_pow₀ (by norm_num)
    have h3 : 0 ≤ ((2 : ℝ) ^ q - 1) * s := mul_nonneg (by linarith) h0
    have h4 := mul_le_mul_of_nonneg_right ih (by linarith : 0 ≤ 1 + s)
    have h5 := mul_le_mul_of_nonneg_left h1 h3
    rw [pow_succ, pow_succ]
    linarith

/-- The size of a small fixed point and its multiplier, abstract form. -/
private theorem attract_aux {a D H s t r u δ : ℝ} {k : ℕ} {β T : ℂ} (hk : 0 < k) (ha : 0 < a)
    (hD : 1 ≤ D) (hH : 0 ≤ H) (hs : 0 < s) (hr : 0 ≤ r) (hu : 0 ≤ u) (hst : s ≤ t)
    (htH : t ≤ H * s) (hkt : k * t ≤ 1) (hβ : ‖β‖ = a * u) (h1 : ‖(t : ℂ) + β‖ ≤ D * r * (s + u))
    (h2 : ‖T - (1 + t) - (k + 1) * β‖ ≤ D * r * (s + u)) (hrδ : r ≤ δ) (hδ1 : D * δ ≤ a / 2)
    (hδ2 : (k + 2) * (D * δ) * (1 + 2 * (H + D) / a) ≤ 1 / 4) :
    s ≤ 2 * (a + D) * u ∧ ‖T‖ < 1 := by
  have hD0 : 0 < D := by linarith
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hδ : 0 ≤ D * δ := mul_nonneg hD0.le (hr.trans hrδ)
  have hDr : D * r ≤ D * δ := mul_le_mul_of_nonneg_left hrδ hD0.le
  have hC : 0 ≤ 2 * (H + D) / a := by positivity
  have hsmall : D * δ ≤ 1 / 4 := by
    have h3 : D * δ ≤ (k + 2) * (D * δ) := le_mul_of_one_le_left hδ (by linarith)
    have h4 : (k + 2) * (D * δ) ≤ (k + 2) * (D * δ) * (1 + 2 * (H + D) / a) :=
      le_mul_of_one_le_right (by positivity) (by linarith)
    linarith
  have hE : D * r * (s + u) ≤ D * δ * (s + u) := mul_le_mul_of_nonneg_right hDr (by linarith)
  have ht0 : 0 < t := hs.trans_le hst
  have htn : ‖(t : ℂ)‖ = t := by rw [Complex.norm_real, Real.norm_of_nonneg ht0.le]
  have h3 : a * u ≤ t + D * δ * (s + u) := by
    have := norm_sub_le ((t : ℂ) + β) t
    rw [add_sub_cancel_left, hβ, htn] at this
    linarith
  have h4 : t ≤ a * u + D * δ * (s + u) := by
    have := norm_sub_le ((t : ℂ) + β) β
    rw [add_sub_cancel_right, hβ, htn] at this
    linarith
  have h5 : D * δ * s ≤ 1 / 4 * s := mul_le_mul_of_nonneg_right hsmall hs.le
  have h6 : D * δ * u ≤ a / 2 * u := mul_le_mul_of_nonneg_right hδ1 hu
  have h6' : D * δ * u ≤ 1 / 4 * u := mul_le_mul_of_nonneg_right hsmall hu
  have hDs : 1 * s ≤ D * s := mul_le_mul_of_nonneg_right hD hs.le
  have hDu : 1 * u ≤ D * u := mul_le_mul_of_nonneg_right hD hu
  have h7 : u ≤ 2 * (H + D) / a * s := by
    rw [div_mul_eq_mul_div, le_div_iff₀ ha]
    linarith
  refine ⟨by linarith, ?_⟩
  have h8 : T = ((1 - k * t : ℝ) : ℂ) + ((T - (1 + t) - (k + 1) * β) + (k + 1) * (t + β)) := by
    push_cast; ring
  have h9 : ‖(T - (1 + t) - (k + 1) * β) + (k + 1) * (t + β)‖ ≤ 1 / 4 * s := by
    refine (norm_add_le _ _).trans ?_
    have h10 : ‖(k : ℂ) + 1‖ = k + 1 := by
      rw [← Nat.cast_succ, Complex.norm_natCast, Nat.cast_succ]
    rw [norm_mul, h10]
    have h11 := mul_le_mul_of_nonneg_left (h1.trans hE) (by linarith : (0 : ℝ) ≤ k + 1)
    have h12 : (k + 2) * (D * δ) * (s + u) ≤
        (k + 2) * (D * δ) * ((1 + 2 * (H + D) / a) * s) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have h13 := mul_le_mul_of_nonneg_right hδ2 hs.le
    linarith
  have h14 : ‖((1 - k * t : ℝ) : ℂ)‖ = 1 - k * t := by
    rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  have h15 : 1 * t ≤ k * t := mul_le_mul_of_nonneg_right hk1 ht0.le
  rw [h8]
  refine (norm_add_le _ _).trans_lt ?_
  rw [h14]
  linarith

/-- Small nonzero fixed points of the iterate for a parameter just outside the unit circle, in
the direction of a root of unity `y`, are attracting and not too small. -/
private theorem attract {y b : ℂ} {q k : ℕ} (hq : 0 < q) (hy : y ^ q = 1) (hyn : ‖y‖ = 1)
    (hk : 0 < k)
    (hc : ∀ j, 2 ≤ j → j ≤ k → (F y q).coeff j = 0) (hb : (F y q).coeff (k + 1) = b)
    (hb0 : b ≠ 0) :
    ∃ δ c s₀ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ 0 < c ∧ c ≤ 1 ∧ 0 < s₀ ∧ s₀ ≤ 1 / 10 ∧ ∀ s : ℝ, 0 < s → s < s₀ →
      ∀ z : ℂ, z ≠ 0 → ‖z‖ < δ → (Q (y * (1 + s)))^[q] z = z →
        c * s ≤ ‖z‖ ^ k ∧ ‖deriv (Q (y * (1 + s)))^[q] z‖ < 1 := by
  obtain ⟨D, hD, hloc⟩ := local_expansion hk hc hb
  have ha : 0 < ‖b‖ := norm_pos_iff.2 hb0
  have hD0 : 0 < D := by linarith
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  set H : ℝ := 2 ^ q
  have hH : 0 < H := by positivity
  set M : ℝ := (k + 2) * D * (1 + 2 * (H + D) / ‖b‖)
  have hM : 0 < M := by positivity
  refine ⟨min 1 (min (‖b‖ / (2 * D)) (1 / (4 * M))), 1 / (2 * (‖b‖ + D)),
    min (1 / 10) (1 / (k * H)), by positivity, min_le_left _ _, by positivity, ?_, by positivity,
    min_le_left _ _, ?_⟩
  · rw [div_le_one (by positivity)]; linarith
  intro s hs hs1 z hz0 hz hfix
  set δ := min 1 (min (‖b‖ / (2 * D)) (1 / (4 * M)))
  have hs10 : s ≤ 1 / 10 := (hs1.trans_le (min_le_left _ _)).le
  have hskH : s * (k * H) ≤ 1 :=
    (le_div_iff₀ (by positivity)).1 (hs1.trans_le (min_le_right _ _)).le
  have hδ1 : D * δ ≤ ‖b‖ / 2 := by
    have : δ ≤ ‖b‖ / (2 * D) := (min_le_right _ _).trans (min_le_left _ _)
    rw [le_div_iff₀ (by positivity)] at this
    linarith
  have hδ2 : (k + 2) * (D * δ) * (1 + 2 * (H + D) / ‖b‖) ≤ 1 / 4 := by
    have : δ ≤ 1 / (4 * M) := (min_le_right _ _).trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at this
    have e : (k + 2) * (D * δ) * (1 + 2 * (H + D) / ‖b‖) = δ * M := by ring
    rw [e]; linarith
  have hn : ‖(1 : ℂ) + s‖ = 1 + s := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_add, Complex.norm_real,
      Real.norm_of_nonneg (by linarith)]
  have hxn : ‖y * (1 + s)‖ ≤ 2 := by rw [norm_mul, hyn, hn]; linarith
  have hxy : ‖y * (1 + s) - y‖ = s := by
    have : y * (1 + s) - y = y * s := by ring
    rw [this, norm_mul, hyn, one_mul, Complex.norm_real, Real.norm_of_nonneg hs.le]
  obtain ⟨h1, h2⟩ := hloc (y * (1 + s)) z hxn (hz.le.trans (min_le_left _ _)) hz0 hfix
  have hpow : (y * (1 + s)) ^ q = 1 + (((1 + s) ^ q - 1 : ℝ) : ℂ) := by
    rw [mul_pow, hy]; push_cast; ring
  rw [hxy, hpow] at h1 h2
  rw [add_sub_cancel_left] at h1
  have hst : s ≤ (1 + s) ^ q - 1 := by
    have h3 := one_add_mul_le_pow (by linarith : -2 ≤ s) q
    have h4 : 1 * s ≤ q * s := mul_le_mul_of_nonneg_right (by exact_mod_cast hq) hs.le
    linarith
  have htH : (1 + s) ^ q - 1 ≤ H * s := by
    have := pow_sub_one_le hs.le (by linarith) q
    linarith
  have hkt : k * ((1 + s) ^ q - 1) ≤ 1 := by
    have := mul_le_mul_of_nonneg_left htH hk0.le
    linarith
  obtain ⟨h5, h6⟩ := attract_aux hk ha hD hH.le hs (norm_nonneg z) (by positivity) hst htH hkt
    (by rw [norm_mul, norm_pow]) h1 h2 hz.le hδ1 hδ2
  refine ⟨?_, h6⟩
  rw [one_div, inv_mul_le_iff₀ (by positivity)]
  exact h5

/-- A lower bound for a product of roots. -/
private theorem prod_lower (m : Multiset ℂ) {δ α β : ℝ} {k : ℕ} (hα : 0 < α) (hβ : 0 < β)
    (hβ1 : β ≤ 1)
    (h1 : ∀ z ∈ m, ‖z‖ < δ → α ≤ ‖z‖ ^ k) (h2 : ∀ z ∈ m, δ ≤ ‖z‖ → β ≤ ‖z‖ ^ k) :
    α ^ (m.filter (‖·‖ < δ)).card * β ^ m.card ≤ ‖(m.map (0 - ·)).prod‖ ^ k := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons a m ih =>
    have ih := ih (fun z hz => h1 z (Multiset.mem_cons_of_mem hz))
      fun z hz => h2 z (Multiset.mem_cons_of_mem hz)
    rw [Multiset.map_cons, Multiset.prod_cons, norm_mul, mul_pow, zero_sub, norm_neg,
      Multiset.card_cons]
    have h3 : 0 ≤ α ^ (m.filter (‖·‖ < δ)).card * β ^ m.card := by positivity
    rcases lt_or_ge ‖a‖ δ with h | h
    · rw [Multiset.filter_cons_of_pos (p := (‖·‖ < δ)) m h, Multiset.card_cons]
      calc _ = β * (α * (α ^ (m.filter (‖·‖ < δ)).card * β ^ m.card)) := by ring
        _ ≤ 1 * (α * (α ^ (m.filter (‖·‖ < δ)).card * β ^ m.card)) := by gcongr
        _ ≤ _ := by
          rw [one_mul]
          exact mul_le_mul (h1 a (Multiset.mem_cons_self a m) h) ih h3 (by positivity)
    · rw [Multiset.filter_cons_of_neg (p := (‖·‖ < δ)) m h.not_gt]
      calc _ = β * (α ^ (m.filter (‖·‖ < δ)).card * β ^ m.card) := by ring
        _ ≤ _ := mul_le_mul (h2 a (Multiset.mem_cons_self a m) h) ih h3 (by positivity)

/-- At most `q` small roots, if small roots are attracting. -/
private theorem card_small_roots {x : ℂ} (hx : ‖x‖ ≤ 11 / 10) {q : ℕ} (hq : 0 < q) {E : ℂ[X]}
    (hEm : E.Monic) (hE : F x q - X = X * E) (hE0 : E.eval 0 ≠ 0) {δ : ℝ}
    (h : ∀ z : ℂ, z ≠ 0 → ‖z‖ < δ → (Q x)^[q] z = z → ‖deriv (Q x)^[q] z‖ < 1) :
    (E.roots.filter (‖·‖ < δ)).card ≤ q := by
  classical
  have hr : ∀ z ∈ E.roots, z ≠ 0 ∧ (Q x)^[q] z = z := fun z hz => by
    have h1 : E.eval z = 0 := (mem_roots hEm.ne_zero).1 hz
    refine ⟨fun h2 => hE0 (h2 ▸ h1), ?_⟩
    have := E_eval hE z
    rwa [h1, mul_zero, sub_eq_zero] at this
  have hnd : (E.roots.filter (‖·‖ < δ)).Nodup := by
    rw [Multiset.nodup_iff_count_le_one]
    intro z
    by_cases hz : z ∈ E.roots.filter (‖·‖ < δ)
    · obtain ⟨hz1, hz2⟩ := Multiset.mem_filter.1 hz
      refine (Multiset.count_le_of_le z (Multiset.filter_le _ _)).trans ?_
      rw [count_roots]
      by_contra hcon
      obtain ⟨h3, h4⟩ := (one_lt_rootMultiplicity_iff_isRoot hEm.ne_zero).1 (not_le.1 hcon)
      obtain ⟨h5, h6⟩ := hr z hz1
      have h7 := h z h5 hz2 h6
      have h8 := congrArg (fun p => (derivative p).eval z) hE
      simp only [derivative_sub, derivative_X, derivative_mul, eval_sub, eval_add, eval_mul,
        eval_one, eval_X, ← F_deriv, h3.eq_zero, h4.eq_zero, mul_zero, add_zero] at h8
      rw [sub_eq_zero.1 h8, norm_one] at h7
      exact lt_irrefl _ h7
    · rw [Multiset.count_eq_zero_of_notMem hz]; exact zero_le_one
  rcases (E.roots.filter (‖·‖ < δ)).empty_or_exists_mem with h0 | ⟨z, hz⟩
  · rw [h0]; simp
  obtain ⟨hz1, hz2⟩ := Multiset.mem_filter.1 hz
  obtain ⟨hz3, hz4⟩ := hr z hz1
  have hsub : (E.roots.filter (‖·‖ < δ)).toFinset ⊆ (range q).image fun j => (Q x)^[j] z := by
    intro w hw
    obtain ⟨hw1, hw2⟩ := Multiset.mem_filter.1 (Multiset.mem_toFinset.1 hw)
    obtain ⟨hw3, hw4⟩ := hr w hw1
    obtain ⟨j, hj⟩ := Cr.Att.attracting_unique hx hq hq hz4 hw4 (h z hz3 hz2 hz4)
      (h w hw3 hw2 hw4)
    refine mem_image.2 ⟨j % q, mem_range.2 (Nat.mod_lt _ hq), ?_⟩
    have hp : Function.IsPeriodicPt (Q x) q z := hz4
    rw [← hj]
    exact hp.iterate_mod_apply j
  rw [← Multiset.toFinset_card_of_nodup hnd]
  exact (Finset.card_le_card hsub).trans (card_image_le.trans (card_range q).le)

/-- The order of vanishing of `(Q y)^[q] z - z` at `0` is at most `q + 1`. -/
private theorem order_le {y : ℂ} {q k : ℕ} (hq : 0 < q) (hy : y ^ q = 1) (hyn : ‖y‖ = 1)
    (hk : 0 < k)
    (hc : ∀ j, 2 ≤ j → j ≤ k → (F y q).coeff j = 0) (hb0 : (F y q).coeff (k + 1) ≠ 0) :
    k ≤ q := by
  by_contra hkq
  obtain ⟨δ, c, s₀, hδ, hδ1, hc0, hc1, hs₀, hs₁, hatt⟩ := attract hq hy hyn hk hc rfl hb0
  set H : ℝ := 2 ^ q
  have hH : 0 < H := by positivity
  set A : ℝ := c ^ q * (δ ^ k) ^ (2 ^ q) / H ^ k
  have hA : 0 < A := by positivity
  obtain ⟨s, hs, hslt⟩ := exists_between (lt_min hs₀ hA)
  have hs1 := hslt.trans_le (min_le_left _ _)
  have hs2 := hslt.trans_le (min_le_right _ _)
  have hn : ‖(1 : ℂ) + s‖ = 1 + s := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_add, Complex.norm_real,
      Real.norm_of_nonneg (by linarith)]
  obtain ⟨E, hEm, hE, hEd, hE0⟩ := exists_E (y * (1 + s)) hq
  have hpow : (y * (1 + s)) ^ q - 1 = (((1 + s) ^ q - 1 : ℝ) : ℂ) := by
    rw [mul_pow, hy]; push_cast; ring
  have hst : s ≤ (1 + s) ^ q - 1 := by
    have h3 := one_add_mul_le_pow (by linarith : -2 ≤ s) q
    have h4 : 1 * s ≤ q * s := mul_le_mul_of_nonneg_right (by exact_mod_cast hq) hs.le
    linarith
  have htH : (1 + s) ^ q - 1 ≤ H * s := by
    have := pow_sub_one_le hs.le (by linarith) q
    linarith
  rw [hpow] at hE0
  have hE0' : E.eval 0 ≠ 0 := by
    rw [hE0]; exact Complex.ofReal_ne_zero.2 (by linarith)
  have hcard := card_small_roots (x := y * (1 + s)) (by rw [norm_mul, hyn, hn]; linarith) hq hEm
    hE hE0' (δ := δ) fun z hz hzd hf => (hatt s hs hs1 z hz hzd hf).2
  have hfix : ∀ z ∈ E.roots, z ≠ 0 ∧ (Q (y * (1 + s)))^[q] z = z := fun z hz => by
    have h1 : E.eval z = 0 := (mem_roots hEm.ne_zero).1 hz
    refine ⟨fun h2 => hE0' (h2 ▸ h1), ?_⟩
    have := E_eval hE z
    rwa [h1, mul_zero, sub_eq_zero] at this
  have hcs1 : c * s ≤ 1 := by linarith [mul_le_mul_of_nonneg_right hc1 hs.le]
  have hδk : δ ^ k ≤ 1 := pow_le_one₀ hδ.le hδ1
  have hprod := prod_lower E.roots (δ := δ) (α := c * s) (β := δ ^ k) (k := k) (by positivity)
    (by positivity) hδk
    (fun z hz hzd => (hatt s hs hs1 z (hfix z hz).1 hzd (hfix z hz).2).1)
    fun z _ hzd => pow_le_pow_left₀ hδ.le hzd k
  rw [← (IsAlgClosed.splits E).eval_eq_prod_roots_of_monic hEm, hE0, Complex.norm_real,
    Real.norm_of_nonneg (by linarith)] at hprod
  have h1 : (c * s) ^ q * (δ ^ k) ^ (2 ^ q) ≤ (H * s) ^ k := by
    calc _ ≤ (c * s) ^ (E.roots.filter (‖·‖ < δ)).card * (δ ^ k) ^ E.roots.card :=
          mul_le_mul (pow_le_pow_of_le_one (by positivity) hcs1 hcard)
            (pow_le_pow_of_le_one (by positivity) hδk ((card_roots' E).trans hEd))
            (by positivity) (by positivity)
      _ ≤ _ := hprod
      _ ≤ _ := pow_le_pow_left₀ (by linarith) htH k
  have h2 : (H * s) ^ k ≤ H ^ k * (s ^ q * s) := by
    rw [mul_pow, ← pow_succ]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hs.le (by linarith) (by omega))
      (by positivity)
  have h3 : s ^ q * (c ^ q * (δ ^ k) ^ (2 ^ q)) ≤ s ^ q * (H ^ k * s) := by
    rw [mul_pow] at h1; linarith
  have h4 := le_of_mul_le_mul_left h3 (by positivity)
  rw [lt_div_iff₀ (by positivity)] at hs2
  linarith

/-- If `(Q y)^[q] z - z` vanishes at `0` to order exactly `m ≥ 1` then `y ^ m = y`. -/
private theorem pow_order {y : ℂ} {q m : ℕ} (hm : 0 < m) (hc : ∀ j < m, (F y q - X).coeff j = 0)
    (hb : (F y q - X).coeff m ≠ 0) : y ^ m = y := by
  obtain ⟨G, hG⟩ := X_pow_dvd_iff.2 hc
  have hG0 : G.eval 0 ≠ 0 := by
    rw [hG] at hb
    rwa [coeff_X_pow_mul', ite_eq_left le_rfl, Nat.sub_self, coeff_zero_eq_eval_zero] at hb
  have hP : ∀ z, (Q y)^[q] z - z = z ^ m * G.eval z := fun z => by
    have := congrArg (eval z) hG
    simpa [F_eval] using this
  have hpoly : X ^ m * ((X + C y) ^ m * G.comp (X ^ 2 + C y * X)) =
      X ^ m * (G * (X ^ m * G + 2 * X + C y)) := by
    refine Polynomial.funext fun z => ?_
    have h1 : (Q y)^[q] (Q y z) = Q y ((Q y)^[q] z) := by
      rw [← Function.iterate_succ_apply, Function.iterate_succ_apply']
    have h2 := hP (Q y z)
    rw [h1, Q_sub_Q, hP z, eq_add_of_sub_eq (hP z)] at h2
    simp only [eval_mul, eval_pow, eval_X, eval_add, eval_C, eval_comp, eval_ofNat]
    have h3 : Q y z = z * (z + y) := by unfold Q; ring
    have h4 : z ^ 2 + y * z = Q y z := rfl
    rw [h4]
    have h5 : z ^ m * ((z + y) ^ m * G.eval (Q y z)) = Q y z ^ m * G.eval (Q y z) := by
      rw [h3, mul_pow]; ring
    rw [h5, ← h2]; ring
  have h6 := congrArg (eval 0) (mul_left_cancel₀ (pow_ne_zero m X_ne_zero) hpoly)
  simp only [eval_mul, eval_pow, eval_X, eval_add, eval_C, eval_comp, eval_ofNat, zero_add,
    mul_zero, zero_pow hm.ne', zero_mul, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow] at h6
  exact mul_right_cancel₀ hG0 (h6.trans (mul_comm _ _))

/-- Key lemma: at a primitive `q`-th root of unity the first nonlinear coefficient of the
`q`-th iterate has index `q + 1`. -/
private theorem key {y : ℂ} {q : ℕ} (hq : 0 < q) (hy : IsPrimitiveRoot y q) :
    (∀ j < q + 1, (F y q - X).coeff j = 0) ∧ (F y q).coeff (q + 1) ≠ 0 := by
  have hyq : y ^ q = 1 := hy.pow_eq_one
  have hyn : ‖y‖ = 1 := Complex.norm_eq_one_of_pow_eq_one hyq hq.ne'
  have hy0 : y ≠ 0 := norm_ne_zero_iff.1 (by rw [hyn]; exact one_ne_zero)
  obtain ⟨E, hEm, hE, -, hE0⟩ := exists_E y hq
  have hP : F y q - X ≠ 0 := by rw [hE]; exact mul_ne_zero X_ne_zero hEm.ne_zero
  set m := (F y q - X).natTrailingDegree with hmdef
  have hb : (F y q - X).coeff m ≠ 0 := fun h => hP (trailingCoeff_eq_zero.1 h)
  have hc : ∀ j < m, (F y q - X).coeff j = 0 := fun j hj =>
    coeff_eq_zero_of_lt_natTrailingDegree hj
  have h0 : m ≠ 0 := fun h => hb (by rw [h]; simp [F_coeff_zero])
  have h1 : m ≠ 1 := fun h => hb (by rw [h]; simp [F_coeff_one, hyq])
  obtain ⟨k, hk⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  have h2 : y ^ k = 1 := by
    have := pow_order (by omega) hc hb
    rw [hk, pow_succ] at this
    exact mul_right_cancel₀ hy0 (this.trans (one_mul y).symm)
  have h3 : q ≤ k := Nat.le_of_dvd (by omega) (hy.dvd_of_pow_eq_one k h2)
  have hX : ∀ j, 2 ≤ j → (F y q - X).coeff j = (F y q).coeff j := fun j hj => by
    rw [coeff_sub, coeff_X, ite_eq_right (by omega), sub_zero]
  have h4 : k ≤ q := order_le hq hyq hyn (by omega)
    (fun j hj hjk => by rw [← hX j hj]; exact hc j (by omega))
    (by rw [← hX _ (by omega), ← hk]; exact hb)
  have h5 : m = q + 1 := by omega
  rw [h5] at hc hb
  exact ⟨hc, by rwa [hX _ (by omega)] at hb⟩

end Cr.Mul
end

/-! ### A lower bound for the small denominators -/

section

open Set Metric Filter Topology Complex

namespace Cr.Mul

open Polynomial Finset

/-- The norm of a product is at most the bound of the factors to the number of factors. -/
private theorem norm_prod_le_pow (m : Multiset ℂ) (g : ℂ → ℂ) {B : ℝ} (h : ∀ z ∈ m, ‖g z‖ ≤ B) :
    ‖(m.map g).prod‖ ≤ B ^ m.card := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons a m ih =>
    have h1 := h a (Multiset.mem_cons_self a m)
    rw [Multiset.map_cons, Multiset.prod_cons, norm_mul, Multiset.card_cons, pow_succ']
    exact mul_le_mul h1 (ih fun z hz => h z (Multiset.mem_cons_of_mem hz)) (norm_nonneg _)
      ((norm_nonneg _).trans h1)

/-- The coefficient of `key` is bounded below, because its product over all primitive roots of
unity is a nonzero integer (a resultant). -/
private theorem coeff_lower {y : ℂ} {q : ℕ} (hq : 0 < q) (hy : IsPrimitiveRoot y q) :
    1 ≤ ‖(F y q).coeff (q + 1)‖ * 2 ^ (q * (q + 1) * q) := by
  set A : ℤ[X] := (F (X : ℤ[X]) q).coeff (q + 1) with hA
  set A' : ℂ[X] := A.map (Int.castRingHom ℂ) with hA'
  have : NeZero (q : ℂ) := ⟨Nat.cast_ne_zero.2 hq.ne'⟩
  have h1 : ∀ x : ℂ, A'.eval x = (F x q).coeff (q + 1) := fun x => by
    have := F_map (eval₂RingHom (Int.castRingHom ℂ) x) (X : ℤ[X]) q
    rw [coe_eval₂RingHom, eval₂_X] at this
    rw [← this, coeff_map, hA', eval_map]
    rfl
  set R := (cyclotomic q ℂ).roots
  have h2 : ∀ x, x ∈ R ↔ IsPrimitiveRoot x q := fun x => by
    rw [mem_roots (cyclotomic_ne_zero q ℂ), isRoot_cyclotomic_iff]
  have h3 : ((resultant (cyclotomic q ℤ) A : ℤ) : ℂ) = (R.map A'.eval).prod := by
    have e1 := resultant_map_map (cyclotomic q ℤ) A (cyclotomic q ℤ).natDegree A.natDegree
      (Int.castRingHom ℂ)
    have e2 := resultant_eq_prod_eval (cyclotomic q ℂ) A' A.natDegree natDegree_map_le
      (IsAlgClosed.splits _)
    rw [map_cyclotomic, natDegree_cyclotomic] at e1
    rw [natDegree_cyclotomic, (cyclotomic.monic q ℂ).leadingCoeff, one_pow, one_mul] at e2
    rw [natDegree_cyclotomic, ← e2]
    exact e1.symm
  have h4 : (R.map A'.eval).prod ≠ 0 := by
    rw [Ne, Multiset.prod_eq_zero_iff, Multiset.mem_map]
    rintro ⟨x, hx, hx0⟩
    rw [h1] at hx0
    exact (key hq ((h2 x).1 hx)).2 hx0
  have h5 : 1 ≤ ‖(R.map A'.eval).prod‖ := by
    rw [← h3] at h4 ⊢
    rw [Complex.norm_intCast]
    exact_mod_cast Int.one_le_abs (Int.cast_ne_zero.1 h4)
  obtain ⟨S, hS⟩ := Multiset.exists_cons_of_mem ((h2 y).2 hy)
  have h6 : S.card ≤ q := by
    have h7 := card_roots' (cyclotomic q ℂ)
    rw [natDegree_cyclotomic] at h7
    have h8 : R.card = S.card + 1 := by rw [hS, Multiset.card_cons]
    have h9 := Nat.totient_le q
    have h10 : R.card = (cyclotomic q ℂ).roots.card := rfl
    omega
  rw [hS, Multiset.map_cons, Multiset.prod_cons, norm_mul, h1] at h5
  refine h5.trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  refine (norm_prod_le_pow S _ (B := 2 ^ (q * (q + 1))) fun x hx => ?_).trans ?_
  · rw [h1]
    have h7 : IsPrimitiveRoot x q := (h2 x).1 (by rw [hS]; exact Multiset.mem_cons_of_mem hx)
    exact F_coeff_bound (Complex.norm_eq_one_of_pow_eq_one h7.pow_eq_one hq.ne').le q (q + 1)
  · rw [pow_mul 2 (q * (q + 1)) q]
    exact pow_le_pow_right₀ (one_le_pow₀ (by norm_num)) h6

/-- The leading term dominates on small circles, at a primitive root of unity. -/
private theorem lead_bound {y : ℂ} {q : ℕ} (hq : 0 < q) (hy : IsPrimitiveRoot y q) {z : ℂ}
    (hz : 2 ^ q * ‖z‖ ≤ 1) :
    ‖(F y q).coeff (q + 1)‖ * ‖z‖ ^ (q + 1) - (2 ^ q * ‖z‖) ^ (q + 2) ≤ ‖(Q y)^[q] z - z‖ := by
  obtain ⟨h0, -⟩ := key hq hy
  have hyn : ‖y‖ = 1 := Complex.norm_eq_one_of_pow_eq_one hy.pow_eq_one hq.ne'
  set a := (F y q).coeff (q + 1)
  set D := F y q - X - C a * X ^ (q + 1) with hD
  have h1 : ∀ j < q + 2, D.coeff j = 0 := fun j hj => by
    rw [hD, coeff_sub, coeff_C_mul, coeff_X_pow]
    rcases (Nat.lt_succ_iff.1 hj).lt_or_eq with h | h
    · rw [h0 j h, ite_eq_right h.ne, mul_zero, sub_zero]
    · rw [ite_eq_left h, h, coeff_sub, coeff_X, ite_eq_right (by omega), sub_zero, mul_one,
        sub_self]
  have h2 : ∀ j, ‖D.coeff j‖ ≤ ‖(F y q).coeff j‖ := fun j => by
    rcases lt_or_ge j (q + 2) with h | h
    · rw [h1 j h, norm_zero]; exact norm_nonneg _
    · rw [hD, coeff_sub, coeff_C_mul, coeff_X_pow, ite_eq_right (by omega), mul_zero, sub_zero,
        coeff_sub, coeff_X, ite_eq_right (by omega), sub_zero]
  have h3 := tail_bound (p := D) (m := q + 2) (ρ := 1 / 2 ^ q) (by positivity) h1
    ((sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (h2 j) (by positivity)).trans
      (F_sum_le hyn.le q _)) (z := z) (by rw [le_div_iff₀ (by positivity)]; linarith)
  have h4 : D.eval z = ((Q y)^[q] z - z) - a * z ^ (q + 1) := by
    simp [hD, F_eval]
  have h5 : ‖z‖ / (1 / 2 ^ q) = 2 ^ q * ‖z‖ := by rw [div_div_eq_mul_div, div_one, mul_comm]
  rw [h4, h5] at h3
  have h6 := norm_sub_norm_le (a * z ^ (q + 1)) ((Q y)^[q] z - z)
  rw [norm_sub_rev (a * z ^ (q + 1)), norm_mul, norm_pow] at h6
  linarith

/-- With no small cycles, `((Q l)^[q] z - z) / z` has no zero near `0`. -/
private theorem no_zero {l : ℂ} (hl : ‖l‖ = 1) {r : ℝ} (hns : NoSmall l r) {q : ℕ} (hq : 0 < q)
    (hlq : l ^ q ≠ 1) {E : ℂ[X]} (hE : F l q - X = X * E) (hE0 : E.eval 0 = l ^ q - 1) {z : ℂ}
    (h1 : 2 ^ q * ‖z‖ ≤ 1) (h2 : 2 ^ q * ‖z‖ < r) : E.eval z ≠ 0 := by
  intro h
  have h3 := E_eval hE z
  rw [h, mul_zero, sub_eq_zero] at h3
  have h4 : z = 0 := by
    refine hns z q hq h3 fun j => ?_
    have hp : Function.IsPeriodicPt (Q l) q z := h3
    rw [← hp.iterate_mod_apply j]
    have h5 : (2 : ℝ) ^ (j % q) * ‖z‖ ≤ 2 ^ q * ‖z‖ := mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ one_le_two (Nat.mod_lt _ hq).le) (norm_nonneg _)
    exact (iter_norm_le hl.le _ (h5.trans h1)).trans_lt (h5.trans_lt h2)
  rw [h4, hE0] at h
  exact hlq (sub_eq_zero.1 h)

/-- Minimum modulus principle for a zero-free polynomial on a disc. -/
private theorem min_modulus {E : ℂ[X]} {σ w : ℝ} (hσ : 0 < σ) (hw : 0 < w)
    (h0 : ∀ z : ℂ, ‖z‖ ≤ σ → E.eval z ≠ 0) (h1 : ∀ z : ℂ, ‖z‖ = σ → w ≤ ‖E.eval z‖) :
    w ≤ ‖E.eval 0‖ := by
  have hcl : closure (Metric.ball (0 : ℂ) σ) = Metric.closedBall 0 σ := closure_ball _ hσ.ne'
  have hd : DiffContOnCl ℂ (fun z => (E.eval z)⁻¹) (Metric.ball 0 σ) := by
    refine DifferentiableOn.diffContOnCl fun z hz => ?_
    rw [hcl, mem_closedBall_zero_iff] at hz
    exact (E.differentiable z).differentiableWithinAt.inv (h0 z hz)
  have h2 := Complex.norm_le_of_forall_mem_frontier_norm_le Metric.isBounded_ball hd (C := w⁻¹)
    (fun z hz => by
      rw [frontier_ball _ hσ.ne', mem_sphere_zero_iff_norm] at hz
      rw [norm_inv]
      exact inv_anti₀ hw (h1 z hz)) (z := 0) (subset_closure (Metric.mem_ball_self hσ))
  rw [norm_inv] at h2
  exact (inv_le_inv₀ (norm_pos_iff.2 (h0 0 (by simpa using hσ.le))) hw).1 h2

/-- The exponent count used in `dist_lower`. -/
private theorem expo_le {q R : ℕ} (hq : 0 < q) :
    q * (q + 1) * q + 1 + (R + q * (q + 1) * q + q * (q + 2) + 1) * q + 3 * q ≤
      (R + 13) * q ^ 4 := by
  have h1 : q ≤ q ^ 4 := Nat.le_self_pow (by norm_num) q
  have h2 : q ^ 2 ≤ q ^ 4 := Nat.pow_le_pow_right hq (by norm_num)
  have h3 : q ^ 3 ≤ q ^ 4 := Nat.pow_le_pow_right hq (by norm_num)
  have h4 : R * q ≤ R * q ^ 4 := Nat.mul_le_mul_left R h1
  have h5 : 1 ≤ q := hq
  nlinarith

/-- The distance from `l` to a primitive `q`-th root of unity is not super small. -/
private theorem dist_lower {l : ℂ} (hl : ‖l‖ = 1) {r : ℝ} (hns : NoSmall l r) {R : ℕ}
    (hR : 1 / 2 ^ R ≤ r) {q : ℕ} (hq : 0 < q) (hlq : l ^ q ≠ 1) {y : ℂ}
    (hy : IsPrimitiveRoot y q) : 1 ≤ ‖l - y‖ * 2 ^ ((R + 13) * q ^ 4) := by
  have hyn : ‖y‖ = 1 := Complex.norm_eq_one_of_pow_eq_one hy.pow_eq_one hq.ne'
  have ha := coeff_lower hq hy
  set a := ‖(F y q).coeff (q + 1)‖
  set M := q * (q + 1) * q
  set T := R + M + q * (q + 2) + 1
  set σ : ℝ := 1 / 2 ^ T
  have hσ : 0 < σ := by positivity
  set ε := ‖l - y‖
  have hε : 0 ≤ ε := norm_nonneg _
  have ha0 : 0 ≤ a := norm_nonneg _
  have hap : 0 < a := by
    rcases ha0.lt_or_eq with h | h
    · exact h
    · rw [← h, zero_mul] at ha; linarith
  have hσT : σ * 2 ^ T = 1 := by simp only [σ]; field_simp
  have hqσ : 2 ^ q * σ * 2 ^ (R + 1) ≤ 1 := by
    rw [← hσT]
    calc 2 ^ q * σ * 2 ^ (R + 1) = σ * 2 ^ (q + (R + 1)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ one_le_two (by
        have : q ≤ q * (q + 2) := Nat.le_mul_of_pos_right q (by omega)
        omega)) hσ.le
  have hqσ1 : 2 ^ q * σ ≤ 1 := le_trans (le_mul_of_one_le_right (by positivity)
    (one_le_pow₀ one_le_two)) hqσ
  have hqσr : 2 ^ q * σ < r := by
    refine lt_of_lt_of_le ?_ hR
    rw [lt_div_iff₀ (by positivity)]
    have h1 : 0 < 2 ^ q * σ * 2 ^ R := by positivity
    have h2 : 2 ^ q * σ * 2 ^ (R + 1) = 2 * (2 ^ q * σ * 2 ^ R) := by ring
    linarith
  have hσa : σ * 2 ^ (q * (q + 2)) ≤ a / 2 := by
    have h1 : σ * 2 ^ (q * (q + 2)) * 2 ^ (M + 1) ≤ 1 := by
      rw [← hσT, mul_assoc, ← pow_add]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ one_le_two (by omega)) hσ.le
    have h2 : σ * 2 ^ (q * (q + 2)) * 2 ^ (M + 1) ≤ a / 2 * 2 ^ (M + 1) := by
      refine h1.trans (ha.trans (le_of_eq ?_)); ring
    exact le_of_mul_le_mul_right h2 (by positivity)
  obtain ⟨E, -, hE, -, hE0⟩ := exists_E l hq
  have hcirc : ∀ z : ℂ, ‖z‖ = σ → a / 2 * σ ^ q - 4 ^ q * ε ≤ ‖E.eval z‖ := fun z hz => by
    have hz1 : 2 ^ q * ‖z‖ ≤ 1 := by rw [hz]; exact hqσ1
    have h1 := lead_bound hq hy hz1
    have h2 := iter_sub_le hl.le hyn.le q hz1
    have h3 := norm_sub_norm_le ((Q y)^[q] z - z) ((Q y)^[q] z - (Q l)^[q] z)
    have h4 : (Q y)^[q] z - z - ((Q y)^[q] z - (Q l)^[q] z) = z * E.eval z := by
      rw [← E_eval hE z]; ring
    rw [h4, norm_mul, norm_sub_rev ((Q y)^[q] z) ((Q l)^[q] z), hz] at h3
    rw [hz] at h1 h2
    have h5 : (2 ^ q * σ) ^ (q + 2) = σ * (σ ^ q * (σ * 2 ^ (q * (q + 2)))) := by
      rw [mul_pow, ← pow_mul]; ring
    have h6 : σ * (σ ^ q * (σ * 2 ^ (q * (q + 2)))) ≤ σ * (σ ^ q * (a / 2)) := by gcongr
    have h7 : a * σ ^ (q + 1) = σ * (σ ^ q * a) := by ring
    refine le_of_mul_le_mul_left ?_ hσ
    rw [h5, h7] at h1
    calc σ * (a / 2 * σ ^ q - 4 ^ q * ε) =
        σ * (σ ^ q * a) - σ * (σ ^ q * (a / 2)) - 4 ^ q * (ε * σ) := by ring
      _ ≤ _ := by linarith
  have hnz : ∀ z : ℂ, ‖z‖ ≤ σ → E.eval z ≠ 0 := fun z hz => by
    have h1 : (2 : ℝ) ^ q * ‖z‖ ≤ 2 ^ q * σ := by gcongr
    exact no_zero hl hns hq hlq hE hE0 (h1.trans hqσ1) (h1.trans_lt hqσr)
  have hE1 : ‖E.eval 0‖ ≤ q * ε := by
    rw [hE0, ← hy.pow_eq_one]
    have h1 : l ^ q - y ^ q = (∑ i ∈ range q, l ^ i * y ^ (q - 1 - i)) * (l - y) :=
      (geom_sum₂_mul l y q).symm
    rw [h1, norm_mul]
    refine mul_le_mul_of_nonneg_right ((norm_sum_le _ _).trans ?_) hε
    simp [hl, hyn]
  have h8 : a / 2 * σ ^ q ≤ (4 ^ q + q) * ε := by
    rcases le_or_gt (a / 2 * σ ^ q - 4 ^ q * ε) 0 with h | h
    · have : 0 ≤ q * ε := by positivity
      linarith
    · have := (min_modulus hσ h hnz hcirc).trans hE1
      linarith
  have h9 : (4 : ℝ) ^ q + q ≤ 2 ^ (3 * q) := by
    have h10 : (q : ℝ) ≤ 4 ^ q := by exact_mod_cast (Nat.lt_pow_self (by norm_num)).le
    have h11 : (2 : ℝ) ≤ 2 ^ q := le_self_pow₀ one_le_two hq.ne'
    have h12 : (2 : ℝ) ^ (3 * q) = 2 ^ q * 4 ^ q := by
      rw [← mul_pow, pow_mul]; norm_num
    rw [h12]
    have := mul_le_mul_of_nonneg_right h11 (by positivity : (0 : ℝ) ≤ 4 ^ q)
    linarith
  have h13 : a / 2 * σ ^ q ≤ 2 ^ (3 * q) * ε := h8.trans (mul_le_mul_of_nonneg_right h9 hε)
  have h14 : σ ^ q * 2 ^ (T * q) = 1 := by rw [pow_mul, ← mul_pow, hσT, one_pow]
  calc (1 : ℝ) ≤ a * 2 ^ M * (σ ^ q * 2 ^ (T * q)) := by rw [h14, mul_one]; exact ha
    _ = a / 2 * σ ^ q * (2 ^ (M + 1) * 2 ^ (T * q)) := by ring
    _ ≤ 2 ^ (3 * q) * ε * (2 ^ (M + 1) * 2 ^ (T * q)) :=
      mul_le_mul_of_nonneg_right h13 (by positivity)
    _ = ε * 2 ^ (M + 1 + T * q + 3 * q) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ one_le_two (expo_le hq)) hε

/-- Without small cycles `|l ^ q - 1|` is at least `exp (-C q ^ d)` for some `C` and `d`. -/
private theorem multiplier_bound {l : ℂ} (hl : ‖l‖ = 1) (hirr : ∀ q : ℕ, 0 < q → l ^ q ≠ 1) {r : ℝ}
    (hr : 0 < r) (hns : NoSmall l r) :
    ∃ (C : ℝ) (d : ℕ), 0 < C ∧ ∀ q : ℕ, 0 < q →
      Real.exp (-C * (q : ℝ) ^ d) ≤ ‖l ^ q - 1‖ := by
  obtain ⟨R, hR⟩ := exists_pow_lt_of_lt_one hr (by norm_num : (1 / 2 : ℝ) < 1)
  rw [div_pow, one_pow] at hR
  refine ⟨((R + 13 : ℕ) : ℝ), 5, by positivity, fun q hq => ?_⟩
  set B : ℝ := 2 ^ ((R + 13) * q ^ 4)
  have hB : 0 < B := by positivity
  have hprod : l ^ q - 1 = ∏ y ∈ nthRootsFinset q (1 : ℂ), (l - y) := by
    have h1 := congrArg (eval l)
      (X_pow_sub_one_eq_prod hq (Complex.isPrimitiveRoot_exp q hq.ne'))
    simpa [eval_prod] using h1
  have hcard : (nthRootsFinset q (1 : ℂ)).card = q :=
    (Complex.isPrimitiveRoot_exp q hq.ne').card_nthRootsFinset
  have h1 : ∀ y ∈ nthRootsFinset q (1 : ℂ), B⁻¹ ≤ ‖l - y‖ := fun y hy => by
    have hy1 : y ^ q = 1 := (mem_nthRootsFinset hq 1).1 hy
    have hp : 0 < orderOf y := orderOf_pos_iff.2 (isOfFinOrder_iff_pow_eq_one.2 ⟨q, hq, hy1⟩)
    have h2 := dist_lower hl hns hR.le hp (hirr _ hp) (IsPrimitiveRoot.orderOf y)
    have h3 : orderOf y ≤ q := Nat.le_of_dvd hq (orderOf_dvd_of_pow_eq_one hy1)
    rw [inv_le_iff_one_le_mul₀ hB]
    refine h2.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ one_le_two ?_)
      (norm_nonneg _))
    gcongr
  have h4 : (B⁻¹) ^ q ≤ ‖l ^ q - 1‖ := by
    rw [hprod, norm_prod]
    calc (B⁻¹) ^ q = ∏ _y ∈ nthRootsFinset q (1 : ℂ), B⁻¹ := by rw [prod_const, hcard]
      _ ≤ _ := prod_le_prod₀ (fun _ _ => by positivity) h1
  refine le_trans ?_ h4
  rw [neg_mul, Real.exp_neg, inv_pow]
  refine inv_anti₀ (by positivity) ?_
  have h5 : B ^ q = 2 ^ ((R + 13) * q ^ 5) := by simp only [B]; rw [← pow_mul]; ring
  have h6 : (((R + 13 : ℕ) : ℝ) * (q : ℝ) ^ 5) = (((R + 13) * q ^ 5 : ℕ) : ℝ) * 1 := by
    push_cast; ring
  rw [h5, h6, Real.exp_nat_mul]
  exact pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp 1]) _

end Cr.Mul
end

/-! ### Best approximation times, averaging weights, and vanishing orders -/

section

open Set Metric Filter Topology Complex

namespace Cr.Levels

/-! ### Levels -/

/-- Signed distance from `k * a` to the nearest integer. -/
private noncomputable def e (a : ℝ) (k : ℕ) : ℝ := k * a - round (k * a)

/-- `|e a k|` is at most the distance to any integer. -/
private theorem abs_e_le (a : ℝ) (k : ℕ) (m : ℤ) : |e a k| ≤ |k * a - m| := round_le _ _

/-- The distance is at most one half. -/
private theorem abs_e_le_half (a : ℝ) (k : ℕ) : |e a k| ≤ 1 / 2 := abs_sub_round _

/-- Powers of a unimodular number written with the signed distance. -/
private theorem exists_angle {l : ℂ} (hl : ‖l‖ = 1) :
    ∃ a : ℝ, ∀ k : ℕ, l ^ k = exp (I * (2 * Real.pi * e a k : ℝ)) := by
  refine ⟨l.arg / (2 * Real.pi), fun k => ?_⟩
  have h0 : l = exp (l.arg * I) := by
    have := norm_mul_exp_arg_mul_I l
    rw [hl] at this
    simpa using this.symm
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  conv_lhs => rw [h0]
  rw [← exp_nat_mul, exp_eq_exp_iff_exists_int]
  refine ⟨round (k * (l.arg / (2 * Real.pi))), ?_⟩
  unfold e
  push_cast
  field_simp
  ring

/-- Two-sided comparison of `‖l ^ k - 1‖` with the distance to the integers. -/
private theorem norm_pow_sub_one_bounds {l : ℂ} {a : ℝ} {k : ℕ}
    (h : l ^ k = exp (I * (2 * Real.pi * e a k : ℝ))) :
    4 * |e a k| ≤ ‖l ^ k - 1‖ ∧ ‖l ^ k - 1‖ ≤ 2 * Real.pi * |e a k| := by
  have hpi := Real.pi_pos
  rw [h]
  constructor
  · rw [norm_exp_I_mul_ofReal_sub_one, show 2 * Real.pi * e a k / 2 = Real.pi * e a k by ring,
      norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_two]
    have h1 : |Real.pi * e a k| ≤ Real.pi / 2 := by
      rw [abs_mul, abs_of_pos hpi]
      nlinarith [abs_e_le_half a k]
    have h2 := Real.mul_abs_le_abs_sin h1
    rw [abs_mul, abs_of_pos hpi, ← mul_assoc, div_mul_cancel₀ _ hpi.ne'] at h2
    linarith
  · refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans (le_of_eq ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity)]

/-- A positive index has a later index with a smaller distance; for index `0` return `1`. -/
private theorem exists_better {a : ℝ} (h0 : ∀ k : ℕ, 0 < k → e a k ≠ 0) (q : ℕ) :
    ∃ k, q < k ∧ |e a k| < |e a q| ∨ q = 0 ∧ k = 1 := by
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · exact ⟨1, .inr ⟨rfl, rfl⟩⟩
  have hne : (Finset.Icc 1 q).Nonempty := ⟨1, by simp; omega⟩
  obtain ⟨m, hm, hmin⟩ := Finset.exists_min_image (Finset.Icc 1 q) (fun k => |e a k|) hne
  have hm0 : 0 < |e a m| := abs_pos.2 (h0 m (by simp at hm; omega))
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hm0
  obtain ⟨k, hk0, -, hk⟩ := Real.exists_nat_abs_mul_sub_round_le a (Nat.succ_pos n)
  have hk1 : |e a k| < |e a m| := by
    refine lt_of_le_of_lt hk (lt_of_le_of_lt ?_ hn)
    apply one_div_le_one_div_of_le (by positivity)
    push_cast; linarith
  refine ⟨k, .inl ⟨?_, hk1.trans_le (hmin q (by simp; omega))⟩⟩
  by_contra hkq
  exact absurd hk1 (not_lt.2 (hmin k (by simp; omega)))

/-- The sequence of best approximation denominators. -/
private theorem exists_seq {a : ℝ} (h0 : ∀ k : ℕ, 0 < k → e a k ≠ 0) :
    ∃ q : ℕ → ℕ, q 0 = 1 ∧ ∀ n, q n < q (n + 1) ∧ |e a (q (n + 1))| < |e a (q n)| ∧
      ∀ k, q n < k → k < q (n + 1) → |e a (q n)| ≤ |e a k| := by
  classical
  have h1 : ∀ q : ℕ, 0 < q → ∃ k, q < k ∧ |e a k| < |e a q| := fun q hq => by
    obtain ⟨k, hk | hk⟩ := exists_better h0 q
    · exact ⟨k, hk⟩
    · omega
  have h2 : ∀ q : {q : ℕ // 0 < q}, ∃ k : {q : ℕ // 0 < q}, (q : ℕ) < k ∧ |e a k| < |e a q| ∧
      ∀ j : ℕ, (q : ℕ) < j → j < k → |e a q| ≤ |e a j| := fun q => by
    have h := Nat.find_spec (h1 q q.2)
    refine ⟨⟨Nat.find (h1 q q.2), by omega⟩, h.1, h.2, fun j hj hjk => ?_⟩
    by_contra hc
    exact Nat.find_min (h1 q q.2) hjk ⟨hj, not_le.1 hc⟩
  choose s hs using h2
  refine ⟨fun n => (s^[n] ⟨1, one_pos⟩ : {q : ℕ // 0 < q}), rfl, fun n => ?_⟩
  simp only [Function.iterate_succ_apply']
  exact hs _

/-- Minimality of the distances along the sequence of denominators. -/
private theorem seq_min {a : ℝ} {q : ℕ → ℕ} (hq0 : q 0 = 1)
    (hq : ∀ n, q n < q (n + 1) ∧ |e a (q (n + 1))| < |e a (q n)| ∧
      ∀ k, q n < k → k < q (n + 1) → |e a (q n)| ≤ |e a k|) (n : ℕ) :
    ∀ k, 0 < k → k < q (n + 1) → |e a (q n)| ≤ |e a k| := by
  induction n with
  | zero =>
    intro k hk hk1
    rcases eq_or_ne k (q 0) with rfl | h
    · exact le_rfl
    · exact (hq 0).2.2 k (by omega) hk1
  | succ n ih =>
    intro k hk hk1
    rcases lt_trichotomy k (q (n + 1)) with h | rfl | h
    · exact (hq n).2.1.le.trans (ih k hk h)
    · exact le_rfl
    · exact (hq (n + 1)).2.2 k h hk1

/-- Upper bound for the distances, from Dirichlet's theorem. -/
private theorem seq_upper {a : ℝ} {q q' : ℕ} (hq0 : 0 < q) (hqq : q < q')
    (hmin : ∀ k, 0 < k → k < q' → |e a q| ≤ |e a k|) : |e a q| ≤ 1 / q' := by
  obtain ⟨k, hk0, hk1, hk⟩ := Real.exists_nat_abs_mul_sub_round_le a (n := q' - 1) (by omega)
  refine (hmin k hk0 (by omega)).trans (hk.trans (le_of_eq ?_))
  rw [Nat.cast_sub (by omega)]
  simp

/-- Lower bound for the distances, from the nonvanishing of a determinant. -/
private theorem seq_lower {a : ℝ} (h0 : ∀ k : ℕ, 0 < k → e a k ≠ 0) {q q' : ℕ} (hq0 : 0 < q)
    (hqq : q < q') (hlt : |e a q'| < |e a q|) : 1 / (2 * q' : ℝ) ≤ |e a q| := by
  have hq0' : (0 : ℝ) < q := by exact_mod_cast hq0
  have hqq' : (q : ℝ) < q' := by exact_mod_cast hqq
  have key : ((round (q' * a) * q - round (q * a) * q' : ℤ) : ℝ) = q' * e a q - q * e a q' := by
    unfold e; push_cast; ring
  have hne : (round (q' * a) * q - round (q * a) * q' : ℤ) ≠ 0 := by
    intro h
    rw [h, Int.cast_zero, eq_comm, sub_eq_zero] at key
    have h1 : (q' : ℝ) * |e a q| = q * |e a q'| := by
      have := congrArg abs key
      rwa [abs_mul, abs_mul, Nat.abs_cast, Nat.abs_cast] at this
    have h2 : 0 < |e a q| := abs_pos.2 (h0 q hq0)
    nlinarith
  have h1 : (1 : ℝ) ≤ |(q' : ℝ) * e a q - q * e a q'| := by
    rw [← key, ← Int.cast_abs]; exact_mod_cast Int.one_le_abs hne
  have h2 := abs_sub (q' * e a q) (q * e a q')
  rw [abs_mul, abs_mul, Nat.abs_cast, Nat.abs_cast] at h2
  rw [div_le_iff₀ (by linarith)]
  nlinarith [abs_nonneg (e a q')]

/-- Two indices with distances of the same sign differ by at least the next denominator. -/
private theorem same_sign {a : ℝ} {q q' q'' : ℕ} (hq'' : q < q'') (hlt : |e a q''| < |e a q|)
    (hs : 0 < e a q * e a q'') (hmin : ∀ k, 0 < k → k < q' → |e a q| ≤ |e a k|) :
    q + q' ≤ q'' := by
  by_contra hc
  have h1 := hmin (q'' - q) (by omega) (by omega)
  have h2 := abs_e_le a (q'' - q) (round (q'' * a) - round (q * a))
  have h3 : ((q'' - q : ℕ) : ℝ) * a - ((round (q'' * a) - round (q * a) : ℤ) : ℝ) =
      e a q'' - e a q := by
    rw [Nat.cast_sub hq''.le]; unfold e; push_cast; ring
  rw [h3] at h2
  have h4 := h1.trans h2
  rcases pos_and_pos_or_neg_and_neg_of_mul_pos hs with ⟨h5, h6⟩ | ⟨h5, h6⟩
  · rw [abs_of_pos h5, abs_of_pos h6] at hlt
    rw [abs_of_pos h5, abs_of_neg (by linarith)] at h4
    linarith
  · rw [abs_of_neg h5, abs_of_neg h6] at hlt
    rw [abs_of_neg h5, abs_of_pos (by linarith)] at h4
    linarith

/-- The denominators at least double every two steps. -/
private theorem seq_growth {a : ℝ} (h0 : ∀ k : ℕ, 0 < k → e a k ≠ 0) {q0 q1 q2 : ℕ} (hq0 : 0 < q0)
    (h01 : q0 < q1) (h12 : q1 < q2) (e01 : |e a q1| < |e a q0|) (e12 : |e a q2| < |e a q1|)
    (m0 : ∀ k, 0 < k → k < q1 → |e a q0| ≤ |e a k|)
    (m1 : ∀ k, 0 < k → k < q2 → |e a q1| ≤ |e a k|) : 2 * q0 ≤ q2 := by
  have n0 := h0 q0 hq0
  have n1 := h0 q1 (by omega)
  have n2 := h0 q2 (by omega)
  rcases lt_or_gt_of_ne (mul_ne_zero n0 n1) with s01 | s01
  · rcases lt_or_gt_of_ne (mul_ne_zero n1 n2) with s12 | s12
    · have s02 : 0 < e a q0 * e a q2 := by
        have h1 := mul_pos_of_neg_of_neg s01 s12
        have h2 : e a q0 * e a q1 * (e a q1 * e a q2) = e a q1 ^ 2 * (e a q0 * e a q2) := by ring
        rw [h2] at h1
        exact pos_of_mul_pos_right h1 (sq_nonneg _)
      have := same_sign (h01.trans h12) (e12.trans e01) s02 m0
      omega
    · have := same_sign h12 e12 s12 m1
      omega
  · have := same_sign h01 e01 s01 m0
    omega

/-- The levels: denominators of best approximations. -/
private theorem exists_levels {l : ℂ} (hl : ‖l‖ = 1) (hirr : ∀ q : ℕ, 0 < q → l ^ q ≠ 1) :
    ∃ q : ℕ → ℕ, StrictMono q ∧ (∀ n, 0 < q n) ∧
      (∀ n k, 0 < k → k < q n → 2 / (q n : ℝ) ≤ ‖l ^ k - 1‖) ∧
      (∀ n, ‖l ^ q n - 1‖ ≤ 2 * Real.pi / q (n + 1)) ∧ ∀ n, 2 * q n ≤ q (n + 2) := by
  obtain ⟨a, ha⟩ := exists_angle hl
  have h0 : ∀ k : ℕ, 0 < k → e a k ≠ 0 := fun k hk h => by
    have := ha k
    rw [h] at this
    exact hirr k hk (by simpa using this)
  obtain ⟨q, hq0, hq⟩ := exists_seq h0
  have hmono : StrictMono q := strictMono_nat_of_lt_succ fun n => (hq n).1
  have hpos : ∀ n, 0 < q n := fun n => by
    have := hmono.monotone (Nat.zero_le n)
    omega
  have hmin := seq_min hq0 hq
  refine ⟨q, hmono, hpos, fun n k hk hkn => ?_, fun n => ?_, fun n => ?_⟩
  · cases n with
    | zero => omega
    | succ n =>
      have h1 := seq_lower h0 (hpos n) (hq n).1 (hq n).2.1
      have h2 := hmin n k hk hkn
      have h3 := (norm_pow_sub_one_bounds (ha k)).1
      have h4 : 2 / (q (n + 1) : ℝ) = 4 * (1 / (2 * q (n + 1) : ℝ)) := by
        rw [mul_one_div, mul_comm (2 : ℝ) (q (n + 1) : ℝ), ← div_div]
        ring
      linarith
  · refine (norm_pow_sub_one_bounds (ha (q n))).2.trans ?_
    rw [div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left (seq_upper (hpos n) (hq n).1 (hmin n)) (by positivity)
  · exact seq_growth h0 (hpos n) (hq n).1 (hq (n + 1)).1 (hq n).2.1 (hq (n + 1)).2.1 (hmin n)
      (hmin (n + 1))

/-! ### Weights -/

/-- `F` is a polynomial function of degree `< N` with coefficient norm sum at most `C`. -/
private def Rep (N : ℕ) (C : ℝ) (F : ℂ → ℂ) : Prop :=
  ∃ w : ℕ → ℂ, ∑ j ∈ Finset.range N, ‖w j‖ ≤ C ∧ ∀ x, F x = ∑ j ∈ Finset.range N, w j * x ^ j

/-- The constant function `1`. -/
private theorem rep_one : Rep 1 1 fun _ => 1 := ⟨fun _ => 1, by simp, by simp⟩

/-- The degree bound may be raised. -/
private theorem Rep.mono {N : ℕ} {C : ℝ} {F : ℂ → ℂ} (h : Rep N C F) (m : ℕ) : Rep (N + m) C F := by
  obtain ⟨w, hw, hF⟩ := h
  have h1 : ∀ j ∈ Finset.range N, (if j < N then w j else 0) = w j := fun j hj =>
    ite_eq_left (Finset.mem_range.1 hj)
  refine ⟨fun j => if j < N then w j else 0, ?_, fun x => ?_⟩
  · rw [Finset.sum_range_add, Finset.sum_congr rfl fun j hj => by beta_reduce; rw [h1 j hj]]
    simpa using hw
  · rw [Finset.sum_range_add, Finset.sum_congr rfl fun j hj => by beta_reduce; rw [h1 j hj]]
    simpa using hF x

/-- Multiplication by the variable. -/
private theorem Rep.shift {N : ℕ} {C : ℝ} {F : ℂ → ℂ} (h : Rep N C F) :
    Rep (N + 1) C fun x => x * F x := by
  obtain ⟨w, hw, hF⟩ := h
  refine ⟨fun j => if j = 0 then 0 else w (j - 1), ?_, fun x => ?_⟩
  · rw [Finset.sum_range_succ']
    simpa using hw
  · beta_reduce
    rw [Finset.sum_range_succ', hF x, Finset.mul_sum]
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false, Nat.add_sub_cancel, ite_true,
      zero_mul, add_zero]
    exact Finset.sum_congr rfl fun j _ => by ring

/-- Multiplication by a power of the variable. -/
private theorem Rep.shift_pow {N : ℕ} {C : ℝ} {F : ℂ → ℂ} (h : Rep N C F) (i : ℕ) :
    Rep (N + i) C fun x => x ^ i * F x := by
  induction i with
  | zero => simpa using h
  | succ i ih =>
    have := ih.shift
    simp only [← mul_assoc, ← pow_succ'] at this
    exact this

/-- Linear combinations. -/
private theorem Rep.sum {ι : Type*} (s : Finset ι) (c : ι → ℂ) {N : ℕ} {C : ℝ} {F : ι → ℂ → ℂ}
    (h : ∀ i ∈ s, Rep N C (F i)) :
    Rep N ((∑ i ∈ s, ‖c i‖) * C) fun x => ∑ i ∈ s, c i * F i x := by
  choose! w hw hF using h
  refine ⟨fun j => ∑ i ∈ s, c i * w i j, ?_, fun x => ?_⟩
  · calc ∑ j ∈ Finset.range N, ‖∑ i ∈ s, c i * w i j‖
        ≤ ∑ j ∈ Finset.range N, ∑ i ∈ s, ‖c i‖ * ‖w i j‖ :=
          Finset.sum_le_sum fun j _ => (norm_sum_le _ _).trans (le_of_eq (by simp))
      _ = ∑ i ∈ s, ‖c i‖ * ∑ j ∈ Finset.range N, ‖w i j‖ := by
          rw [Finset.sum_comm]; simp only [Finset.mul_sum]
      _ ≤ ∑ i ∈ s, ‖c i‖ * C :=
          Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hw i hi) (norm_nonneg _)
      _ = _ := by rw [Finset.sum_mul]
  · simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [hF i hi x, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring

/-- Rotation of the variable. -/
private theorem Rep.rotate {N : ℕ} {C : ℝ} {F : ℂ → ℂ} (h : Rep N C F) {a : ℂ} (ha : ‖a‖ = 1) :
    Rep N C fun x => F (a * x) := by
  obtain ⟨w, hw, hF⟩ := h
  refine ⟨fun j => w j * a ^ j, by simpa [ha] using hw, fun x => ?_⟩
  beta_reduce
  rw [hF]
  exact Finset.sum_congr rfl fun j _ => by rw [mul_pow, mul_assoc]

/-- The Fejér-like kernel: a power of a mean of powers. -/
private noncomputable def V (m B : ℕ) (x : ℂ) : ℂ := ((m : ℂ)⁻¹ * ∑ i ∈ Finset.range m, x ^ i) ^ B

/-- The kernel is a polynomial with coefficient norm sum at most one. -/
private theorem rep_V {m : ℕ} (hm : 0 < m) (B : ℕ) : Rep (1 + m * B) 1 (V m B) := by
  induction B with
  | zero =>
    have h : V m 0 = fun _ => 1 := funext fun x => pow_zero _
    rw [h]
    exact rep_one
  | succ B ih =>
    have h1 : ∀ i ∈ Finset.range m, Rep (1 + m * (B + 1)) 1 fun x => x ^ i * V m B x := by
      intro i hi
      have h2 := (ih.shift_pow i).mono (m - i)
      have h3 := Finset.mem_range.1 hi
      rwa [show 1 + m * B + i + (m - i) = 1 + m * (B + 1) by rw [mul_add]; omega] at h2
    have h2 := Rep.sum (Finset.range m) (fun _ => (m : ℂ)⁻¹) h1
    have hm' : (m : ℝ) ≠ 0 := by positivity
    have h3 : (∑ _i ∈ Finset.range m, ‖(m : ℂ)⁻¹‖) * 1 = 1 := by simp [hm']
    rw [h3] at h2
    convert h2 using 2 with x
    rw [V, pow_succ, ← V, mul_comm, mul_assoc, Finset.sum_mul, Finset.mul_sum]

/-- The kernel is one at one. -/
private theorem V_one {m : ℕ} (hm : 0 < m) (B : ℕ) : V m B 1 = 1 := by
  have : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  simp [V, this]

/-- The kernel is small away from one. -/
private theorem norm_V_le {q : ℕ} (hq : 0 < q) (B : ℕ) {x : ℂ} (hx : ‖x‖ = 1)
    (hx1 : 2 / (q : ℝ) ≤ ‖x - 1‖) : ‖V (4 * q) B x‖ ≤ (1 / 4) ^ B := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  rw [V, norm_pow]
  refine pow_le_pow_left₀ (norm_nonneg _) ?_ B
  have h1 : ‖∑ i ∈ Finset.range (4 * q), x ^ i‖ * ‖x - 1‖ ≤ 2 := by
    rw [← norm_mul, geom_sum_mul]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_pow, hx, one_pow, norm_one]; norm_num
  have h2 : ‖∑ i ∈ Finset.range (4 * q), x ^ i‖ ≤ q := by
    have h3 := (mul_le_mul_of_nonneg_left hx1 (norm_nonneg
      (∑ i ∈ Finset.range (4 * q), x ^ i))).trans h1
    rw [mul_div_assoc', div_le_iff₀ hq'] at h3
    linarith
  rw [norm_mul, norm_inv, norm_natCast, Nat.cast_mul, inv_mul_le_iff₀ (by positivity)]
  push_cast
  linarith

/-- Separation of two powers. -/
private theorem sep_powers {l : ℂ} (hl : ‖l‖ = 1) {q : ℕ}
    (hsep : ∀ k, 0 < k → k < q → 2 / (q : ℝ) ≤ ‖l ^ k - 1‖) {i k : ℕ} (hi : i < q) (hk : k < q)
    (hik : i ≠ k) : 2 / (q : ℝ) ≤ ‖(l ^ k)⁻¹ * l ^ i - 1‖ := by
  have hl0 : l ≠ 0 := norm_ne_zero_iff.1 (by rw [hl]; exact one_ne_zero)
  have h1 : ‖(l ^ k)⁻¹ * l ^ i - 1‖ = ‖l ^ i - l ^ k‖ := by
    have h2 : (l ^ k)⁻¹ * l ^ i - 1 = (l ^ k)⁻¹ * (l ^ i - l ^ k) := by
      rw [mul_sub, inv_mul_cancel₀ (pow_ne_zero _ hl0)]
    rw [h2, norm_mul, norm_inv, norm_pow, hl, one_pow, inv_one, one_mul]
  have h3 : ∀ a b : ℕ, a < b → ‖l ^ b - l ^ a‖ = ‖l ^ (b - a) - 1‖ := fun a b hab => by
    have h4 : l ^ b - l ^ a = l ^ a * (l ^ (b - a) - 1) := by
      rw [mul_sub, ← pow_add, Nat.add_sub_cancel' hab.le, mul_one]
    rw [h4, norm_mul, norm_pow, hl, one_pow, one_mul]
  rw [h1]
  rcases lt_or_gt_of_ne hik with h | h
  · rw [norm_sub_rev, h3 i k h]; exact hsep _ (by omega) (by omega)
  · rw [h3 k i h]; exact hsep _ (by omega) (by omega)

/-- A matrix with unit diagonal and tiny other entries is invertible, with a bound. -/
private theorem solve_near_one {q : ℕ} (M : Matrix (Fin q) (Fin q) ℂ) {r : ℝ} (hd : ∀ i, M i i = 1)
    (hr0 : 0 ≤ r) (hr : ∀ i k, i ≠ k → ‖M i k‖ ≤ r) (hqr : q * r ≤ 1 / 4) (i₀ : Fin q) :
    ∃ b : Fin q → ℂ, (∀ i, ∑ k, M i k * b k = if i = i₀ then 1 else 0) ∧ ∑ k, ‖b k‖ ≤ 2 := by
  have hdet : M.det ≠ 0 := by
    refine det_ne_zero_of_sum_row_lt_diag fun k => ?_
    rw [hd k, norm_one]
    calc ∑ j ∈ Finset.univ.erase k, ‖M k j‖ ≤ ∑ _j ∈ Finset.univ.erase k, r :=
          Finset.sum_le_sum fun j hj => hr k j (Finset.ne_of_mem_erase hj).symm
      _ ≤ ∑ _j : Fin q, r :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun _ _ _ => hr0
      _ = q * r := by simp
      _ < 1 := by linarith
  obtain ⟨b, hb⟩ := Matrix.mulVec_surjective_iff_isUnit.2
    ((Matrix.isUnit_iff_isUnit_det M).2 (isUnit_iff_ne_zero.2 hdet)) (Pi.single i₀ 1)
  have hb' : ∀ i, ∑ k, M i k * b k = if i = i₀ then 1 else 0 := fun i => by
    have := congrFun hb i
    rw [Pi.single_apply] at this
    exact this
  refine ⟨b, hb', ?_⟩
  have h1 : ∀ i, ‖b i‖ ≤ (if i = i₀ then 1 else 0) + r * ∑ k, ‖b k‖ := fun i => by
    have h2 : b i = (if i = i₀ then 1 else 0) - ∑ k ∈ Finset.univ.erase i, M i k * b k := by
      rw [← hb' i, ← Finset.add_sum_erase _ _ (Finset.mem_univ i), hd i]
      ring
    have h3 : ‖∑ k ∈ Finset.univ.erase i, M i k * b k‖ ≤ r * ∑ k, ‖b k‖ := by
      rw [Finset.mul_sum]
      calc ‖∑ k ∈ Finset.univ.erase i, M i k * b k‖
          ≤ ∑ k ∈ Finset.univ.erase i, r * ‖b k‖ := norm_sum_le_of_le _ fun k hk => by
            rw [norm_mul]
            exact mul_le_mul_of_nonneg_right (hr i k (Finset.ne_of_mem_erase hk).symm)
              (norm_nonneg _)
        _ ≤ ∑ k, r * ‖b k‖ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
            fun _ _ _ => by positivity
    calc ‖b i‖ = ‖(if i = i₀ then (1 : ℂ) else 0) - ∑ k ∈ Finset.univ.erase i, M i k * b k‖ := by
          rw [← h2]
      _ ≤ ‖(if i = i₀ then (1 : ℂ) else 0)‖ + _ := norm_sub_le _ _
      _ ≤ _ := by
        refine add_le_add (le_of_eq ?_) h3
        split_ifs <;> simp
  have h2 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => h1 i
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, ← mul_assoc, Finset.sum_ite_eq' Finset.univ i₀,
    ite_eq_left (Finset.mem_univ _)] at h2
  have h3 : 0 ≤ ∑ k, ‖b k‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  nlinarith

/-- The exponent used in the kernel. -/
private theorem exists_exponent {q : ℕ} (hq : 2 ≤ q) :
    ∃ B : ℕ, (q : ℝ) * (1 / 4) ^ B ≤ 1 / 4 ∧ (B : ℝ) ≤ Real.log q + 2 := by
  have hq' : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hlog : 0 ≤ Real.log q := Real.log_nonneg (by linarith)
  refine ⟨⌈Real.log q⌉₊ + 1, ?_, ?_⟩
  · have h1 : (q : ℝ) ≤ 4 ^ ⌈Real.log q⌉₊ := by
      calc (q : ℝ) = Real.exp (Real.log q) := (Real.exp_log (by linarith)).symm
        _ ≤ Real.exp ⌈Real.log q⌉₊ := Real.exp_le_exp.2 (Nat.le_ceil _)
        _ = Real.exp 1 ^ ⌈Real.log q⌉₊ := by rw [← Real.exp_nat_mul, mul_one]
        _ ≤ 4 ^ ⌈Real.log q⌉₊ := pow_le_pow_left₀ (Real.exp_pos _).le
            (by linarith [Real.exp_one_lt_d9]) _
    rw [pow_succ, ← mul_assoc, one_div_pow]
    have h2 : (q : ℝ) * (1 / 4 ^ ⌈Real.log q⌉₊) ≤ 1 := by
      rw [mul_one_div]; exact div_le_one_of_le₀ h1 (by positivity)
    linarith
  · push_cast
    linarith [(Nat.ceil_lt_add_one hlog).le]

/-- The weights. -/
private theorem exists_weights {l : ℂ} (hl : ‖l‖ = 1) {q : ℕ} (hq : 2 ≤ q)
    (hsep : ∀ k, 0 < k → k < q → 2 / (q : ℝ) ≤ ‖l ^ k - 1‖) :
    ∃ (N : ℕ) (w : ℕ → ℂ), (N : ℝ) ≤ 100 * q * (1 + Real.log q) ∧
      ∑ j ∈ Finset.range N, ‖w j‖ ≤ 2 ∧ ∑ j ∈ Finset.range N, w j = 1 ∧
      ∀ k, 0 < k → k < q → ∑ j ∈ Finset.range N, w j * l ^ (j * k) = 0 := by
  have hq0 : 0 < q := by omega
  have hq' : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hl0 : l ≠ 0 := norm_ne_zero_iff.1 (by rw [hl]; exact one_ne_zero)
  obtain ⟨B, hB, hB'⟩ := exists_exponent hq
  obtain ⟨b, hb, hb2⟩ := solve_near_one
    (Matrix.of fun i k : Fin q => V (4 * q) B ((l ^ (k : ℕ))⁻¹ * l ^ (i : ℕ))) (r := (1 / 4) ^ B)
    (fun i => by
      rw [Matrix.of_apply, inv_mul_cancel₀ (pow_ne_zero _ hl0), V_one (by omega)]) (by positivity)
    (fun i k hik => norm_V_le hq0 B (by simp [hl])
      (sep_powers hl hsep i.2 k.2 fun h => hik (Fin.ext h))) hB ⟨0, hq0⟩
  have hR := Rep.sum Finset.univ b fun (k : Fin q) _ =>
    (rep_V (m := 4 * q) (by omega) B).rotate (a := (l ^ (k : ℕ))⁻¹) (by simp [hl])
  obtain ⟨w, hw, hW⟩ := hR
  have key : ∀ i : ℕ, i < q → ∑ j ∈ Finset.range (1 + 4 * q * B), w j * (l ^ i) ^ j =
      if i = 0 then 1 else 0 := fun i hi => by
    rw [← hW]
    have := hb ⟨i, hi⟩
    simp only [Matrix.of_apply, Fin.mk.injEq] at this
    rw [← this]
    exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  refine ⟨1 + 4 * q * B, w, ?_, by linarith, ?_, fun k hk hkq => ?_⟩
  · have hlog : 0 ≤ Real.log q := Real.log_nonneg (by linarith)
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left hB' (by linarith : (0 : ℝ) ≤ 4 * q),
      mul_nonneg (by linarith : (0 : ℝ) ≤ q) hlog]
  · simpa using key 0 hq0
  · have := key k hkq
    rw [ite_eq_right hk.ne'] at this
    rw [← this]
    exact Finset.sum_congr rfl fun j _ => by rw [← pow_mul, mul_comm k j]

/-! ### Vanishing -/

/-- Functions that are `y ^ n` times an analytic germ at `0`. -/
private def G (n : ℕ) : Submodule ℂ (ℂ → ℂ) where
  carrier := {φ | ∃ g : ℂ → ℂ, AnalyticAt ℂ g 0 ∧ ∀ᶠ y in 𝓝 0, φ y = y ^ n * g y}
  add_mem' := by
    rintro φ ψ ⟨g, hg, hφ⟩ ⟨h, hh, hψ⟩
    refine ⟨fun y => g y + h y, hg.fun_add hh, ?_⟩
    filter_upwards [hφ, hψ] with y h1 h2
    rw [Pi.add_apply, h1, h2, mul_add]
  zero_mem' := ⟨fun _ => 0, analyticAt_const, by simp⟩
  smul_mem' := by
    rintro c φ ⟨g, hg, hφ⟩
    refine ⟨fun y => c * g y, analyticAt_const.fun_mul hg, ?_⟩
    filter_upwards [hφ] with y h1
    rw [Pi.smul_apply, h1, smul_eq_mul]
    ring

/-- An analytic germ vanishing at `0` is divisible by the variable. -/
private theorem exists_factor {g : ℂ → ℂ} (hg : AnalyticAt ℂ g 0) (h0 : g 0 = 0) :
    ∃ h : ℂ → ℂ, AnalyticAt ℂ h 0 ∧ h 0 = deriv g 0 ∧ ∀ y, g y = y * h y := by
  obtain ⟨p, hp⟩ := hg
  refine ⟨dslope g 0, ⟨_, hp.dslope_fslope⟩, dslope_same g 0, fun y => ?_⟩
  have := sub_smul_dslope g 0 y
  rw [sub_zero, h0, sub_zero, smul_eq_mul] at this
  exact this.symm

/-- The operator `φ ↦ l⁻¹ (φ ∘ f)`. -/
private noncomputable def U (l : ℂ) (f : ℂ → ℂ) : Module.End ℂ (ℂ → ℂ) where
  toFun φ := fun y => l⁻¹ * φ (f y)
  map_add' _ _ := funext fun _ => mul_add _ _ _
  map_smul' _ _ := funext fun _ => mul_left_comm _ _ _

/-- Powers of the operator applied to the identity. -/
private theorem U_pow_id (l : ℂ) (f : ℂ → ℂ) (j : ℕ) :
    ((U l f) ^ j) (fun y => y) = fun y => l⁻¹ ^ j * f^[j] y := by
  induction j with
  | zero => funext y; simp
  | succ j ih =>
    funext y
    rw [pow_succ', mul_apply_eq_comp, ih]
    change l⁻¹ * (l⁻¹ ^ j * f^[j] (f y)) = _
    rw [Function.iterate_succ_apply, pow_succ', mul_assoc]

section
variable {l : ℂ} {f : ℂ → ℂ}

/-- The operator keeps the order of vanishing, and acts on the leading coefficient. -/
private theorem U_apply_eq (hf : AnalyticAt ℂ f 0) (hf0 : f 0 = 0) (hf1 : deriv f 0 = l) {n : ℕ}
    {φ g : ℂ → ℂ} (hg : AnalyticAt ℂ g 0) (hφ : ∀ᶠ y in 𝓝 0, φ y = y ^ n * g y) :
    ∃ g' : ℂ → ℂ, AnalyticAt ℂ g' 0 ∧ g' 0 = l⁻¹ * (l ^ n * g 0) ∧
      ∀ᶠ y in 𝓝 0, U l f φ y = y ^ n * g' y := by
  obtain ⟨h, hh, hh0, hfh⟩ := exists_factor hf hf0
  have hg' : AnalyticAt ℂ g (f 0) := by rwa [hf0]
  refine ⟨fun y => l⁻¹ * (h y ^ n * g (f y)),
    analyticAt_const.fun_mul ((hh.fun_pow n).fun_mul (AnalyticAt.comp hg' hf)), ?_, ?_⟩
  · beta_reduce
    rw [hh0, hf1, hf0]
  · have h1 : Tendsto f (𝓝 0) (𝓝 0) := by simpa [hf0] using hf.continuousAt.tendsto
    filter_upwards [h1.eventually hφ] with y hy
    change l⁻¹ * φ (f y) = _
    rw [hy, hfh y, mul_pow]
    ring

/-- The operator preserves each `G n`. -/
private theorem U_mem (hf : AnalyticAt ℂ f 0) (hf0 : f 0 = 0) (hf1 : deriv f 0 = l) {n : ℕ}
    {φ : ℂ → ℂ} (hφ : φ ∈ G n) : U l f φ ∈ G n := by
  obtain ⟨g, hg, hφ⟩ := hφ
  obtain ⟨g', h1, -, h2⟩ := U_apply_eq hf hf0 hf1 hg hφ
  exact ⟨g', h1, h2⟩

/-- Polynomials in the operator preserve each `G n`. -/
private theorem aeval_U_mem (hf : AnalyticAt ℂ f 0) (hf0 : f 0 = 0) (hf1 : deriv f 0 = l) {n : ℕ}
    {φ : ℂ → ℂ} (hφ : φ ∈ G n) (R : Polynomial ℂ) : Polynomial.aeval (U l f) R φ ∈ G n := by
  have h1 : ∀ j : ℕ, ((U l f) ^ j) φ ∈ G n := fun j => by
    induction j with
    | zero => simpa using hφ
    | succ j ih => rw [pow_succ', mul_apply_eq_comp]; exact U_mem hf hf0 hf1 ih
  rw [Polynomial.aeval_eq_sum_range, LinearMap.sum_apply]
  exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (h1 j)

/-- The operator minus `l ^ k` raises the order `k + 1`. -/
private theorem U_sub_mem (hl : l ≠ 0) (hf : AnalyticAt ℂ f 0) (hf0 : f 0 = 0) (hf1 : deriv f 0 = l)
    {k : ℕ} {φ : ℂ → ℂ} (hφ : φ ∈ G (k + 1)) :
    Polynomial.aeval (U l f) (Polynomial.X - Polynomial.C (l ^ k)) φ ∈ G (k + 2) := by
  obtain ⟨g, hg, hφ⟩ := hφ
  obtain ⟨g', h1, h0, h2⟩ := U_apply_eq hf hf0 hf1 hg hφ
  obtain ⟨h, hh, -, hfac⟩ := exists_factor (h1.fun_sub (analyticAt_const.fun_mul hg))
    (show g' 0 - l ^ k * g 0 = 0 by
      rw [h0, pow_succ', mul_assoc, inv_mul_cancel_left₀ hl, sub_self])
  refine ⟨h, hh, ?_⟩
  filter_upwards [hφ, h2] with y h3 h4
  have h5 := hfac y
  rw [map_sub, Polynomial.aeval_X, Polynomial.aeval_C, LinearMap.sub_apply, Pi.sub_apply, h4,
    Module.algebraMap_end_apply, Pi.smul_apply, h3, smul_eq_mul]
  linear_combination y ^ (k + 1) * h5

/-- The product of the first `q` factors sends the identity into `G (q + 1)`. -/
private theorem prod_mem (hl : l ≠ 0) (hf : AnalyticAt ℂ f 0) (hf0 : f 0 = 0) (hf1 : deriv f 0 = l)
    (q : ℕ) : Polynomial.aeval (U l f)
      (∏ k ∈ Finset.range q, (Polynomial.X - Polynomial.C (l ^ k))) (fun y => y) ∈ G (q + 1) := by
  induction q with
  | zero => exact ⟨fun _ => 1, analyticAt_const, by simp⟩
  | succ q ih =>
    rw [Finset.prod_range_succ, mul_comm, map_mul, mul_apply_eq_comp]
    exact U_sub_mem hl hf hf0 hf1 ih

/-- Members of `G n` are `O(y ^ n)`. -/
private theorem isBigO_of_mem {n : ℕ} {φ : ℂ → ℂ} (hφ : φ ∈ G n) : φ =O[𝓝 0] fun y => y ^ n := by
  obtain ⟨g, hg, hφ⟩ := hφ
  have h1 : (fun y => y ^ n * g y) =O[𝓝 0] fun y => y ^ n * (1 : ℂ) :=
    (Asymptotics.isBigO_refl _ _).mul (hg.continuousAt.isBigO_one ℂ)
  simp only [mul_one] at h1
  exact (show φ =ᶠ[𝓝 0] _ from hφ).trans_isBigO h1

end

/-- The polynomial attached to the weights is divisible by the product of linear factors. -/
private theorem prod_dvd {l : ℂ} {q : ℕ} {W : Polynomial ℂ}
    (hw : ∀ k, 0 < k → k < q → W.eval (l ^ k) = 0)
    (hinj : ∀ i j : ℕ, i < q → j < q → l ^ i = l ^ j → i = j) :
    ∏ k ∈ Finset.range q, (Polynomial.X - Polynomial.C (l ^ k)) ∣ (Polynomial.X - 1) * W := by
  refine Finset.prod_dvd_of_coprime (fun i hi j hj hij => ?_) fun k hk => ?_
  · refine Polynomial.isCoprime_X_sub_C_of_isUnit_sub (isUnit_iff_ne_zero.2 (sub_ne_zero.2 ?_))
    exact fun h => hij (hinj i j (Finset.mem_range.1 hi) (Finset.mem_range.1 hj) h)
  · rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot, Polynomial.eval_mul]
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · simp
    · rw [hw k hk0 (Finset.mem_range.1 hk), mul_zero]

/-- The weighted Cesàro mean conjugates `f` to its linear part up to order `q + 1`. -/
private theorem vanish {l : ℂ} (hl : ‖l‖ = 1) {q N : ℕ} (hq : 0 < q) {w : ℕ → ℂ}
    (hw1 : ∑ j ∈ Finset.range N, w j = 1)
    (hw : ∀ k, 0 < k → k < q → ∑ j ∈ Finset.range N, w j * l ^ (j * k) = 0) {f : ℂ → ℂ}
    (hf : AnalyticAt ℂ f 0) (hf0 : f 0 = 0) (hf1 : deriv f 0 = l)
    (hinj : ∀ i j : ℕ, i < q → j < q → l ^ i = l ^ j → i = j) :
    (fun y => ∑ j ∈ Finset.range N, w j * (l⁻¹) ^ j * f^[j + 1] y -
      l * ∑ j ∈ Finset.range N, w j * (l⁻¹) ^ j * f^[j] y) =O[𝓝 0] fun y => y ^ (q + 1) := by
  have _ := hw1
  have _ := hq
  have hl0 : l ≠ 0 := norm_ne_zero_iff.1 (by rw [hl]; exact one_ne_zero)
  set W : Polynomial ℂ := ∑ j ∈ Finset.range N, Polynomial.C (w j) * Polynomial.X ^ j with hW
  have hW0 : ∀ k, 0 < k → k < q → W.eval (l ^ k) = 0 := fun k hk hkq => by
    rw [← hw k hk hkq, hW, Polynomial.eval_finsetSum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
      ← pow_mul, mul_comm k j]
  obtain ⟨R, hR⟩ := prod_dvd hW0 hinj
  have h1 := aeval_U_mem hf hf0 hf1 (prod_mem hl0 hf hf0 hf1 q) R
  rw [← mul_apply_eq_comp, ← map_mul, mul_comm R, ← hR] at h1
  have h2 := isBigO_of_mem (Submodule.smul_mem _ l h1)
  have hWU : ∀ y, Polynomial.aeval (U l f) W (fun y => y) y =
      ∑ j ∈ Finset.range N, w j * (l⁻¹ ^ j * f^[j] y) := fun y => by
    rw [hW, map_sum, LinearMap.sum_apply, Finset.sum_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X, mul_apply_eq_comp, U_pow_id,
      Module.algebraMap_end_apply, Pi.smul_apply, smul_eq_mul]
  refine h2.congr_left fun y => ?_
  rw [Pi.smul_apply, smul_eq_mul, map_mul, mul_apply_eq_comp, map_sub, Polynomial.aeval_X,
    map_one, LinearMap.sub_apply, Pi.sub_apply, one_apply_eq_self, hWU y]
  change l * (l⁻¹ * Polynomial.aeval (U l f) W (fun y => y) (f y) - _) = _
  rw [hWU, mul_sub, mul_inv_cancel_left₀ hl0]
  simp only [Function.iterate_succ_apply, mul_assoc]

end Cr.Levels
end

/-! ### Iterates of maps close to a rotation -/

section

open Set Metric Filter Topology Complex

namespace Cr.LinPart

/-- Iterates of a map close to a rotation stay close to the iterated rotation. -/
private theorem iter_near {f : ℂ → ℂ} {l : ℂ} (hl : ‖l‖ = 1) {ρ η : ℝ} (hη : 0 ≤ η)
    (hf : ∀ y ∈ ball (0 : ℂ) ρ, ‖f y - l * y‖ ≤ η * ‖y‖) {n : ℕ} {y : ℂ}
    (hy : (1 + η) ^ n * ‖y‖ < ρ) :
    ∀ j ≤ n, ‖f^[j] y - l ^ j * y‖ ≤ ((1 + η) ^ j - 1) * ‖y‖ ∧
      ‖f^[j] y‖ ≤ (1 + η) ^ j * ‖y‖ := by
  intro j
  induction j with
  | zero => intro _; simp
  | succ j ih =>
    intro hj
    obtain ⟨h1, h2⟩ := ih (by omega)
    have h3 : (1 + η) ^ j ≤ (1 + η) ^ n := pow_le_pow_right₀ (by linarith) (by omega)
    have h4 : f^[j] y ∈ ball (0 : ℂ) ρ := by
      rw [mem_ball_zero_iff]
      exact (h2.trans (mul_le_mul_of_nonneg_right h3 (norm_nonneg y))).trans_lt hy
    have h5 : f^[j + 1] y - l ^ (j + 1) * y =
        (f (f^[j] y) - l * f^[j] y) + l * (f^[j] y - l ^ j * y) := by
      rw [Function.iterate_succ_apply']; ring
    have h6 : ‖f^[j + 1] y - l ^ (j + 1) * y‖ ≤ ((1 + η) ^ (j + 1) - 1) * ‖y‖ := by
      rw [h5]
      calc _ ≤ η * ‖f^[j] y‖ + ‖l * (f^[j] y - l ^ j * y)‖ :=
            (norm_add_le _ _).trans (add_le_add_left (hf _ h4) _)
        _ ≤ η * ((1 + η) ^ j * ‖y‖) + ((1 + η) ^ j - 1) * ‖y‖ := by
            rw [norm_mul, hl, one_mul]
            exact add_le_add (mul_le_mul_of_nonneg_left h2 hη) h1
        _ = _ := by ring
    refine ⟨h6, ?_⟩
    calc ‖f^[j + 1] y‖ = ‖(f^[j + 1] y - l ^ (j + 1) * y) + l ^ (j + 1) * y‖ := by simp
      _ ≤ ((1 + η) ^ (j + 1) - 1) * ‖y‖ + ‖y‖ := by
        refine (norm_add_le _ _).trans (add_le_add h6 (le_of_eq ?_))
        rw [norm_mul, norm_pow, hl, one_pow, one_mul]
      _ = _ := by ring

/-- The iterates are holomorphic on a slightly smaller disc. -/
private theorem iter_diff {f : ℂ → ℂ} {l : ℂ} (hl : ‖l‖ = 1) {ρ η r : ℝ} (hη : 0 ≤ η)
    (hd : DifferentiableOn ℂ f (ball 0 ρ))
    (hf : ∀ y ∈ ball (0 : ℂ) ρ, ‖f y - l * y‖ ≤ η * ‖y‖) {n : ℕ}
    (hr : (1 + η) ^ n * r ≤ ρ) : ∀ j ≤ n, DifferentiableOn ℂ f^[j] (ball 0 r) := by
  intro j
  induction j with
  | zero => intro _; simpa using differentiableOn_id
  | succ j ih =>
    intro hj
    rw [Function.iterate_succ']
    refine hd.comp (ih (by omega)) fun y hy => ?_
    rw [mem_ball_zero_iff] at hy ⊢
    have hp : 0 < (1 + η) ^ n := pow_pos (by linarith) n
    have h0 : (1 + η) ^ n * ‖y‖ < ρ := (mul_lt_mul_of_pos_left hy hp).trans_le hr
    have h3 : (1 + η) ^ j ≤ (1 + η) ^ n := pow_le_pow_right₀ (by linarith) (by omega)
    exact ((iter_near hl hη hf h0 j (by omega)).2.trans
      (mul_le_mul_of_nonneg_right h3 (norm_nonneg y))).trans_lt h0

/-- A bounded holomorphic function is Lipschitz on a smaller disc. -/
private theorem lip_of_bound {g : ℂ → ℂ} {R r B t : ℝ} (hg : DifferentiableOn ℂ g (ball 0 R))
    (hB : ∀ y ∈ ball (0 : ℂ) R, ‖g y‖ ≤ B) (ht : 0 < t) (hr : r + t ≤ R) {x y : ℂ}
    (hx : x ∈ ball (0 : ℂ) r) (hy : y ∈ ball (0 : ℂ) r) : ‖g x - g y‖ ≤ B / t * ‖x - y‖ := by
  have h1 : ∀ z ∈ ball (0 : ℂ) r, closedBall z t ⊆ ball 0 R := fun z hz w hw => by
    rw [mem_ball_zero_iff] at hz ⊢
    rw [mem_closedBall, dist_eq_norm] at hw
    calc ‖w‖ = ‖(w - z) + z‖ := by simp
      _ ≤ ‖w - z‖ + ‖z‖ := norm_add_le _ _
      _ < R := by linarith
  refine Convex.norm_image_sub_le_of_norm_deriv_le (s := ball (0 : ℂ) r)
    (fun z hz => ?_) (fun z hz => ?_) (convex_ball _ _) hy hx
  · exact hg.differentiableAt (isOpen_ball.mem_nhds (h1 z hz (mem_closedBall_self ht.le)))
  · refine norm_deriv_le_of_forall_mem_sphere_norm_le ht
      ((hg.mono (h1 z hz)).diffContOnCl_ball subset_rfl) fun w hw => ?_
    exact hB w (h1 z hz (sphere_subset_closedBall hw))

/-- If `exp ∘ g` is close to `1` on a disc and `g 0 = 0` then `g` is small. -/
private theorem log_near {g : ℂ → ℂ} {r μ : ℝ} (hg : DifferentiableOn ℂ g (ball 0 r)) (h0 : g 0 = 0)
    (hμ : μ ≤ 1 / 2) (he : ∀ y ∈ ball (0 : ℂ) r, ‖exp (g y) - 1‖ ≤ μ) {y : ℂ}
    (hy : y ∈ ball (0 : ℂ) r) : ‖g y‖ ≤ 2 * μ := by
  have hr : 0 < r := pos_of_mem_ball hy
  have hs : ∀ z ∈ ball (0 : ℂ) r, exp (g z) ∈ slitPlane := fun z hz => by
    apply mem_slitPlane_of_norm_lt_one (z := exp (g z) - 1) _ |> fun h => by simpa using h
    exact (he z hz).trans_lt (by linarith)
  have hgd : ∀ z ∈ ball (0 : ℂ) r, HasDerivAt g (deriv g z) z := fun z hz =>
    (hg.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
  have hld : ∀ z ∈ ball (0 : ℂ) r, HasDerivAt (fun x => log (exp (g x))) (deriv g z) z :=
    fun z hz => by
      have h := ((hgd z hz).cexp).clog (hs z hz)
      rwa [mul_comm, mul_div_assoc, div_self (exp_ne_zero _), mul_one] at h
  have heq : EqOn (fun x => log (exp (g x))) g (ball 0 r) := by
    refine isOpen_ball.eqOn_of_deriv_eq (convex_ball (0 : ℂ) r).isPreconnected
      (fun z hz => (hld z hz).differentiableAt.differentiableWithinAt) hg
      (fun z hz => (hld z hz).deriv) (mem_ball_self hr) ?_
    simp [h0]
  have h1 := norm_log_one_add_half_le_self (z := exp (g y) - 1) ((he y hy).trans hμ)
  rw [add_sub_cancel] at h1
  have h2 : log (exp (g y)) = g y := heq hy
  rw [h2] at h1
  linarith [he y hy, norm_nonneg (exp (g y) - 1)]

/-- S1: the displacement `f^q y - y` is `y (l^q - 1) exp (L y)`. -/
private theorem exists_disp_log {f : ℂ → ℂ} {l : ℂ} (hl : ‖l‖ = 1) {ρ η r : ℝ} (hη : 0 ≤ η) {q : ℕ}
    (hd : DifferentiableOn ℂ f (ball 0 ρ)) (hf1 : HasDerivAt f l 0) (hr0 : 0 < r)
    (hf : ∀ y ∈ ball (0 : ℂ) ρ, ‖f y - l * y‖ ≤ η * ‖y‖) (hr : (1 + η) ^ q * r ≤ ρ)
    (h1 : ‖l ^ q - 1‖ + ((1 + η) ^ q - 1) ≤ 1) (hlq : l ^ q ≠ 1)
    (hnc : ∀ y ∈ ball (0 : ℂ) r, f^[q] y = y → y = 0) :
    ∃ L : ℂ → ℂ, DifferentiableOn ℂ L (ball 0 r) ∧ L 0 = 0 ∧
      (∀ y ∈ ball (0 : ℂ) r, f^[q] y - y = y * ((l ^ q - 1) * exp (L y))) ∧
      ∀ y ∈ ball (0 : ℂ) r, (L y).re ≤ Real.log (1 / ‖l ^ q - 1‖) := by
  have hε : l ^ q - 1 ≠ 0 := sub_ne_zero.2 hlq
  have hp : 0 < (1 + η) ^ q := pow_pos (by linarith) q
  have hρ : 0 < ρ := (mul_pos hp hr0).trans_le hr
  have hf0 : f 0 = 0 := by simpa using hf 0 (mem_ball_self hρ)
  have hT0 : f^[q] 0 = 0 := Function.iterate_fixed hf0 q
  have hT1 : HasDerivAt f^[q] (l ^ q) 0 := HasDerivAt.iterate 0 hf1 hf0 q
  have hTd : DifferentiableOn ℂ f^[q] (ball 0 r) := iter_diff hl hη hd hf hr q le_rfl
  have hsl : ∀ y, y * dslope f^[q] 0 y = f^[q] y := fun y => by
    have := sub_smul_dslope f^[q] 0 y
    simpa [hT0] using this
  have hd0 : dslope f^[q] 0 0 = l ^ q := by rw [dslope_same, hT1.deriv]
  have hgd : DifferentiableOn ℂ (fun y => (dslope f^[q] 0 y - 1) / (l ^ q - 1)) (ball 0 r) :=
    (((differentiableOn_dslope (ball_mem_nhds _ hr0)).2 hTd).sub_const 1).div_const _
  have hne : ∀ y ∈ ball (0 : ℂ) r, (dslope f^[q] 0 y - 1) / (l ^ q - 1) ≠ 0 := by
    intro y hy h
    rw [div_eq_zero_iff, or_iff_left hε, sub_eq_zero] at h
    have h2 := hnc y hy (by rw [← hsl y, h, mul_one])
    rw [h2, hd0] at h
    exact hlq h
  obtain ⟨L, hL, hL0, hLe⟩ :=
    MathlibExt.Analysis.Complex.exists_log_of_ne_zero_on_ball 0 r _ hgd hne 0
      (by rw [hd0, div_self hε, exp_zero]) (mem_ball_self hr0)
  have hmul : ∀ y ∈ ball (0 : ℂ) r, (l ^ q - 1) * exp (L y) = dslope f^[q] 0 y - 1 :=
    fun y hy => by rw [hLe y hy, mul_div_cancel₀ _ hε]
  refine ⟨L, hL, hL0, fun y hy => ?_, fun y hy => ?_⟩
  · rw [hmul y hy, ← hsl y]; ring
  · have h2 : ‖dslope f^[q] 0 y - l ^ q‖ ≤ (1 + η) ^ q - 1 := by
      rcases eq_or_ne y 0 with rfl | hy0
      · rw [hd0, sub_self, norm_zero]
        linarith [one_le_pow₀ (n := q) (show 1 ≤ 1 + η by linarith)]
      · have h3 := (iter_near hl hη hf ((mul_lt_mul_of_pos_left
          (mem_ball_zero_iff.1 hy) hp).trans_le hr) q le_rfl).1
        rw [← hsl y, show y * dslope f^[q] 0 y - l ^ q * y = (dslope f^[q] 0 y - l ^ q) * y by ring,
          norm_mul] at h3
        exact le_of_mul_le_mul_right h3 (norm_pos_iff.2 hy0)
    have h4 : ‖l ^ q - 1‖ * ‖exp (L y)‖ ≤ 1 := by
      rw [← norm_mul, hmul y hy]
      calc _ = ‖(l ^ q - 1) + (dslope f^[q] 0 y - l ^ q)‖ := by congr 1; ring
        _ ≤ 1 := (norm_add_le _ _).trans (by linarith)
    have h5 : Real.exp (L y).re ≤ 1 / ‖l ^ q - 1‖ := by
      rw [le_div_iff₀ (norm_pos_iff.2 hε), ← norm_exp, mul_comm]; exact h4
    exact (Real.le_log_iff_exp_le (one_div_pos.2 (norm_pos_iff.2 hε))).2 h5

end Cr.LinPart
end

/-! ### The logarithm of the displacement -/

section

open Set Metric Filter Topology Complex

namespace Cr.LinPart

/-- S2: commuting with `f` makes the logarithm of the displacement almost invariant under `f`. -/
private theorem disp_ratio {f L : ℂ → ℂ} {l ε : ℂ} {η K r : ℝ} {q : ℕ} (hl : ‖l‖ = 1)
    (hη2 : η ≤ 1 / 2) (hε : ε ≠ 0)
    (hf : ∀ y ∈ ball (0 : ℂ) r, ‖f y - l * y‖ ≤ η * ‖y‖)
    (hK : ∀ x ∈ ball (0 : ℂ) r, ∀ y ∈ ball (0 : ℂ) r,
      ‖(f x - l * x) - (f y - l * y)‖ ≤ K * ‖x - y‖)
    (hL : ∀ y ∈ ball (0 : ℂ) r, f^[q] y - y = y * (ε * exp (L y))) {y : ℂ}
    (hy : y ∈ ball (0 : ℂ) r) (hfy : f y ∈ ball (0 : ℂ) r) (hTy : f^[q] y ∈ ball (0 : ℂ) r)
    (hy0 : y ≠ 0) : ‖exp (L (f y) - L y) - 1‖ ≤ 2 * (η + K) := by
  have h1 := hL (f y) hfy
  have hcomm : f^[q] (f y) = f (f^[q] y) := by
    rw [← Function.iterate_succ_apply, Function.iterate_succ_apply']
  rw [hcomm] at h1
  have h2 := hL y hy
  have h3 := hK _ hTy _ hy
  have hE : ε * exp (L y) ≠ 0 := mul_ne_zero hε (exp_ne_zero _)
  have hX : exp (L (f y)) = exp (L (f y) - L y) * exp (L y) := by rw [← exp_add]; ring_nf
  set X := exp (L (f y) - L y)
  set E := ε * exp (L y)
  have h4 : f y * (X - 1) * E = (l * y - f y) * E +
      ((f (f^[q] y) - l * f^[q] y) - (f y - l * y)) := by
    have h5 : f y * (ε * exp (L (f y))) = f y * X * E := by rw [hX]; ring
    linear_combination -h5 - h1 + l * h2
  have h6 : ‖f y‖ * ‖X - 1‖ * ‖E‖ ≤ (η + K) * ‖y‖ * ‖E‖ := by
    rw [← norm_mul, ← norm_mul, h4]
    refine (norm_add_le _ _).trans ?_
    rw [h2, norm_mul] at h3
    rw [norm_mul, norm_sub_rev]
    have := mul_le_mul_of_nonneg_right (hf y hy) (norm_nonneg E)
    linarith
  have h7 := le_of_mul_le_mul_right h6 (norm_pos_iff.2 hE)
  have h8 : ‖y‖ ≤ ‖f y‖ + η * ‖y‖ := by
    calc ‖y‖ = ‖f y - (f y - l * y)‖ := by rw [sub_sub_cancel, norm_mul, hl, one_mul]
      _ ≤ _ := (norm_sub_le _ _).trans (add_le_add_right (hf y hy) _)
  have hy1 : 0 < ‖y‖ := norm_pos_iff.2 hy0
  have h9 : ‖y‖ / 2 ≤ ‖f y‖ := by nlinarith
  have h10 : ‖y‖ / 2 * ‖X - 1‖ ≤ (η + K) * ‖y‖ :=
    (mul_le_mul_of_nonneg_right h9 (norm_nonneg _)).trans h7
  refine le_of_mul_le_mul_left (a := ‖y‖ / 2) ?_ (by linarith)
  linarith

/-- Rotating `j` times changes an almost invariant function by at most `j κ`. -/
private theorem rot_near {L : ℂ → ℂ} {l : ℂ} (hl : ‖l‖ = 1) {R κ : ℝ}
    (h : ∀ y ∈ ball (0 : ℂ) R, ‖L (l * y) - L y‖ ≤ κ) (j : ℕ) :
    ∀ y ∈ ball (0 : ℂ) R, ‖L (l ^ j * y) - L y‖ ≤ j * κ := by
  induction j with
  | zero => intro y _; simp
  | succ j ih =>
    intro y hy
    have h1 : l ^ j * y ∈ ball (0 : ℂ) R := by
      rw [mem_ball_zero_iff] at hy ⊢
      rwa [norm_mul, norm_pow, hl, one_pow, one_mul]
    have h2 : L (l ^ (j + 1) * y) - L y =
        (L (l * (l ^ j * y)) - L (l ^ j * y)) + (L (l ^ j * y) - L y) := by
      rw [show l ^ (j + 1) * y = l * (l ^ j * y) by ring]; ring
    rw [h2]
    push_cast
    linarith [(norm_add_le _ _).trans (add_le_add (h _ h1) (ih y hy))]

/-- The weighted average of the rotated copies vanishes to order `q`. -/
private theorem avg_vanish {L : ℂ → ℂ} {l : ℂ} (hl : ‖l‖ = 1) (hL : AnalyticAt ℂ L 0)
    (hL0 : L 0 = 0)
    {q N : ℕ} {w : ℕ → ℂ}
    (hw : ∀ k, 0 < k → k < q → ∑ j ∈ Finset.range N, w j * l ^ (j * k) = 0) :
    (fun y => ∑ j ∈ Finset.range N, w j * L (l ^ j * y)) =O[𝓝 0] fun y => ‖y‖ ^ q := by
  obtain ⟨p, hp⟩ := hL
  have hO := hp.isBigO_sub_partialSum_pow q
  have hP : ∀ y, p.partialSum q y = ∑ k ∈ Finset.range q, y ^ k * p.coeff k := fun y => by
    simp [FormalMultilinearSeries.partialSum]
  have hc0 : p.coeff 0 = 0 := (hp.coeff_zero 1).trans hL0
  have hsum : ∀ y, ∑ j ∈ Finset.range N, w j * p.partialSum q (l ^ j * y) = 0 := fun y => by
    simp_rw [hP, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun k hk => ?_
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · simp [hc0]
    · have h1 := hw k hk0 (Finset.mem_range.1 hk)
      calc _ = ∑ j ∈ Finset.range N, (w j * l ^ (j * k)) * (y ^ k * p.coeff k) :=
            Finset.sum_congr rfl fun j _ => by rw [mul_pow, pow_mul]; ring
        _ = 0 := by rw [← Finset.sum_mul, h1, zero_mul]
  have hterm : ∀ j ∈ Finset.range N, (fun y => w j * (L (l ^ j * y) -
      p.partialSum q (l ^ j * y))) =O[𝓝 0] fun y => ‖y‖ ^ q := fun j _ => by
    refine Asymptotics.IsBigO.const_mul_left ?_ _
    have ht : Tendsto (fun y : ℂ => l ^ j * y) (𝓝 0) (𝓝 0) := by
      have : Continuous fun y : ℂ => l ^ j * y := by fun_prop
      simpa using this.tendsto 0
    have h2 := hO.comp_tendsto ht
    refine h2.congr (fun y => by simp) fun y => ?_
    simp [hl]
  refine (Asymptotics.IsBigO.sum hterm).congr_left fun y => ?_
  rw [Finset.sum_apply]
  simp_rw [mul_sub]
  rw [Finset.sum_sub_distrib, hsum, sub_zero]

/-- A bounded holomorphic function vanishing to order `m + 1` is small on a smaller disc. -/
private theorem schwarz_pow {g : ℂ → ℂ} {R B : ℝ} {m : ℕ} (hg : DifferentiableOn ℂ g (ball 0 R))
    (hB : ∀ y ∈ ball (0 : ℂ) R, ‖g y‖ ≤ B) (hO : g =O[𝓝 0] fun y => ‖y‖ ^ (m + 1)) {y : ℂ}
    (hy : y ∈ ball (0 : ℂ) R) : ‖g y‖ ≤ B * (‖y‖ / R) ^ (m + 1) := by
  have h0 : g 0 = 0 := by
    simpa using hO.eq_zero_imp.self_of_nhds (by simp)
  have ho : (fun y : ℂ => ‖y‖ ^ (m + 1)) =o[𝓝 0] fun y : ℂ => ‖y‖ ^ m :=
    Asymptotics.isLittleO_norm_pow_norm_pow (Nat.lt_succ_self m)
  have h := dist_le_mul_div_pow_of_mapsTo_ball_of_isLittleO (f := g) (c := 0) (R₂ := B) (n := m)
    hg (fun z hz => by simpa [h0] using hB z hz)
    (by simpa [h0] using hO.trans_isLittleO ho) hy
  simpa [h0] using h

/-- S3: an almost invariant bounded function vanishing at `0` is small. -/
private theorem small_of_rot {L : ℂ → ℂ} {l : ℂ} (hl : ‖l‖ = 1) {R B κ : ℝ} (hR : 0 < R)
    (hLd : DifferentiableOn ℂ L (ball 0 R)) (hL0 : L 0 = 0)
    (hB : ∀ y ∈ ball (0 : ℂ) R, ‖L y‖ ≤ B) (hκ : 0 ≤ κ)
    (h : ∀ y ∈ ball (0 : ℂ) R, ‖L (l * y) - L y‖ ≤ κ) {q N : ℕ} (hq : 0 < q) {w : ℕ → ℂ}
    (hw2 : ∑ j ∈ Finset.range N, ‖w j‖ ≤ 2) (hw1 : ∑ j ∈ Finset.range N, w j = 1)
    (hw : ∀ k, 0 < k → k < q → ∑ j ∈ Finset.range N, w j * l ^ (j * k) = 0) {y : ℂ}
    (hy : y ∈ ball (0 : ℂ) R) : ‖L y‖ ≤ 2 * N * κ + 2 * B * (‖y‖ / R) ^ q := by
  have hrot : ∀ j : ℕ, ∀ y ∈ ball (0 : ℂ) R, l ^ j * y ∈ ball (0 : ℂ) R := fun j y hy => by
    rw [mem_ball_zero_iff] at hy ⊢
    rwa [norm_mul, norm_pow, hl, one_pow, one_mul]
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB y hy)
  have hSd : DifferentiableOn ℂ (fun y => ∑ j ∈ Finset.range N, w j * L (l ^ j * y))
      (ball 0 R) := by
    refine DifferentiableOn.fun_sum fun j _ => DifferentiableOn.const_mul ?_ _
    exact hLd.comp (differentiableOn_id.const_mul _) (hrot j)
  have hSB : ∀ y ∈ ball (0 : ℂ) R, ‖∑ j ∈ Finset.range N, w j * L (l ^ j * y)‖ ≤ 2 * B :=
    fun y hy => by
      refine (norm_sum_le _ _).trans ?_
      calc _ ≤ ∑ j ∈ Finset.range N, ‖w j‖ * B := Finset.sum_le_sum fun j _ => by
            rw [norm_mul]
            exact mul_le_mul_of_nonneg_left (hB _ (hrot j y hy)) (norm_nonneg _)
        _ ≤ 2 * B := by rw [← Finset.sum_mul]; exact mul_le_mul_of_nonneg_right hw2 hB0
  obtain ⟨m, rfl⟩ : ∃ m, q = m + 1 := ⟨q - 1, by omega⟩
  have hO := avg_vanish hl (hLd.analyticAt (ball_mem_nhds _ hR)) hL0 hw
  have h1 := schwarz_pow hSd hSB hO hy
  have h2 : ‖L y - ∑ j ∈ Finset.range N, w j * L (l ^ j * y)‖ ≤ 2 * N * κ := by
    have h3 : L y - ∑ j ∈ Finset.range N, w j * L (l ^ j * y) =
        -∑ j ∈ Finset.range N, w j * (L (l ^ j * y) - L y) := by
      simp_rw [mul_sub]
      rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hw1]; ring
    rw [h3, norm_neg]
    refine (norm_sum_le _ _).trans ?_
    calc _ ≤ ∑ j ∈ Finset.range N, ‖w j‖ * (N * κ) := Finset.sum_le_sum fun j hj => by
          rw [norm_mul]
          refine mul_le_mul_of_nonneg_left ((rot_near hl h j y hy).trans ?_) (norm_nonneg _)
          exact mul_le_mul_of_nonneg_right
            (by exact_mod_cast (Finset.mem_range.1 hj).le) hκ
      _ ≤ 2 * (N * κ) := by
          rw [← Finset.sum_mul]; exact mul_le_mul_of_nonneg_right hw2 (by positivity)
      _ = _ := by ring
  calc ‖L y‖ = ‖(L y - ∑ j ∈ Finset.range N, w j * L (l ^ j * y)) +
        ∑ j ∈ Finset.range N, w j * L (l ^ j * y)‖ := by rw [sub_add_cancel]
    _ ≤ _ := (norm_add_le _ _).trans (add_le_add h2 h1)

end Cr.LinPart
end

/-! ### The displacement at a best approximation time -/

section

open Set Metric Filter Topology Complex

namespace Cr.LinPart

/-- A factor at most `1 + τ` keeps the disc of radius `x - τ` inside that of radius `x`. -/
private theorem grow_lt {G τ x a : ℝ} (hτ : 0 < τ) (hx : x ≤ 1) (hG : G ≤ 1 + τ) (ha : 0 ≤ a)
    (h : a < x - τ) : G * a < x := by
  nlinarith [mul_le_mul_of_nonneg_right hG ha]

/-- The same for the radii themselves. -/
private theorem grow_le {G τ x : ℝ} (hτ : 0 < τ) (hx : x ≤ 1) (hG : G ≤ 1 + τ) (h : 0 ≤ x - τ) :
    G * (x - τ) ≤ x := by
  nlinarith [mul_le_mul_of_nonneg_right hG h]

/-- S2, second half: the logarithm of the displacement is almost rotation invariant. -/
private theorem disp_rot {f L : ℂ → ℂ} {l ε : ℂ} {η τ ρ M : ℝ} {q : ℕ} (hl : ‖l‖ = 1) (hq : 0 < q)
    (hη : 0 ≤ η) (hη2 : η ≤ 1 / 2) (hε : ε ≠ 0) (hτ : 0 < τ) (hρ1 : ρ ≤ 1)
    (hρ : 0 < ρ - 5 * τ) (hM : 0 < M) (hG : (1 + η) ^ q ≤ 1 + τ)
    (hμ : 2 * (η + η / τ) ≤ 1 / 2)
    (hd : DifferentiableOn ℂ f (ball 0 ρ))
    (hf : ∀ y ∈ ball (0 : ℂ) ρ, ‖f y - l * y‖ ≤ η * ‖y‖)
    (hLd : DifferentiableOn ℂ L (ball 0 (ρ - τ)))
    (hL : ∀ y ∈ ball (0 : ℂ) (ρ - τ), f^[q] y - y = y * (ε * exp (L y)))
    (hB : ∀ y ∈ ball (0 : ℂ) (ρ - 2 * τ), ‖L y‖ ≤ 2 * M / τ) {y : ℂ}
    (hy : y ∈ ball (0 : ℂ) (ρ - 4 * τ)) :
    ‖L (l * y) - L y‖ ≤ 2 * (2 * (η + η / τ)) + 2 * M / τ / τ * η := by
  have hsub : ∀ {a b : ℝ}, a ≤ b → ball (0 : ℂ) a ⊆ ball 0 b := fun h => ball_subset_ball h
  have hG1 : 1 + η ≤ 1 + τ := le_trans (le_self_pow₀ (by linarith) hq.ne') hG
  have hstep : ∀ {x : ℝ} {z : ℂ}, x ≤ ρ → z ∈ ball (0 : ℂ) (x - τ) →
      f z ∈ ball (0 : ℂ) x ∧ f^[q] z ∈ ball (0 : ℂ) x := fun {x z} hx hz => by
    rw [mem_ball_zero_iff] at hz
    have h1 := grow_lt hτ (hx.trans hρ1) hG (norm_nonneg z) hz
    have h2 := grow_lt hτ (hx.trans hρ1) hG1 (norm_nonneg z) hz
    have h3 := iter_near hl hη hf (h1.trans_le hx)
    rw [mem_ball_zero_iff, mem_ball_zero_iff]
    refine ⟨?_, (h3 q le_rfl).2.trans_lt h1⟩
    simpa using (h3 1 hq).2.trans_lt (by simpa using h2)
  have hK : ∀ x ∈ ball (0 : ℂ) (ρ - τ), ∀ y ∈ ball (0 : ℂ) (ρ - τ),
      ‖(f x - l * x) - (f y - l * y)‖ ≤ η / τ * ‖x - y‖ := fun x hx y hy => by
    refine lip_of_bound (g := fun x => f x - l * x) (R := ρ) (hd.sub (by fun_prop))
      (fun z hz => ?_) hτ (by linarith) hx hy
    refine (hf z hz).trans (mul_le_of_le_one_right hη ?_)
    exact (mem_ball_zero_iff.1 hz).le.trans hρ1
  have hρτ : ρ - 2 * τ = (ρ - τ) - τ := by ring
  have hg : ∀ z ∈ ball (0 : ℂ) (ρ - 2 * τ), ‖L (f z) - L z‖ ≤ 2 * (2 * (η + η / τ)) := by
    intro z hz
    have hf0 : f 0 = 0 := by simpa using hf 0 (mem_ball_self (by linarith))
    refine log_near (g := fun z => L (f z) - L z) (r := ρ - 2 * τ) ?_ (by simp [hf0]) hμ
      (fun x hx => ?_) hz
    · refine (hLd.comp (hd.mono (hsub (by linarith))) fun x hx => ?_).sub
        (hLd.mono (hsub (by linarith)))
      exact (hstep (by linarith) (hρτ ▸ hx)).1
    · rcases eq_or_ne x 0 with rfl | hx0
      · simp only [hf0, sub_self, exp_zero, norm_zero]; positivity
      · obtain ⟨h1, h2⟩ := hstep (x := ρ - τ) (by linarith) (hρτ ▸ hx)
        exact disp_ratio hl hη2 hε (fun z hz => hf z (hsub (by linarith) hz)) hK hL
          (hsub (by linarith) hx) h1 h2 hx0
  have hy4 := mem_ball_zero_iff.1 hy
  have hly : l * y ∈ ball (0 : ℂ) (ρ - 3 * τ) := by
    rw [mem_ball_zero_iff, norm_mul, hl, one_mul]; linarith
  have hfy : f y ∈ ball (0 : ℂ) (ρ - 3 * τ) :=
    (hstep (by linarith) (by convert hy using 2; ring)).1
  have h1 := lip_of_bound (hLd.mono (hsub (by linarith))) hB hτ
    (show (ρ - 3 * τ) + τ ≤ ρ - 2 * τ by linarith) hly hfy
  have h2 : ‖l * y - f y‖ ≤ η := by
    rw [norm_sub_rev]
    exact (hf y (hsub (by linarith) hy)).trans (mul_le_of_le_one_right hη (by linarith))
  have h3 := hg y (hsub (by linarith) hy)
  have h4 : 2 * M / τ / τ * ‖l * y - f y‖ ≤ 2 * M / τ / τ * η :=
    mul_le_mul_of_nonneg_left h2 (by positivity)
  calc ‖L (l * y) - L y‖ = ‖(L (f y) - L y) + (L (l * y) - L (f y))‖ := by congr 1; ring
    _ ≤ _ := (norm_add_le _ _).trans (add_le_add h3 (h1.trans h4))

/-- S1 to S3 together: `f^q` is close to `l^q` with an error proportional to `‖l^q - 1‖`. -/
private theorem disp_small {f : ℂ → ℂ} {l : ℂ} {η τ ρ M δ : ℝ} {q N : ℕ} (hl : ‖l‖ = 1) (hq : 0 < q)
    (hη : 0 ≤ η) (hη2 : η ≤ 1 / 2) (hlq : l ^ q ≠ 1) (hτ : 0 < τ) (hρ1 : ρ ≤ 1)
    (hρ : 0 < ρ - 5 * τ) (hM : 0 < M) (hG : (1 + η) ^ q ≤ 1 + τ)
    (hμ : 2 * (η + η / τ) ≤ 1 / 2) (hετ : ‖l ^ q - 1‖ + τ ≤ 1)
    (hlog : Real.log (1 / ‖l ^ q - 1‖) ≤ M)
    (hd : DifferentiableOn ℂ f (ball 0 ρ)) (hf1 : HasDerivAt f l 0)
    (hf : ∀ y ∈ ball (0 : ℂ) ρ, ‖f y - l * y‖ ≤ η * ‖y‖)
    (hnc : ∀ y ∈ ball (0 : ℂ) (ρ - τ), f^[q] y = y → y = 0) {w : ℕ → ℂ}
    (hw2 : ∑ j ∈ Finset.range N, ‖w j‖ ≤ 2) (hw1 : ∑ j ∈ Finset.range N, w j = 1)
    (hw : ∀ k, 0 < k → k < q → ∑ j ∈ Finset.range N, w j * l ^ (j * k) = 0)
    (hδ : 2 * N * (2 * (2 * (η + η / τ)) + 2 * M / τ / τ * η) +
      2 * (2 * M / τ) * (1 - τ) ^ q ≤ δ) (hδ1 : δ ≤ 1) {y : ℂ}
    (hy : y ∈ ball (0 : ℂ) (ρ - 5 * τ)) :
    ‖f^[q] y - l ^ q * y‖ ≤ 2 * δ * ‖l ^ q - 1‖ * ‖y‖ := by
  obtain ⟨L, hLd, hL0, hL, hLre⟩ := exists_disp_log hl hη hd hf1 (show 0 < ρ - τ by linarith) hf
    (grow_le hτ hρ1 hG (by linarith)) (by linarith) hlq hnc
  have hB : ∀ y ∈ ball (0 : ℂ) (ρ - 2 * τ), ‖L y‖ ≤ 2 * M / τ := fun z hz => by
    rw [mem_ball_zero_iff] at hz
    have h1 := borelCaratheodory_zero hM hLd (fun x hx => (hLre x hx).trans hlog)
      (by linarith) (mem_ball_zero_iff.2 (show ‖z‖ < ρ - τ by linarith)) hL0
    refine h1.trans (div_le_div₀ (by positivity) ?_ hτ (by linarith))
    exact mul_le_of_le_one_right (by positivity) (by linarith)
  have hrot : ∀ y ∈ ball (0 : ℂ) (ρ - 4 * τ), ‖L (l * y) - L y‖ ≤ _ := fun y hy =>
    disp_rot hl hq hη hη2 (sub_ne_zero.2 hlq) hτ hρ1 hρ hM hG hμ hd hf hLd hL hB hy
  have hsub : ball (0 : ℂ) (ρ - 4 * τ) ⊆ ball 0 (ρ - 2 * τ) := ball_subset_ball (by linarith)
  have hsub' : ball (0 : ℂ) (ρ - 5 * τ) ⊆ ball 0 (ρ - 4 * τ) := ball_subset_ball (by linarith)
  have hsub1 : ball (0 : ℂ) (ρ - 2 * τ) ⊆ ball 0 (ρ - τ) := ball_subset_ball (by linarith)
  have hyn := mem_ball_zero_iff.1 hy
  have hr4 : 0 < ρ - 4 * τ := by linarith
  have h1 := small_of_rot hl hr4 (hLd.mono (hsub.trans hsub1)) hL0 (fun z hz => hB z (hsub hz))
    (by positivity) hrot hq hw2 hw1 hw (hsub' hy)
  have h2 : (‖y‖ / (ρ - 4 * τ)) ^ q ≤ (1 - τ) ^ q := by
    refine pow_le_pow_left₀ (by positivity) ?_ q
    rw [div_le_iff₀ hr4]
    nlinarith
  have h3 : ‖L y‖ ≤ δ :=
    (h1.trans (add_le_add_right (mul_le_mul_of_nonneg_left h2 (by positivity)) _)).trans hδ
  have h4 : f^[q] y - l ^ q * y = y * ((l ^ q - 1) * (exp (L y) - 1)) := by
    linear_combination hL y (hsub1 (hsub (hsub' hy)))
  rw [h4, norm_mul, norm_mul]
  have h5 : ‖exp (L y) - 1‖ ≤ 2 * δ :=
    (norm_exp_sub_one_le (h3.trans hδ1)).trans (by linarith)
  calc _ ≤ ‖y‖ * (‖l ^ q - 1‖ * (2 * δ)) := by gcongr
    _ = _ := by ring

end Cr.LinPart
end

/-! ### Averages of iterates as coordinates -/

section

open Set Metric Filter Topology Complex

namespace Cr.LinPart

/-- S4: long orbits, controlled through `f^q`. -/
private theorem iter_long {f : ℂ → ℂ} {l : ℂ} {η η' ρ r : ℝ} {q m : ℕ} (hl : ‖l‖ = 1) (hq : 0 < q)
    (hη : 0 ≤ η) (hη' : 0 ≤ η') (hr : r ≤ ρ)
    (hf : ∀ y ∈ ball (0 : ℂ) ρ, ‖f y - l * y‖ ≤ η * ‖y‖)
    (hT : ∀ y ∈ ball (0 : ℂ) r, ‖f^[q] y - l ^ q * y‖ ≤ η' * ‖y‖) {y : ℂ}
    (hy : (1 + η) ^ q * (1 + η') ^ m * ‖y‖ < r) {j : ℕ} (hj : j ≤ m * q) :
    ‖f^[j] y - l ^ j * y‖ ≤ ((1 + η) ^ q * (1 + η') ^ m - 1) * ‖y‖ := by
  have hG : 1 ≤ (1 + η) ^ q := one_le_pow₀ (by linarith)
  have hG' : 1 ≤ (1 + η') ^ m := one_le_pow₀ (by linarith)
  have hlq : ‖l ^ q‖ = 1 := by rw [norm_pow, hl, one_pow]
  have hy' : (1 + η') ^ m * ‖y‖ < r := by
    refine lt_of_le_of_lt ?_ hy
    rw [mul_assoc]
    exact le_mul_of_one_le_left (by positivity) hG
  have hjm : j / q ≤ m := Nat.div_le_of_le_mul (by rwa [mul_comm] at hj)
  obtain ⟨h1, h2⟩ := iter_near hlq hη' hT hy' (j / q) hjm
  have h0 : (1 + η') ^ (j / q) ≤ (1 + η') ^ m := pow_le_pow_right₀ (by linarith) hjm
  set z := (f^[q])^[j / q] y with hz
  have hzn : ‖z‖ ≤ (1 + η') ^ m * ‖y‖ :=
    h2.trans (mul_le_mul_of_nonneg_right h0 (norm_nonneg _))
  have h3 : (1 + η) ^ q * ‖z‖ < ρ := by
    refine lt_of_le_of_lt ?_ (hy.trans_le hr)
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hzn (by positivity)
  have h4 := (iter_near hl hη hf h3 (j % q) (Nat.mod_lt j hq).le).1
  have h5 : (1 + η) ^ (j % q) ≤ (1 + η) ^ q :=
    pow_le_pow_right₀ (by linarith) (Nat.mod_lt j hq).le
  have h6 : f^[j] y = f^[j % q] z := by
    rw [hz, ← Function.iterate_mul, ← Function.iterate_add_apply, Nat.mod_add_div]
  have h7 : l ^ j = l ^ (j % q) * (l ^ q) ^ (j / q) := by
    rw [← pow_mul, ← pow_add, Nat.mod_add_div]
  rw [h6, h7]
  calc _ = ‖(f^[j % q] z - l ^ (j % q) * z) + l ^ (j % q) * (z - (l ^ q) ^ (j / q) * y)‖ := by
        congr 1; ring
    _ ≤ ((1 + η) ^ q - 1) * ((1 + η') ^ m * ‖y‖) + ((1 + η') ^ m - 1) * ‖y‖ := by
        refine (norm_add_le _ _).trans (add_le_add (h4.trans ?_) ?_)
        · exact mul_le_mul (by linarith) hzn (norm_nonneg _) (by linarith)
        · rw [norm_mul, norm_pow, hl, one_pow, one_mul]
          exact h1.trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
    _ = _ := by ring

/-- The averaged coordinate. -/
private noncomputable def psi (w : ℕ → ℂ) (l : ℂ) (f : ℂ → ℂ) (N : ℕ) (y : ℂ) : ℂ :=
  ∑ j ∈ Finset.range N, w j * (l⁻¹) ^ j * f^[j] y

/-- S5: the averaged coordinate is close to the identity. -/
private theorem psi_near {f : ℂ → ℂ} {l : ℂ} (hl : ‖l‖ = 1) {N : ℕ} {w : ℕ → ℂ} {Δ : ℝ} (hΔ : 0 ≤ Δ)
    (hw2 : ∑ j ∈ Finset.range N, ‖w j‖ ≤ 2) (hw1 : ∑ j ∈ Finset.range N, w j = 1) {y : ℂ}
    (h : ∀ j < N, ‖f^[j] y - l ^ j * y‖ ≤ Δ * ‖y‖) : ‖psi w l f N y - y‖ ≤ 2 * Δ * ‖y‖ := by
  have hl0 : l ≠ 0 := norm_ne_zero_iff.1 (by rw [hl]; exact one_ne_zero)
  have h1 : psi w l f N y - y =
      ∑ j ∈ Finset.range N, w j * (l⁻¹) ^ j * (f^[j] y - l ^ j * y) := by
    simp_rw [mul_sub]
    rw [Finset.sum_sub_distrib, psi]
    congr 1
    calc y = ∑ j ∈ Finset.range N, w j * y := by rw [← Finset.sum_mul, hw1, one_mul]
      _ = _ := Finset.sum_congr rfl fun j _ => by
        rw [show w j * l⁻¹ ^ j * (l ^ j * y) = w j * y * (l⁻¹ * l) ^ j by rw [mul_pow]; ring,
          inv_mul_cancel₀ hl0, one_pow, mul_one]
  rw [h1]
  refine (norm_sum_le _ _).trans ?_
  calc _ ≤ ∑ j ∈ Finset.range N, ‖w j‖ * (Δ * ‖y‖) := Finset.sum_le_sum fun j hj => by
        rw [norm_mul, norm_mul, norm_pow, norm_inv, hl, inv_one, one_pow, mul_one]
        exact mul_le_mul_of_nonneg_left (h j (Finset.mem_range.1 hj)) (norm_nonneg _)
    _ ≤ 2 * (Δ * ‖y‖) := by
        rw [← Finset.sum_mul]; exact mul_le_mul_of_nonneg_right hw2 (by positivity)
    _ = _ := by ring

/-- The averaged coordinate has derivative `1` at `0`. -/
private theorem psi_deriv {f : ℂ → ℂ} {l : ℂ} (hl : ‖l‖ = 1) {N : ℕ} {w : ℕ → ℂ}
    (hw1 : ∑ j ∈ Finset.range N, w j = 1) (hf0 : f 0 = 0) (hf1 : HasDerivAt f l 0) :
    HasDerivAt (psi w l f N) 1 0 := by
  have hl0 : l ≠ 0 := norm_ne_zero_iff.1 (by rw [hl]; exact one_ne_zero)
  have h := HasDerivAt.fun_sum (u := Finset.range N) (x := (0 : ℂ))
    (A := fun j y => w j * (l⁻¹) ^ j * f^[j] y) (A' := fun j => w j * (l⁻¹) ^ j * l ^ j)
    fun j _ => (HasDerivAt.iterate 0 hf1 hf0 j).const_mul _
  have h2 : ∑ j ∈ Finset.range N, w j * (l⁻¹) ^ j * l ^ j = 1 := by
    rw [← hw1]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_assoc, ← mul_pow, inv_mul_cancel₀ hl0, one_pow, mul_one]
  rw [h2] at h
  exact h

/-- S5: the averaged coordinate almost conjugates `f` to the rotation. -/
private theorem psi_err {f : ℂ → ℂ} {l : ℂ} (hl : ‖l‖ = 1) (hirr : ∀ q : ℕ, 0 < q → l ^ q ≠ 1)
    {q N : ℕ} {w : ℕ → ℂ} {r τ : ℝ} (hq : 0 < q) (hr1 : r ≤ 1) (hr : 1 / 2 ≤ r) (hτ : 0 < τ)
    (hτ1 : τ ≤ 1)
    (hw2 : ∑ j ∈ Finset.range N, ‖w j‖ ≤ 2) (hw1 : ∑ j ∈ Finset.range N, w j = 1)
    (hw : ∀ k, 0 < k → k < q → ∑ j ∈ Finset.range N, w j * l ^ (j * k) = 0)
    (hd : ∀ j ≤ N, DifferentiableOn ℂ f^[j] (ball 0 r)) (hf0 : f 0 = 0)
    (hfa : AnalyticAt ℂ f 0) (hf1 : HasDerivAt f l 0)
    (hb : ∀ y ∈ ball (0 : ℂ) r, ∀ j ≤ N, ‖f^[j] y‖ ≤ 2) {y : ℂ}
    (hy : y ∈ ball (0 : ℂ) (r - τ)) :
    ‖psi w l f N (f y) - l * psi w l f N y‖ ≤ 16 * (1 - τ) ^ q * ‖y‖ := by
  have hinj : ∀ i j : ℕ, i < q → j < q → l ^ i = l ^ j → i = j := by
    have key : ∀ i j : ℕ, i < j → l ^ i ≠ l ^ j := fun i j hij h => by
      have hl0 : l ≠ 0 := norm_ne_zero_iff.1 (by rw [hl]; exact one_ne_zero)
      refine hirr (j - i) (by omega) (mul_left_cancel₀ (pow_ne_zero i hl0) ?_)
      rw [← pow_add, Nat.add_sub_cancel' hij.le, h, mul_one]
    intro i j _ _ h
    rcases lt_trichotomy i j with h1 | h1 | h1
    · exact absurd h (key i j h1)
    · exact h1
    · exact absurd h.symm (key j i h1)
  have hO := Cr.Levels.vanish hl hq hw1 hw hfa hf0 hf1.deriv hinj
  set g : ℂ → ℂ := fun y => ∑ j ∈ Finset.range N, w j * (l⁻¹) ^ j * f^[j + 1] y -
      l * ∑ j ∈ Finset.range N, w j * (l⁻¹) ^ j * f^[j] y with hg
  have hgy : psi w l f N (f y) - l * psi w l f N y = g y := by
    simp only [hg, psi, Function.iterate_succ_apply]
  have hgd : DifferentiableOn ℂ g (ball 0 r) := by
    refine DifferentiableOn.sub (DifferentiableOn.fun_sum fun j hj => ?_)
      (DifferentiableOn.const_mul (DifferentiableOn.fun_sum fun j hj => ?_) _)
    · exact (hd _ (Finset.mem_range.1 hj)).const_mul _
    · exact (hd _ (Finset.mem_range.1 hj).le).const_mul _
  have hs : ∀ u : ℕ → ℂ, (∀ j < N, ‖u j‖ ≤ 2) →
      ‖∑ j ∈ Finset.range N, w j * (l⁻¹) ^ j * u j‖ ≤ 4 := fun u hu => by
    refine (norm_sum_le _ _).trans ?_
    calc _ ≤ ∑ j ∈ Finset.range N, ‖w j‖ * 2 := Finset.sum_le_sum fun j hj => by
          rw [norm_mul, norm_mul, norm_pow, norm_inv, hl, inv_one, one_pow, mul_one]
          exact mul_le_mul_of_nonneg_left (hu j (Finset.mem_range.1 hj)) (norm_nonneg _)
      _ ≤ 4 := by rw [← Finset.sum_mul]; linarith
  have hgB : ∀ z ∈ ball (0 : ℂ) r, ‖g z‖ ≤ 8 := fun z hz => by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, hl, one_mul]
    linarith [hs (fun j => f^[j + 1] z) fun j hj => hb z hz (j + 1) hj,
      hs (fun j => f^[j] z) fun j hj => hb z hz j hj.le]
  have hyn := mem_ball_zero_iff.1 hy
  have hr0 : 0 < r := by linarith
  have h1 := schwarz_pow (m := q) hgd hgB (hO.trans (Asymptotics.isBigO_of_le _ fun y => by simp))
    (ball_subset_ball (by linarith) hy)
  have h2 : ‖y‖ / r ≤ 1 - τ := by rw [div_le_iff₀ hr0]; nlinarith
  have h3 : ‖y‖ / r ≤ 2 * ‖y‖ := by
    rw [div_le_iff₀ hr0]; nlinarith [norm_nonneg y]
  rw [hgy]
  calc ‖g y‖ ≤ 8 * ((‖y‖ / r) ^ q * (‖y‖ / r)) := by rw [← pow_succ]; exact h1
    _ ≤ 8 * ((1 - τ) ^ q * (2 * ‖y‖)) := by
        have := pow_le_pow_left₀ (show 0 ≤ ‖y‖ / r by positivity) h2 q
        have h4 : 0 ≤ (1 - τ) ^ q := pow_nonneg (by linarith) q
        gcongr
    _ = _ := by ring

/-- S6: a map close to the identity is invertible on a slightly smaller disc. -/
private theorem near_id_inverse {ψ : ℂ → ℂ} {R τ θ : ℝ} (hd : DifferentiableOn ℂ ψ (ball 0 R))
    (h : ∀ y ∈ ball (0 : ℂ) R, ‖ψ y - y‖ ≤ θ * ‖y‖) (h1 : HasDerivAt ψ 1 0) (hθ : 0 ≤ θ)
    (hτ : 0 < τ) (hτ1 : τ ≤ 1) (hR : R ≤ 1) (hR3 : 0 < R - 3 * τ) (hθτ : 2 * θ ≤ τ ^ 2) :
    ∃ φ : ℂ → ℂ, DifferentiableOn ℂ φ (ball 0 (R - 3 * τ)) ∧ φ 0 = 0 ∧ HasDerivAt φ 1 0 ∧
      (∀ x ∈ ball (0 : ℂ) (R - 3 * τ), φ x ∈ ball (0 : ℂ) (R - 2 * τ) ∧ ψ (φ x) = x ∧
        ‖φ x‖ ≤ 2 * ‖x‖) ∧ ∀ u ∈ ball (0 : ℂ) (R - τ), φ (ψ u) = u := by
  have hψ0 : ψ 0 = 0 := by simpa using h 0 (mem_ball_self (by linarith))
  have hc : θ / τ ≤ τ / 2 := by rw [div_le_iff₀ hτ]; nlinarith
  have hlip : ∀ x ∈ ball (0 : ℂ) (R - τ), ∀ y ∈ ball (0 : ℂ) (R - τ),
      ‖(ψ x - x) - (ψ y - y)‖ ≤ τ / 2 * ‖x - y‖ := fun x hx y hy => by
    refine (lip_of_bound (g := fun x => ψ x - x) (R := R) (B := θ) (hd.sub (by fun_prop))
      (fun z hz => ?_) hτ (by linarith) hx hy).trans
      (mul_le_mul_of_nonneg_right hc (norm_nonneg _))
    exact (h z hz).trans (mul_le_of_le_one_right hθ ((mem_ball_zero_iff.1 hz).le.trans hR))
  have hinj : InjOn ψ (ball 0 (R - τ)) := fun x hx y hy hxy => by
    have h2 := hlip x hx y hy
    rw [hxy, show ψ y - x - (ψ y - y) = -(x - y) by ring, norm_neg] at h2
    have h3 : ‖x - y‖ ≤ 0 := by nlinarith [norm_nonneg (x - y)]
    exact sub_eq_zero.1 (norm_le_zero_iff.1 h3)
  have hsurj : ∀ x ∈ ball (0 : ℂ) (R - 3 * τ), ∃ u ∈ ball (0 : ℂ) (R - 2 * τ), ψ u = x := by
    intro x hx
    have ha : ApproximatesLinearOn ψ (ContinuousLinearMap.id ℂ ℂ) (ball 0 (R - τ))
        ⟨τ / 2, by positivity⟩ := fun x hx y hy => by
      have h2 : ψ x - ψ y - (ContinuousLinearMap.id ℂ ℂ) (x - y) = (ψ x - x) - (ψ y - y) := by
        rw [ContinuousLinearMap.id_apply]; ring
      rw [h2]
      exact hlip x hx y hy
    have h2 := ha.surjOn_closedBall_of_nonlinearRightInverse
      ⟨id, 1, fun y => by simp, fun y => rfl⟩ (ε := R - 5 / 2 * τ) (b := 0) (by linarith)
      (closedBall_subset_ball (by linarith))
    have h3 : x ∈ closedBall (ψ 0) ((((1 : NNReal) : ℝ)⁻¹ - (⟨τ / 2, by positivity⟩ : NNReal)) *
        (R - 5 / 2 * τ)) := by
      rw [hψ0, mem_closedBall_zero_iff]
      rw [mem_ball_zero_iff] at hx
      rw [NNReal.coe_one, inv_one]
      change ‖x‖ ≤ (1 - τ / 2) * (R - 5 / 2 * τ)
      nlinarith
    obtain ⟨u, hu, hux⟩ := h2 h3
    exact ⟨u, closedBall_subset_ball (by linarith) hu, hux⟩
  have hinv : ∀ u ∈ ball (0 : ℂ) (R - τ), Function.invFunOn ψ (ball 0 (R - τ)) (ψ u) = u :=
    fun u hu => hinj.leftInvOn_invFunOn hu
  have hdS := hd.mono (ball_subset_ball (show R - τ ≤ R by linarith))
  have h0S : (0 : ℂ) ∈ ball (0 : ℂ) (R - τ) := mem_ball_self (by linarith)
  refine ⟨Function.invFunOn ψ (ball 0 (R - τ)), fun x hx => ?_, ?_, ?_, fun x hx => ?_, hinv⟩
  · obtain ⟨u, hu, rfl⟩ := hsurj x hx
    exact (Complex.hasDerivAt_invFunOn isOpen_ball hdS hinj
      (ball_subset_ball (by linarith) hu)).differentiableAt.differentiableWithinAt
  · simpa [hψ0] using hinv 0 h0S
  · have := Complex.hasDerivAt_invFunOn isOpen_ball hdS hinj h0S
    rwa [h1.deriv, inv_one, hψ0] at this
  · obtain ⟨u, hu, rfl⟩ := hsurj x hx
    have hu1 := ball_subset_ball (show R - 2 * τ ≤ R - τ by linarith) hu
    rw [hinv u hu1]
    refine ⟨hu, rfl, ?_⟩
    have h4 := h u (ball_subset_ball (by linarith) hu)
    have h5 : ‖u‖ ≤ ‖ψ u‖ + ‖ψ u - u‖ := by
      calc ‖u‖ = ‖ψ u - (ψ u - u)‖ := by rw [sub_sub_cancel]
        _ ≤ _ := norm_sub_le _ _
    have h6 : θ ≤ 1 / 2 := by nlinarith
    have h7 := mul_le_mul_of_nonneg_right h6 (norm_nonneg u)
    linarith

end Cr.LinPart
end

/-! ### One step of the linearization scheme -/

section

open Set Metric Filter Topology Complex

namespace Cr.LinPart

/-- A coordinate `χ` on the disc of radius `ρ` in which `F` is `η`-close to the rotation `l`. -/
private structure St (F : ℂ → ℂ) (l : ℂ) (ρ η : ℝ) (χ f : ℂ → ℂ) : Prop where
  chi_diff : DifferentiableOn ℂ χ (ball 0 ρ)
  chi_zero : χ 0 = 0
  chi_deriv : HasDerivAt χ 1 0
  chi_lt : ∀ y ∈ ball (0 : ℂ) ρ, ‖χ y‖ < 1
  chi_ne : ∀ y ∈ ball (0 : ℂ) ρ, χ y = 0 → y = 0
  f_diff : DifferentiableOn ℂ f (ball 0 ρ)
  f_near : ∀ y ∈ ball (0 : ℂ) ρ, ‖f y - l * y‖ ≤ η * ‖y‖
  conj : ∀ y ∈ ball (0 : ℂ) ρ, f y ∈ ball (0 : ℂ) ρ → F (χ y) = χ (f y)

/-- The map in a state fixes `0`. -/
private theorem St.f_zero {F χ f : ℂ → ℂ} {l : ℂ} {ρ η : ℝ} (S : St F l ρ η χ f) (hρ : 0 < ρ) :
    f 0 = 0 := by simpa using S.f_near 0 (mem_ball_self hρ)

/-- The map in a state has the same multiplier at `0`. -/
private theorem St.f_deriv {F χ f : ℂ → ℂ} {l : ℂ} {ρ η : ℝ} (S : St F l ρ η χ f) (hρ : 0 < ρ)
    (hF : HasDerivAt F l 0) : HasDerivAt f l 0 := by
  have h0 := S.f_zero hρ
  have hfd := (S.f_diff.differentiableAt (ball_mem_nhds _ hρ)).hasDerivAt
  have h1 : HasDerivAt (fun y => χ (f y)) (1 * deriv f 0) 0 :=
    HasDerivAt.comp (0 : ℂ) (h₂ := χ) (h := f) (by rw [h0]; exact S.chi_deriv) hfd
  have h2 : HasDerivAt (fun y => F (χ y)) (l * 1) 0 :=
    HasDerivAt.comp (0 : ℂ) (h₂ := F) (h := χ) (by rw [S.chi_zero]; exact hF) S.chi_deriv
  have h3 : (fun y => χ (f y)) =ᶠ[𝓝 0] fun y => F (χ y) := by
    have h4 : ∀ᶠ y in 𝓝 (0 : ℂ), f y ∈ ball (0 : ℂ) ρ :=
      hfd.continuousAt.eventually_mem (by rw [h0]; exact ball_mem_nhds _ hρ)
    filter_upwards [h4, ball_mem_nhds (0 : ℂ) hρ] with y h5 h6
    exact (S.conj y h6 h5).symm
  have h7 := h1.unique (h2.congr_of_eventuallyEq h3)
  rw [one_mul, mul_one] at h7
  rwa [h7] at hfd

/-- The map in a state has no periodic point of period `q` except `0`. -/
private theorem St.noCycle {F χ f : ℂ → ℂ} {l : ℂ} {ρ η r : ℝ} (S : St F l ρ η χ f) (hl : ‖l‖ = 1)
    (hη : 0 ≤ η)
    (hcyc : ∀ (z : ℂ) (m : ℕ), 0 < m → F^[m] z = z → (∀ j, ‖F^[j] z‖ < 1) → z = 0) {q : ℕ}
    (hq : 0 < q) (hr : (1 + η) ^ q * r ≤ ρ) :
    ∀ y ∈ ball (0 : ℂ) r, f^[q] y = y → y = 0 := by
  intro y hy hper
  have hp : 0 < (1 + η) ^ q := pow_pos (by linarith) q
  have h0 : (1 + η) ^ q * ‖y‖ < ρ :=
    (mul_lt_mul_of_pos_left (mem_ball_zero_iff.1 hy) hp).trans_le hr
  have hmem : ∀ j ≤ q, f^[j] y ∈ ball (0 : ℂ) ρ := fun j hj => by
    have h3 : (1 + η) ^ j ≤ (1 + η) ^ q := pow_le_pow_right₀ (by linarith) hj
    rw [mem_ball_zero_iff]
    exact ((iter_near hl hη S.f_near h0 j hj).2.trans
      (mul_le_mul_of_nonneg_right h3 (norm_nonneg y))).trans_lt h0
  have hF : ∀ j ≤ q, F^[j] (χ y) = χ (f^[j] y) := by
    intro j
    induction j with
    | zero => intro _; rfl
    | succ j ih =>
      intro hj
      have h5 := hmem (j + 1) hj
      rw [Function.iterate_succ_apply'] at h5
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih (by omega),
        S.conj _ (hmem j (by omega)) h5]
  have hFq : Function.IsPeriodicPt F q (χ y) := by
    change F^[q] (χ y) = χ y
    rw [hF q le_rfl, hper]
  refine S.chi_ne y (hmem 0 (Nat.zero_le q)) (hcyc _ q hq hFq fun j => ?_)
  rw [← hFq.iterate_mod_apply, hF _ (Nat.mod_lt j hq).le]
  exact S.chi_lt _ (hmem _ (Nat.mod_lt j hq).le)

/-- Changing the coordinate by the averaged map produces a new state. -/
private theorem St.change {F χ f ψ : ℂ → ℂ} {l : ℂ} {ρ η τ θ σ : ℝ} (S : St F l ρ η χ f)
    (hη : η ≤ τ)
    (hl : ‖l‖ = 1) (hη0 : 0 ≤ η)
    (hτ : 0 < τ) (hτ1 : τ ≤ 1) (hρ1 : ρ ≤ 1) (hρ : 0 < ρ - 9 * τ) (hσ : 0 ≤ σ)
    (hd : DifferentiableOn ℂ ψ (ball 0 (ρ - 6 * τ)))
    (h : ∀ y ∈ ball (0 : ℂ) (ρ - 6 * τ), ‖ψ y - y‖ ≤ θ * ‖y‖) (h1 : HasDerivAt ψ 1 0)
    (hθ : 0 ≤ θ) (hθτ : 2 * θ ≤ τ ^ 2)
    (he : ∀ y ∈ ball (0 : ℂ) (ρ - 7 * τ), ‖ψ (f y) - l * ψ y‖ ≤ σ * ‖y‖) :
    ∃ χ' f' : ℂ → ℂ, St F l (ρ - 9 * τ) (2 * σ) χ' f' := by
  have e9 : ρ - 6 * τ - 3 * τ = ρ - 9 * τ := by ring
  have e8 : ρ - 6 * τ - 2 * τ = ρ - 8 * τ := by ring
  have e7 : ρ - 6 * τ - τ = ρ - 7 * τ := by ring
  obtain ⟨φ, hφd, hφ0, hφ1, hφ, hφψ⟩ := near_id_inverse hd h h1 hθ hτ hτ1 (by linarith)
    (by rw [e9]; exact hρ) hθτ
  rw [e9] at hφd hφ
  rw [e8] at hφ
  rw [e7] at hφψ
  have hψ0 : ψ 0 = 0 := by simpa using h 0 (mem_ball_self (by linarith))
  have hsub : ∀ {a b : ℝ}, a ≤ b → ball (0 : ℂ) a ⊆ ball 0 b := fun h => ball_subset_ball h
  have hφm : ∀ x ∈ ball (0 : ℂ) (ρ - 9 * τ), φ x ∈ ball (0 : ℂ) ρ := fun x hx =>
    hsub (by linarith) (hφ x hx).1
  have hfm : ∀ x ∈ ball (0 : ℂ) (ρ - 9 * τ), f (φ x) ∈ ball (0 : ℂ) (ρ - 7 * τ) := fun x hx => by
    have h2 := mem_ball_zero_iff.1 (hφ x hx).1
    have h3 := (iter_near hl hη0 S.f_near (n := 1) (y := φ x)
      ((grow_lt hτ (x := ρ - 7 * τ) (by linarith) (by rw [pow_one]; linarith) (norm_nonneg _)
        (by linarith)).trans_le (by linarith)) 1 le_rfl).2
    rw [mem_ball_zero_iff]
    refine h3.trans_lt (grow_lt hτ (by linarith) (by rw [pow_one]; linarith) (norm_nonneg _) ?_)
    linarith
  refine ⟨fun x => χ (φ x), fun x => ψ (f (φ x)), ?_⟩
  refine ⟨S.chi_diff.comp hφd hφm, by simp [hφ0, S.chi_zero], ?_, fun y hy => S.chi_lt _ (hφm y hy),
    fun y hy h2 => ?_, ?_, fun y hy => ?_, fun y hy h2 => ?_⟩
  · have := HasDerivAt.comp (0 : ℂ) (h₂ := χ) (h := φ) (by rw [hφ0]; exact S.chi_deriv) hφ1
    rwa [one_mul] at this
  · rw [← (hφ y hy).2.1, S.chi_ne _ (hφm y hy) h2, hψ0]
  · exact (hd.mono (hsub (by linarith))).comp (S.f_diff.comp hφd hφm) hfm
  · obtain ⟨h3, h4, h5⟩ := hφ y hy
    have h6 := he _ (hsub (by linarith) h3)
    rw [h4] at h6
    calc _ ≤ σ * ‖φ y‖ := h6
      _ ≤ σ * (2 * ‖y‖) := mul_le_mul_of_nonneg_left h5 hσ
      _ = _ := by ring
  · rw [hφψ _ (hfm y hy)]
    exact S.conj _ (hφm y hy) (hsub (by linarith) (hfm y hy))

/-- The renormalisation step, with explicit numerical hypotheses. -/
private theorem St.step {F χ f : ℂ → ℂ} {l : ℂ} {ρ η τ M δ Δ : ℝ} {q q' N N' m : ℕ}
    (S : St F l ρ η χ f) (hl : ‖l‖ = 1) (hirr : ∀ q : ℕ, 0 < q → l ^ q ≠ 1)
    (hF : HasDerivAt F l 0)
    (hcyc : ∀ (z : ℂ) (m : ℕ), 0 < m → F^[m] z = z → (∀ j, ‖F^[j] z‖ < 1) → z = 0)
    (hq : 0 < q) (hq' : 0 < q') (hη : 0 ≤ η) (hη2 : η ≤ 1 / 2) (hτ : 0 < τ) (hρ1 : ρ ≤ 1)
    (hρ : 1 / 2 ≤ ρ - 9 * τ) (hM : 0 < M) (hG : (1 + η) ^ q ≤ 1 + τ)
    (hμ : 2 * (η + η / τ) ≤ 1 / 2) (hετ : ‖l ^ q - 1‖ + τ ≤ 1)
    (hlog : Real.log (1 / ‖l ^ q - 1‖) ≤ M) {w w' : ℕ → ℂ}
    (hw2 : ∑ j ∈ Finset.range N, ‖w j‖ ≤ 2) (hw1 : ∑ j ∈ Finset.range N, w j = 1)
    (hw : ∀ k, 0 < k → k < q → ∑ j ∈ Finset.range N, w j * l ^ (j * k) = 0)
    (hw2' : ∑ j ∈ Finset.range N', ‖w' j‖ ≤ 2) (hw1' : ∑ j ∈ Finset.range N', w' j = 1)
    (hw' : ∀ k, 0 < k → k < q' → ∑ j ∈ Finset.range N', w' j * l ^ (j * k) = 0)
    (hδ : 2 * N * (2 * (2 * (η + η / τ)) + 2 * M / τ / τ * η) +
      2 * (2 * M / τ) * (1 - τ) ^ q ≤ δ) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (hN' : N' ≤ m * q)
    (hΔ : (1 + η) ^ q * (1 + 2 * δ * ‖l ^ q - 1‖) ^ m - 1 ≤ Δ) (hΔτ : 4 * Δ ≤ τ ^ 2) :
    ∃ χ' f' : ℂ → ℂ, St F l (ρ - 9 * τ) (2 * (16 * (1 - τ) ^ q')) χ' f' := by
  have hτ1 : τ ≤ 1 := by linarith [norm_nonneg (l ^ q - 1)]
  have hρ0 : 0 < ρ := by linarith
  have hf0 := S.f_zero hρ0
  have hf1 := S.f_deriv hρ0 hF
  have hnc := S.noCycle hl hη hcyc hq (grow_le hτ hρ1 hG (by linarith))
  have hT : ∀ y ∈ ball (0 : ℂ) (ρ - 5 * τ), ‖f^[q] y - l ^ q * y‖ ≤ _ := fun y hy =>
    disp_small hl hq hη hη2 (hirr q hq) hτ hρ1 (by linarith) hM hG hμ hετ hlog S.f_diff hf1
      S.f_near hnc hw2 hw1 hw hδ hδ1 hy
  have hη' : 0 ≤ 2 * δ * ‖l ^ q - 1‖ := by positivity
  set G := (1 + η) ^ q * (1 + 2 * δ * ‖l ^ q - 1‖) ^ m with hGdef
  have hG1 : 1 ≤ G := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith))
    (one_le_pow₀ (by linarith))
  have hΔ0 : 0 ≤ Δ := by linarith
  have hGτ : G ≤ 1 + τ := by nlinarith
  have hlong : ∀ y ∈ ball (0 : ℂ) (ρ - 6 * τ), ∀ j ≤ N',
      f^[j] y ∈ ball (0 : ℂ) (ρ - 5 * τ) ∧ ‖f^[j] y - l ^ j * y‖ ≤ Δ * ‖y‖ := fun y hy j hj => by
    rw [mem_ball_zero_iff] at hy
    have h1 := grow_lt hτ (x := ρ - 5 * τ) (by linarith) hGτ (norm_nonneg y) (by linarith)
    have h2 := iter_long hl hq hη hη' (by linarith) S.f_near hT h1 (hj.trans hN')
    refine ⟨?_, h2.trans (mul_le_mul_of_nonneg_right hΔ (norm_nonneg _))⟩
    rw [mem_ball_zero_iff]
    refine lt_of_le_of_lt ?_ h1
    calc ‖f^[j] y‖ = ‖(f^[j] y - l ^ j * y) + l ^ j * y‖ := by rw [sub_add_cancel]
      _ ≤ (G - 1) * ‖y‖ + ‖y‖ := by
        refine (norm_add_le _ _).trans (add_le_add h2 (le_of_eq ?_))
        rw [norm_mul, norm_pow, hl, one_pow, one_mul]
      _ = G * ‖y‖ := by ring
  have hsub : ball (0 : ℂ) (ρ - 6 * τ) ⊆ ball 0 ρ := ball_subset_ball (by linarith)
  have hitd : ∀ j ≤ N', DifferentiableOn ℂ f^[j] (ball 0 (ρ - 6 * τ)) := by
    intro j
    induction j with
    | zero => intro _; simpa using differentiableOn_id
    | succ j ih =>
      intro hj
      rw [Function.iterate_succ']
      exact S.f_diff.comp (ih (by omega)) fun y hy =>
        ball_subset_ball (by linarith) (hlong y hy j (by omega)).1
  have hηG : η ≤ τ := by linarith [le_self_pow₀ (show 1 ≤ 1 + η by linarith) hq.ne']
  refine S.change (ψ := psi w' l f N') (θ := 2 * Δ) hηG hl hη hτ hτ1 hρ1 (by linarith)
    (mul_nonneg (by norm_num) (pow_nonneg (by linarith) _)) ?_ (fun y hy => ?_)
    (psi_deriv hl hw1' hf0 hf1) (by linarith) (by linarith) fun y hy => ?_
  · exact DifferentiableOn.fun_sum fun j hj =>
      (hitd j (Finset.mem_range.1 hj).le).const_mul _
  · exact psi_near hl hΔ0 hw2' hw1' fun j hj => (hlong y hy j hj.le).2
  · refine psi_err (r := ρ - 6 * τ) hl hirr hq' (by linarith) (by linarith) hτ hτ1 hw2' hw1' hw'
      hitd hf0 (S.f_diff.analyticAt (ball_mem_nhds _ hρ0)) hf1 (fun z hz j hj => ?_)
      (by convert hy using 2; ring)
    linarith [mem_ball_zero_iff.1 (hlong z hz j hj).1]

end Cr.LinPart
end

/-! ### Numerical estimates for the scheme -/

section

open Set Metric Filter Topology Complex

namespace Cr.LinPart

/-- The numerical hypotheses of `St.step`. -/
private structure Num (q N N' : ℕ) (e η τ M δ Δ : ℝ) : Prop where
  eta_half : η ≤ 1 / 2
  M_pos : 0 < M
  G_le : (1 + η) ^ q ≤ 1 + τ
  mu_le : 2 * (η + η / τ) ≤ 1 / 2
  e_le : e + τ ≤ 1
  log_le : Real.log (1 / e) ≤ M
  delta : 2 * N * (2 * (2 * (η + η / τ)) + 2 * M / τ / τ * η) +
      2 * (2 * M / τ) * (1 - τ) ^ q ≤ δ
  delta_nonneg : 0 ≤ δ
  delta_le : δ ≤ 1
  long : (1 + η) ^ q * (1 + 2 * δ * e) ^ N' - 1 ≤ Δ
  Delta_le : 4 * Δ ≤ τ ^ 2

/-- `exp (-√y)` beats every power. -/
private theorem exp_small (A : ℕ) (K : ℝ) : ∃ Y : ℝ, ∀ y ≥ Y, K * (y ^ A * Real.exp (-√y)) ≤ 1 := by
  have h1 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero (2 * A)).comp Real.tendsto_sqrt_atTop
  have h2 := h1.const_mul K
  rw [mul_zero] at h2
  obtain ⟨Y, hY⟩ := eventually_atTop.1 ((h2.eventually_le_const one_pos).and
    (eventually_ge_atTop (0 : ℝ)))
  refine ⟨Y, fun y hy => ?_⟩
  obtain ⟨h3, h4⟩ := hY y hy
  simpa [Function.comp_def, pow_mul, Real.sq_sqrt h4] using h3

/-- A high power of `1 - 1 / √x` is at most `exp (-√n)`. -/
private theorem pow_tau_le {x : ℝ} {n : ℕ} (hx : 1 ≤ x) (hxn : x ≤ n) :
    (1 - 1 / √x) ^ n ≤ Real.exp (-√n) := by
  have hs : 1 ≤ √x := Real.one_le_sqrt.2 hx
  have hs0 : 0 < √x := by linarith
  have h1 : 0 ≤ 1 - 1 / √x := sub_nonneg.2 ((div_le_one hs0).2 hs)
  have h2 : 1 - 1 / √x ≤ Real.exp (-(1 / √x)) := Real.one_sub_le_exp_neg _
  refine (pow_le_pow_left₀ h1 h2 n).trans ?_
  rw [← Real.exp_nat_mul]
  refine Real.exp_le_exp.2 ?_
  have h3 : √(n : ℝ) ≤ n * (1 / √x) := by
    rw [mul_one_div, le_div_iff₀ hs0]
    calc √(n : ℝ) * √x ≤ √n * √n :=
          mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hxn) (Real.sqrt_nonneg _)
      _ = n := Real.mul_self_sqrt (Nat.cast_nonneg n)
  linarith

/-- The product of the two growth factors is at most the exponential of the sum. -/
private theorem growth_le {η a E : ℝ} {q m : ℕ} (hη : 0 ≤ η) (ha : 0 ≤ a) (hE : q * η + m * a ≤ E)
    (hE1 : E ≤ 1) : (1 + η) ^ q * (1 + a) ^ m - 1 ≤ 2 * E := by
  have h1 : ∀ (b : ℝ) (k : ℕ), 0 ≤ b → (1 + b) ^ k ≤ Real.exp (k * b) := fun b k hb => by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp b]) k
  have h2 : (1 + η) ^ q * (1 + a) ^ m ≤ Real.exp E := by
    refine (mul_le_mul (h1 η q hη) (h1 a m ha) (by positivity) (Real.exp_nonneg _)).trans ?_
    rw [← Real.exp_add]
    exact Real.exp_le_exp.2 hE
  have h0 : 0 ≤ E := le_trans (by positivity) hE
  have h3 := Real.abs_exp_sub_one_le (x := E) (by rwa [abs_of_nonneg h0])
  rw [abs_of_nonneg h0] at h3
  linarith [le_abs_self (Real.exp E - 1)]

/-- The next denominator is at most exponential in a power of the present one. -/
private theorem log_next_le {t e y : ℝ} (hy : 0 < y) (h1 : Real.exp (-t) ≤ e)
    (h2 : e ≤ 2 * Real.pi / y) : Real.log y ≤ 3 + t := by
  have h3 : y ≤ Real.exp (3 + t) := by
    have h4 := h1.trans h2
    rw [le_div_iff₀ hy, Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _)] at h4
    have h5 : 2 * Real.pi ≤ Real.exp 3 := by
      have h6 : Real.exp 3 = Real.exp 1 ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
      have h7 : (2.7 : ℝ) ^ 3 ≤ Real.exp 1 ^ 3 :=
        pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) 3
      rw [h6]
      linarith [Real.pi_lt_four, show (8 : ℝ) ≤ 2.7 ^ 3 by norm_num]
    rw [Real.exp_add, mul_comm]
    exact h4.trans (mul_le_mul_of_nonneg_left h5 (Real.exp_nonneg _))
  exact (Real.log_le_iff_le_exp hy).2 h3

/-- The bound for the logarithm obtained from the lower bound on `‖l^q - 1‖`. -/
private theorem delta_bound {C x η P : ℝ} {d N : ℕ} (hC : 0 < C) (hx : 4 ≤ x) (hη : 0 ≤ η)
    (hN : (N : ℝ) ≤ 100 * x * (1 + Real.log x)) (hP : P ≤ η) :
    2 * N * (2 * (2 * (η + η * √x)) + 2 * (C * x ^ d) * √x * √x * η) +
      2 * (2 * (C * x ^ d) * √x) * P ≤ (1600 + 404 * C) * (x ^ (d + 3) * η) := by
  have hx0 : 0 < x := by linarith
  have hs : √x * √x = x := Real.mul_self_sqrt hx0.le
  have hs2 : 1 ≤ √x := Real.one_le_sqrt.2 (by linarith)
  have hsx : √x ≤ x := by nlinarith
  have hxd : 1 ≤ x ^ d := one_le_pow₀ (by linarith)
  have hlog : Real.log x ≤ x - 1 := Real.log_le_sub_one_of_pos hx0
  have hN2 : (N : ℝ) ≤ 100 * x ^ 2 := hN.trans (by nlinarith)
  have h1 : 2 * (2 * (η + η * √x)) ≤ 8 * (x ^ d * x * η) := by
    have h2 : η + η * √x ≤ 2 * (x * η) := by nlinarith
    have h3 : x * η ≤ x ^ d * x * η := by
      rw [mul_assoc]; exact le_mul_of_one_le_left (by positivity) hxd
    linarith
  have h4 : 2 * (C * x ^ d) * √x * √x * η = 2 * C * (x ^ d * x * η) := by
    rw [mul_assoc (2 * (C * x ^ d)), hs]; ring
  have h5 : 2 * (2 * (C * x ^ d) * √x) * P ≤ 4 * C * (x ^ (d + 3) * η) := by
    have h6 : √x * η ≤ x ^ 3 * η := by
      refine mul_le_mul_of_nonneg_right (hsx.trans ?_) hη
      exact le_self_pow₀ (by linarith) (by norm_num)
    calc _ ≤ 2 * (2 * (C * x ^ d) * √x) * η := mul_le_mul_of_nonneg_left hP (by positivity)
      _ = 4 * (C * x ^ d) * (√x * η) := by ring
      _ ≤ 4 * (C * x ^ d) * (x ^ 3 * η) := mul_le_mul_of_nonneg_left h6 (by positivity)
      _ = _ := by ring
  have hD : 0 ≤ x ^ d * x * η := by positivity
  calc _ ≤ 2 * (100 * x ^ 2) * (8 * (x ^ d * x * η) + 2 * C * (x ^ d * x * η)) +
        4 * C * (x ^ (d + 3) * η) := by
        rw [h4]; gcongr
    _ = _ := by ring

/-- The exponent controlling long orbits is small. -/
private theorem long_bound {C K x u e y : ℝ} {d N' : ℕ} (hK : 0 ≤ K) (hx : 1 ≤ x)
    (hy : 0 < y) (hu : 0 ≤ u) (hxu : x ^ d * u ^ (d + 7) = u ^ 7)
    (h1 : Real.exp (-C * x ^ d) ≤ e) (h2 : e ≤ 2 * Real.pi / y)
    (hN' : (N' : ℝ) ≤ 100 * y * (1 + Real.log y)) (hy1 : 1 ≤ y) :
    N' * (2 * (K * u ^ (d + 7)) * e) ≤ 1600 * (4 + C) * K * u ^ 7 := by
  have hxd : 1 ≤ x ^ d := one_le_pow₀ hx
  have hlog : Real.log y ≤ 3 + C * x ^ d := log_next_le hy (by rwa [← neg_mul]) h2
  have hlog0 : 0 ≤ Real.log y := Real.log_nonneg hy1
  have he0 : 0 ≤ e := (Real.exp_nonneg _).trans h1
  have h3 : (N' : ℝ) * e ≤ 800 * ((4 + C) * x ^ d) := by
    calc (N' : ℝ) * e ≤ (100 * y * (1 + Real.log y)) * (2 * Real.pi / y) := by gcongr
      _ = 200 * Real.pi * (1 + Real.log y) := by field_simp; ring
      _ ≤ 200 * 4 * ((4 + C) * x ^ d) := by
          have h4 : 1 + Real.log y ≤ (4 + C) * x ^ d := by linarith
          have h5 := Real.pi_lt_four.le
          gcongr
      _ = _ := by ring
  calc _ = 2 * K * u ^ (d + 7) * (N' * e) := by ring
    _ ≤ 2 * K * u ^ (d + 7) * (800 * ((4 + C) * x ^ d)) := by gcongr
    _ = 1600 * (4 + C) * K * (x ^ d * u ^ (d + 7)) := by ring
    _ = _ := by rw [hxu]

/-- For large denominators all numerical hypotheses of the step hold. -/
private theorem exists_num {C : ℝ} (hC : 0 < C) (d : ℕ) : ∃ X : ℝ, ∀ q q' N N' : ℕ, X ≤ q → q ≤ q' →
    ∀ e : ℝ, Real.exp (-C * (q : ℝ) ^ d) ≤ e → e ≤ 2 * Real.pi / q' →
    (N : ℝ) ≤ 100 * q * (1 + Real.log q) → (N' : ℝ) ≤ 100 * q' * (1 + Real.log q') →
    ∃ M δ Δ : ℝ, Num q N N' e (1 / (q : ℝ) ^ (2 * d + 10)) (1 / √q) M δ Δ ∧
      2 * (16 * (1 - 1 / √q) ^ q') ≤ 1 / (q' : ℝ) ^ (2 * d + 10) := by
  obtain ⟨Y, hY⟩ := exp_small (2 * d + 10) 32
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = 1600 + 404 * C := ⟨_, rfl⟩
  obtain ⟨K2, hK2⟩ : ∃ K2 : ℝ, K2 = 1 + 1600 * (4 + C) * K := ⟨_, rfl⟩
  have hK0 : 0 < K := by rw [hK]; positivity
  have hK20 : 0 < K2 := by rw [hK2]; positivity
  refine ⟨max Y (100 + K + 8 * K2), fun q q' N N' hX hqq e he1 he2 hN hN' => ?_⟩
  obtain ⟨hXY, hXK⟩ := max_le_iff.1 hX
  have hqq' : (q : ℝ) ≤ q' := by exact_mod_cast hqq
  set x : ℝ := (q : ℝ) with hxdef
  have hx100 : 100 ≤ x := by linarith
  have hx0 : 0 < x := by linarith
  have hsx : √x * √x = x := Real.mul_self_sqrt hx0.le
  have hs10 : 10 ≤ √x := Real.le_sqrt_of_sq_le (by linarith)
  have hs0 : 0 < √x := by linarith
  set u : ℝ := x⁻¹ with hu
  have hu0 : 0 < u := inv_pos.2 hx0
  have hxu1 : x * u = 1 := mul_inv_cancel₀ hx0.ne'
  have hu1 : u ≤ 1 / 100 := by rw [hu, inv_eq_one_div]; gcongr
  have hpow : ∀ k m : ℕ, x ^ k * u ^ (k + m) = u ^ m := fun k m => by
    rw [pow_add, ← mul_assoc, ← mul_pow, hxu1, one_pow, one_mul]
  have hule : ∀ k : ℕ, u ^ (k + 1) ≤ u := fun k =>
    pow_le_of_le_one hu0.le (by linarith) (Nat.succ_ne_zero k)
  have hη : 1 / x ^ (2 * d + 10) = u ^ (2 * d + 10) := by rw [hu, inv_pow, one_div]
  have hsu : 1 / √x ≤ 1 / 10 := one_div_le_one_div_of_le (by norm_num) hs10
  have hus : u ≤ 1 / 10 * (1 / √x) := by
    have h1 : u = 1 / √x * (1 / √x) := by
      rw [hu, ← hsx, one_div, mul_inv, Real.sqrt_mul_self hs0.le]
    rw [h1]
    exact mul_le_mul_of_nonneg_right hsu (by positivity)
  have hdiv : ∀ a : ℝ, a / (1 / √x) = a * √x := fun a => by rw [div_div_eq_mul_div, div_one]
  have h32 := hY q' (hXY.trans hqq')
  have hy0 : (0 : ℝ) < q' := hx0.trans_le hqq'
  refine ⟨C * x ^ d, K * u ^ (d + 7), 2 * (K2 * u ^ 7), ?_, ?_⟩
  · have hE : (q : ℝ) * u ^ (2 * d + 10) + N' * (2 * (K * u ^ (d + 7)) * e) ≤ K2 * u ^ 7 := by
      have h1 := long_bound (N' := N') (K := K) (u := u) hK0.le (by linarith) hy0 hu0.le
        (hpow d 7) he1 he2 hN' (by linarith)
      have h2 : x * u ^ (2 * d + 10) ≤ u ^ 7 := by
        have h3 := hpow 1 (2 * d + 9)
        rw [pow_one, show 1 + (2 * d + 9) = 2 * d + 10 by ring] at h3
        rw [h3]
        exact pow_le_pow_of_le_one hu0.le (by linarith) (by omega)
      rw [hK2, add_mul, one_mul]
      exact add_le_add h2 h1
    have hK2u : 8 * (K2 * u ^ 7) ≤ u := by
      have h1 : 8 * K2 * u ≤ 1 := by
        rw [← hxu1]; exact mul_le_mul_of_nonneg_right (by linarith) hu0.le
      calc 8 * (K2 * u ^ 7) = 8 * K2 * u * u ^ (5 + 1) := by ring
        _ ≤ 1 * u := mul_le_mul h1 (hule 5) (by positivity) zero_le_one
        _ = u := one_mul u
    have he0 : 0 ≤ e := (Real.exp_nonneg _).trans he1
    have hηu : u ^ (2 * d + 10) ≤ u := hule (2 * d + 9)
    have hxη : x * u ^ (2 * d + 10) ≤ u := by
      have h3 := hpow 1 (2 * d + 9)
      rw [pow_one, show 1 + (2 * d + 9) = 2 * d + 10 by ring] at h3
      rw [h3]; exact hule (2 * d + 8)
    have hηs : u ^ (2 * d + 10) * √x ≤ u := by
      rw [mul_comm]
      exact (mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)).trans hxη
    have hlong := growth_le (η := u ^ (2 * d + 10)) (a := 2 * (K * u ^ (d + 7)) * e) (q := q)
      (m := N') (by positivity) (by positivity) hE (by linarith)
    rw [hη]
    refine ⟨by linarith, by positivity, ?_, ?_, ?_, ?_, ?_, by positivity, ?_, hlong, ?_⟩
    · have h1 := growth_le (η := u ^ (2 * d + 10)) (a := 0) (q := q) (m := 0) (E := u)
        (by positivity) le_rfl (by simpa using hxη) (by linarith)
      rw [pow_zero, mul_one] at h1
      linarith
    · rw [hdiv]; linarith
    · have h1 : e ≤ 8 * u := by
        refine he2.trans ?_
        rw [hu, ← div_eq_mul_inv]
        exact div_le_div₀ (by norm_num) (by linarith [Real.pi_lt_four]) hx0 hqq'
      linarith
    · have he : 0 < e := (Real.exp_pos _).trans_le he1
      rw [one_div, Real.log_inv]
      have := (Real.le_log_iff_exp_le he).2 he1
      linarith
    · have h1 := pow_tau_le (n := q) (x := x) (by linarith) le_rfl
      have h2 : Real.exp (-√(q : ℝ)) ≤ u ^ (2 * d + 10) := by
        have h3 := hY x hXY
        rw [← hη, le_div_iff₀ (by positivity)]
        have h4 : 0 ≤ x ^ (2 * d + 10) * Real.exp (-√x) := by positivity
        linarith
      have h5 := delta_bound (d := d) (P := (1 - 1 / √x) ^ q) hC (by linarith)
        (by positivity) hN (h1.trans h2)
      rw [show 2 * d + 10 = (d + 3) + (d + 7) by ring, hpow, ← hK] at h5
      rw [hdiv, hdiv, hdiv, show 2 * d + 10 = (d + 3) + (d + 7) by ring]
      exact h5
    · calc K * u ^ (d + 7) ≤ x * u := mul_le_mul (by linarith) (hule (d + 6))
            (by positivity) hx0.le
        _ = 1 := hxu1
    · rw [div_pow, one_pow, Real.sq_sqrt hx0.le, one_div]
      linarith
  · have h1 := pow_tau_le (n := q') (x := x) (by linarith) hqq'
    rw [le_div_iff₀ (by positivity)]
    calc _ ≤ 2 * (16 * Real.exp (-√(q' : ℝ))) * (q' : ℝ) ^ (2 * d + 10) := by gcongr
      _ = 32 * ((q' : ℝ) ^ (2 * d + 10) * Real.exp (-√(q' : ℝ))) := by ring
      _ ≤ 1 := h32

end Cr.LinPart
end

/-! ### The limit of the scheme -/

section

open Set Metric Filter Topology Complex

namespace Cr.LinPart

/-- A sequence of states with errors tending to `0` produces an exact linearisation. -/
private theorem limit_state {F : ℂ → ℂ} {l : ℂ} (hl : ‖l‖ = 1) (hF : Continuous F)
    {χ f : ℕ → ℂ → ℂ} {ρ η : ℕ → ℝ} (hρ : ∀ k, 1 / 2 ≤ ρ k) (hη : Tendsto η atTop (𝓝 0))
    (S : ∀ k, St F l (ρ k) (η k) (χ k) (f k)) :
    ∃ φ : ℂ → ℂ, DifferentiableOn ℂ φ (ball 0 (1 / 2)) ∧ φ 0 = 0 ∧ deriv φ 0 = 1 ∧
      ∀ y ∈ ball (0 : ℂ) (1 / 2), F (φ y) = φ (l * y) := by
  have hsub : ∀ k, ball (0 : ℂ) (1 / 2) ⊆ ball 0 (ρ k) := fun k => ball_subset_ball (hρ k)
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) (1 / 2) := mem_ball_self (by norm_num)
  obtain ⟨σ, hσ, g, hg, hlim⟩ := MathlibExt.Analysis.Complex.NormalFamilies.montel isOpen_ball χ
    (fun k => (S k).chi_diff.mono (hsub k))
    (MathlibExt.Analysis.Complex.NormalFamilies.isLocallyUniformlyBoundedOn_of_forall_norm_le
      isOpen_ball
      zero_le_one fun k y hy => ((S k).chi_lt y (hsub k hy)).le)
  refine ⟨g, hg, ?_, ?_, fun y hy => ?_⟩
  · refine tendsto_nhds_unique (hlim.tendsto_at h0) ?_
    simp only [(S _).chi_zero]
    exact tendsto_const_nhds
  · have h1 := (hlim.deriv (Eventually.of_forall fun k => (S (σ k)).chi_diff.mono (hsub _))
      isOpen_ball).tendsto_at h0
    refine tendsto_nhds_unique h1 ?_
    simp only [Function.comp_apply, (S _).chi_deriv.deriv]
    exact tendsto_const_nhds
  · have hly : l * y ∈ ball (0 : ℂ) (1 / 2) := by
      rw [mem_ball_zero_iff] at hy ⊢
      rwa [norm_mul, hl, one_mul]
    have hfy : Tendsto (fun k => f (σ k) y) atTop (𝓝 (l * y)) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      have h2 : Tendsto (fun k => η (σ k) * ‖y‖) atTop (𝓝 0) := by
        simpa using (hη.comp hσ.tendsto_atTop).mul_const ‖y‖
      exact squeeze_zero (fun _ => norm_nonneg _)
        (fun k => (S (σ k)).f_near y (hsub _ hy)) h2
    have hev := hfy.eventually_mem (isOpen_ball.mem_nhds hly)
    have h3 : Tendsto (fun k => χ (σ k) (f (σ k) y)) atTop (𝓝 (g (l * y))) :=
      hlim.tendsto_comp (hg.continuousOn _ hly) hly
        (tendsto_nhdsWithin_iff.2 ⟨hfy, hev⟩)
    have h4 : Tendsto (fun k => F (χ (σ k) y)) atTop (𝓝 (F (g y))) :=
      (hF.tendsto _).comp (hlim.tendsto_at hy)
    refine tendsto_nhds_unique h4 (h3.congr' ?_)
    filter_upwards [hev] with k hk
    exact ((S (σ k)).conj y (hsub _ hy) (hsub _ hk)).symm

/-- The rescaled quadratic. -/
private noncomputable def resc (l s z : ℂ) : ℂ := l * z + s * z ^ 2

/-- Scaling identity for `resc` (conjugacy to `Q l` by multiplication by `s` when `s ≠ 0`). -/
private theorem Q_resc (l s z : ℂ) : Q l (s * z) = s * resc l s z := by unfold Q resc; ring

/-- The iterates satisfy the same scaling identity (conjugacy when `s ≠ 0`). -/
private theorem Q_resc_iter (l s z : ℂ) (n : ℕ) : (Q l)^[n] (s * z) = s * (resc l s)^[n] z := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih, Q_resc, Function.iterate_succ_apply']

/-- The multiplier of the rescaled quadratic. -/
private theorem resc_deriv (l s : ℂ) : HasDerivAt (resc l s) l 0 := by
  have h1 : HasDerivAt (fun z : ℂ => l * z) l 0 := by
    simpa using (hasDerivAt_id (0 : ℂ)).const_mul l
  have h2 : HasDerivAt (fun z : ℂ => s * z ^ 2) 0 0 := by
    simpa using (hasDerivAt_pow 2 (0 : ℂ)).const_mul s
  have h3 := h1.add h2
  rw [add_zero] at h3
  exact h3

/-- The rescaled quadratic is continuous. -/
private theorem resc_cont (l s : ℂ) : Continuous (resc l s) := by unfold resc; fun_prop

/-- After small rescaling, `{0}` is the only cycle contained in the open unit disc. -/
private theorem resc_noCycle {l : ℂ} {r s : ℝ} (hs : 0 < s) (hsr : s ≤ r) (h : NoSmall l r) (z : ℂ)
    (m : ℕ) (hm : 0 < m) (hz : (resc l s)^[m] z = z) (hj : ∀ j, ‖(resc l s)^[j] z‖ < 1) :
    z = 0 := by
  have h1 := h (s * z) m hm (by rw [Q_resc_iter, hz]) fun j => by
    rw [Q_resc_iter, norm_mul, norm_real, Real.norm_of_nonneg hs.le]
    exact (mul_lt_of_lt_one_right hs (hj j)).trans_le hsr
  exact (mul_eq_zero.1 h1).resolve_left (by exact_mod_cast hs.ne')

/-- The initial state. -/
private theorem resc_state {l : ℂ} {s η : ℝ} (hs : 0 < s) (hη : s ≤ η) :
    St (resc l s) l 1 η id (resc l s) where
  chi_diff := differentiableOn_id
  chi_zero := rfl
  chi_deriv := hasDerivAt_id 0
  chi_lt y hy := mem_ball_zero_iff.1 hy
  chi_ne y _ h := h
  f_diff := by unfold resc; fun_prop
  f_near y hy := by
    have h1 : resc l s y - l * y = s * y * y := by unfold resc; ring
    rw [mem_ball_zero_iff] at hy
    rw [h1, norm_mul, norm_mul, norm_real, Real.norm_of_nonneg hs.le]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg y)
    exact (mul_le_of_le_one_right hs.le hy.le).trans hη
  conj y _ _ := rfl

/-- An exact linearisation of the rescaled quadratic linearises `Q l`. -/
private theorem lin_of_resc {l : ℂ} {s : ℝ} (hs : 0 < s) {φ : ℂ → ℂ}
    (hd : DifferentiableOn ℂ φ (ball 0 (1 / 2))) (h0 : φ 0 = 0) (h1 : deriv φ 0 = 1)
    (h : ∀ y ∈ ball (0 : ℂ) (1 / 2), resc l s (φ y) = φ (l * y)) : Lin l := by
  have hs0 : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  have hm : ∀ z ∈ ball (0 : ℂ) (s / 2), (s : ℂ)⁻¹ * z ∈ ball (0 : ℂ) (1 / 2) := fun z hz => by
    rw [mem_ball_zero_iff] at hz ⊢
    rw [norm_mul, norm_inv, norm_real, Real.norm_of_nonneg hs.le, inv_mul_lt_iff₀ hs]
    linarith
  refine ⟨fun z => s * φ ((s : ℂ)⁻¹ * z), s / 2, by positivity, ?_, by simp [h0], ?_,
    fun z hz => ?_⟩
  · exact (hd.comp (by fun_prop) hm).const_mul _
  · have h2 : HasDerivAt φ 1 ((s : ℂ)⁻¹ * 0) := by
      rw [mul_zero, ← h1]
      exact (hd.differentiableAt (ball_mem_nhds _ (by norm_num))).hasDerivAt
    have h3 : HasDerivAt (fun z : ℂ => (s : ℂ)⁻¹ * z) (s : ℂ)⁻¹ 0 := by
      simpa using (hasDerivAt_id (0 : ℂ)).const_mul (s : ℂ)⁻¹
    have h4 := (HasDerivAt.comp (0 : ℂ) h2 h3).const_mul (s : ℂ)
    rw [one_mul, mul_inv_cancel₀ hs0] at h4
    exact h4.deriv
  · rw [Q_resc, h _ (hm z hz)]
    congr 2; ring

end Cr.LinPart
end

/-! ### Linearization without small cycles -/

section

open Set Metric Filter Topology Complex

namespace Cr.LinPart

/-- The denominators grow exponentially. -/
private theorem level_growth {q : ℕ → ℕ} (hpos : ∀ n, 0 < q n) (h2 : ∀ n, 2 * q n ≤ q (n + 2)) :
    ∀ n, 2 ^ n ≤ 2 * q n ^ 2 := by
  have key : ∀ n, 2 ^ n ≤ 2 * q n ^ 2 ∧ 2 ^ (n + 1) ≤ 2 * q (n + 1) ^ 2 := by
    intro n
    induction n with
    | zero =>
      have h0 := Nat.pow_le_pow_left (hpos 0) 2
      have h1 := Nat.pow_le_pow_left (hpos 1) 2
      constructor <;> norm_num at * <;> omega
    | succ n ih =>
      refine ⟨ih.2, ?_⟩
      have h3 := Nat.pow_le_pow_left (h2 n) 2
      calc 2 ^ (n + 1 + 1) = 4 * 2 ^ n := by ring
        _ ≤ 4 * (2 * q n ^ 2) := Nat.mul_le_mul_left 4 ih.1
        _ = 2 * (2 * q n) ^ 2 := by ring
        _ ≤ 2 * q (n + 1 + 1) ^ 2 := Nat.mul_le_mul_left 2 h3
  exact fun n => (key n).1

/-- The losses of radius are summable. -/
private theorem level_summable {q : ℕ → ℕ} (hpos : ∀ n, 0 < q n) (h2 : ∀ n, 2 * q n ≤ q (n + 2)) :
    Summable fun n => 1 / √(q n : ℝ) := by
  have ha : √√(1 / 2 : ℝ) < 1 := by
    rw [Real.sqrt_lt' one_pos, one_pow, Real.sqrt_lt' one_pos]; norm_num
  have ha4 : √√(1 / 2 : ℝ) ^ 4 = 1 / 2 := by
    rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, Real.sq_sqrt (Real.sqrt_nonneg _),
      Real.sq_sqrt (by norm_num)]
  refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_)
    ((summable_geometric_of_lt_one (Real.sqrt_nonneg _) ha).mul_left 2)
  have hq : (0 : ℝ) < q n := by exact_mod_cast hpos n
  refine le_of_pow_le_pow_left₀ (n := 4) (by norm_num) (by positivity) ?_
  have h1 : (2 : ℝ) ^ n ≤ 2 * (q n : ℝ) ^ 2 := by exact_mod_cast level_growth hpos h2 n
  rw [mul_pow, ← pow_mul, mul_comm n 4, pow_mul, ha4, div_pow, one_pow,
    show √(q n : ℝ) ^ 4 = (q n : ℝ) ^ 2 by
      rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, Real.sq_sqrt hq.le],
    div_pow, one_pow, mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
  linarith [sq_nonneg (q n : ℝ)]

/-- The error in a state may be increased. -/
private theorem St.mono {F χ f : ℂ → ℂ} {l : ℂ} {ρ η η' : ℝ} (S : St F l ρ η χ f) (h : η ≤ η') :
    St F l ρ η' χ f :=
  { S with f_near := fun y hy =>
      (S.f_near y hy).trans (mul_le_mul_of_nonneg_right h (norm_nonneg y)) }

/-- One step of the renormalisation, for large denominators. -/
private theorem step_level {l : ℂ} (hl : ‖l‖ = 1) (hirr : ∀ q : ℕ, 0 < q → l ^ q ≠ 1) {C : ℝ}
    (hC : 0 < C) (d : ℕ) : ∃ X : ℝ, ∀ F : ℂ → ℂ, HasDerivAt F l 0 →
      (∀ (z : ℂ) (m : ℕ), 0 < m → F^[m] z = z → (∀ j, ‖F^[j] z‖ < 1) → z = 0) →
      ∀ q q' : ℕ, X ≤ q → 2 ≤ q → q ≤ q' →
      (∀ k, 0 < k → k < q → 2 / (q : ℝ) ≤ ‖l ^ k - 1‖) →
      (∀ k, 0 < k → k < q' → 2 / (q' : ℝ) ≤ ‖l ^ k - 1‖) →
      Real.exp (-C * (q : ℝ) ^ d) ≤ ‖l ^ q - 1‖ → ‖l ^ q - 1‖ ≤ 2 * Real.pi / q' →
      ∀ ρ : ℝ, ρ ≤ 1 → 1 / 2 ≤ ρ - 9 * (1 / √q) →
      (∃ χ f, St F l ρ (1 / (q : ℝ) ^ (2 * d + 10)) χ f) →
      ∃ χ f, St F l (ρ - 9 * (1 / √q)) (1 / (q' : ℝ) ^ (2 * d + 10)) χ f := by
  obtain ⟨X, hX⟩ := exists_num hC d
  refine ⟨X, fun F hF hcyc q q' hXq hq hqq hsep hsep' h1 h2 ρ hρ1 hρ ⟨χ, f, S⟩ => ?_⟩
  obtain ⟨N, w, hN, hw2, hw1, hw⟩ := Cr.Levels.exists_weights hl hq hsep
  obtain ⟨N', w', hN', hw2', hw1', hw'⟩ := Cr.Levels.exists_weights hl (hq.trans hqq) hsep'
  obtain ⟨M, δ, Δ, H, herr⟩ := hX q q' N N' hXq hqq _ h1 h2 hN hN'
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  obtain ⟨χ', f', S'⟩ := S.step hl hirr hF hcyc (by omega) (by omega : 0 < q') (by positivity)
    H.eta_half (by positivity) hρ1 hρ H.M_pos H.G_le H.mu_le H.e_le H.log_le hw2 hw1 hw
    hw2' hw1' hw' H.delta H.delta_nonneg H.delta_le (Nat.le_mul_of_pos_right N' (by omega))
    H.long H.Delta_le
  exact ⟨χ', f', S'.mono herr⟩

/-- A quadratic polynomial without small cycles, whose multiplier satisfies an exponential
lower bound on `‖l^q - 1‖`, is linearizable. -/
private theorem lin_of_noSmall {l : ℂ} (hl : ‖l‖ = 1) (hirr : ∀ q : ℕ, 0 < q → l ^ q ≠ 1) {r : ℝ}
    (hr : 0 < r) (hns : NoSmall l r) {C : ℝ} {d : ℕ} (hC : 0 < C)
    (hb : ∀ q : ℕ, 0 < q → Real.exp (-C * (q : ℝ) ^ d) ≤ ‖l ^ q - 1‖) : Lin l := by
  obtain ⟨q, hqm, hpos, hsep, hclose, hdouble⟩ := Cr.Levels.exists_levels hl hirr
  obtain ⟨X, hX⟩ := step_level hl hirr hC d
  have hsum := (level_summable hpos hdouble).mul_left 9
  have hqt : Tendsto (fun n => (q n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hqm.tendsto_atTop
  obtain ⟨n₀, ⟨hn1, hn2⟩, hn3⟩ := ((hqt.eventually_ge_atTop X).and
    (hqm.tendsto_atTop.eventually_ge_atTop 2) |>.and
    ((tendsto_sum_nat_add fun n => 9 * (1 / √(q n : ℝ))).eventually_le_const
      (show (0 : ℝ) < 1 / 2 by norm_num))).exists
  have hpart : ∀ k, ∑ i ∈ Finset.range k, 9 * (1 / √(q (i + n₀) : ℝ)) ≤ 1 / 2 := fun k =>
    (((summable_nat_add_iff n₀).2 hsum).sum_le_tsum _ fun i _ => by positivity).trans hn3
  have hq0 : (0 : ℝ) < q n₀ := by exact_mod_cast hpos n₀
  obtain ⟨s, hs, hsr, hsq⟩ : ∃ s : ℝ, 0 < s ∧ s ≤ r ∧ s ≤ 1 / (q n₀ : ℝ) ^ (2 * d + 10) :=
    ⟨min r (1 / (q n₀ : ℝ) ^ (2 * d + 10)), lt_min hr (by positivity), min_le_left _ _,
      min_le_right _ _⟩
  have hS : ∀ k, ∃ χ f, St (resc l s) l
      (1 - ∑ i ∈ Finset.range k, 9 * (1 / √(q (i + n₀) : ℝ)))
      (1 / (q (k + n₀) : ℝ) ^ (2 * d + 10)) χ f := by
    intro k
    induction k with
    | zero =>
      refine ⟨id, resc l s, ?_⟩
      rw [Finset.sum_range_zero, sub_zero, zero_add]
      exact resc_state hs hsq
    | succ k ih =>
      have hm : q n₀ ≤ q (k + n₀) := hqm.monotone (by omega)
      have hp := hpart (k + 1)
      rw [Finset.sum_range_succ] at hp ⊢
      have h0 : 0 ≤ ∑ i ∈ Finset.range k, 9 * (1 / √(q (i + n₀) : ℝ)) :=
        Finset.sum_nonneg fun i _ => by positivity
      rw [← sub_sub, show k + 1 + n₀ = k + n₀ + 1 by ring]
      exact hX _ (resc_deriv l s) (resc_noCycle hs hsr hns) _ _
        (hn1.trans (by exact_mod_cast hm)) (hn2.trans hm) (hqm.monotone (Nat.le_succ _))
        (hsep _) (hsep _) (hb _ (hpos _)) (hclose _) _ (by linarith) (by linarith) ih
  choose χ f hSt using hS
  have hη : Tendsto (fun k => 1 / (q (k + n₀) : ℝ) ^ (2 * d + 10)) atTop (𝓝 0) := by
    simp_rw [one_div]
    exact tendsto_inv_atTop_zero.comp ((tendsto_pow_atTop (by omega)).comp
      (hqt.comp (tendsto_add_atTop_nat n₀)))
  obtain ⟨φ, hφd, hφ0, hφ1, hφ⟩ := limit_state hl (resc_cont l s)
    (fun k => by linarith [hpart k]) hη hSt
  exact lin_of_resc hs hφd hφ0 hφ1 hφ

end Cr.LinPart
end

/-! ### The fixed point and the critical point when `Q` is not linearizable -/

section

open Set Metric Filter Topology Complex

namespace Cr.Zero

variable {l : ℂ}

/-- The derivative of an iterate at the fixed point `0`. -/
private theorem hasDerivAt_iter_zero (l : ℂ) (n : ℕ) : HasDerivAt (Q l)^[n] (l ^ n) 0 := by
  have h : HasDerivAt (Q l) l 0 := by simpa using hasDerivAt_Q l 0
  exact HasDerivAt.iterate _ h (Q_zero l) n

/-- Normalized Cesàro means of the iterates. -/
private noncomputable def P (l : ℂ) (n : ℕ) (z : ℂ) : ℂ :=
  ((n + 1 : ℕ) : ℂ)⁻¹ * ∑ j ∈ Finset.range (n + 1), l⁻¹ ^ j * (Q l)^[j] z

/-- The means fix `0`. -/
private theorem P_zero (l : ℂ) (n : ℕ) : P l n 0 = 0 := by simp [P, iter_zero]

/-- The means are entire. -/
private theorem differentiable_P (l : ℂ) (n : ℕ) : Differentiable ℂ (P l n) :=
  (Differentiable.fun_sum fun j _ => (differentiable_iter l j).const_mul _).const_mul _

/-- The means have derivative one at `0`. -/
private theorem deriv_P (hl0 : l ≠ 0) (n : ℕ) : deriv (P l n) 0 = 1 := by
  have h1 : HasDerivAt (P l n)
      (((n + 1 : ℕ) : ℂ)⁻¹ * ∑ j ∈ Finset.range (n + 1), l⁻¹ ^ j * l ^ j) 0 :=
    (HasDerivAt.fun_sum fun j _ => (hasDerivAt_iter_zero l j).const_mul _).const_mul _
  have h2 : ∀ j ∈ Finset.range (n + 1), l⁻¹ ^ j * l ^ j = 1 := fun j _ => by
    rw [← mul_pow, inv_mul_cancel₀ hl0, one_pow]
  have h3 : ((n + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast n.succ_ne_zero
  rw [h1.deriv, Finset.sum_congr rfl h2, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    mul_one, inv_mul_cancel₀ h3]

/-- The means are bounded on the filled Julia set. -/
private theorem norm_P_le (hl : ‖l‖ = 1) (n : ℕ) {z : ℂ} (hz : z ∈ K l) : ‖P l n z‖ ≤ 2 := by
  have h1 : ‖∑ j ∈ Finset.range (n + 1), l⁻¹ ^ j * (Q l)^[j] z‖ ≤ ((n + 1 : ℕ) : ℝ) * 2 := by
    refine (norm_sum_le_of_le (f := fun j => l⁻¹ ^ j * (Q l)^[j] z) (n := fun _ => 2) _
      fun j _ => ?_).trans (by simp)
    rw [norm_mul, norm_pow, norm_inv, hl, inv_one, one_pow, one_mul]
    exact (mem_K_iff hl.le).1 hz j
  rw [P, norm_mul, norm_inv, Complex.norm_natCast, inv_mul_le_iff₀ (by positivity)]
  exact h1

/-- The means nearly conjugate `Q l` to its linear part. -/
private theorem norm_P_Q_sub_le (hl : ‖l‖ = 1) (n : ℕ) {z : ℂ} (hz : z ∈ K l) :
    ‖P l n (Q l z) - l * P l n z‖ ≤ 4 * (1 / ((n : ℝ) + 1)) := by
  have hl0 : l ≠ 0 := norm_ne_zero_iff.1 (by rw [hl]; exact one_ne_zero)
  have h1 : P l n (Q l z) - l * P l n z =
      ((n + 1 : ℕ) : ℂ)⁻¹ * (l * (l⁻¹ ^ (n + 1) * (Q l)^[n + 1] z - z)) := by
    have h2 := Finset.sum_range_sub (fun j => l⁻¹ ^ j * (Q l)^[j] z) (n + 1)
    simp only [pow_zero, one_mul, Function.iterate_zero, id] at h2
    rw [← h2, P, P, mul_left_comm l, ← mul_sub, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Function.iterate_succ_apply, mul_sub, pow_succ', ← mul_assoc l, ← mul_assoc l,
      mul_inv_cancel_left₀ hl0]
  have h3 := (mem_K_iff hl.le).1 hz
  have h4 : ‖l⁻¹ ^ (n + 1) * (Q l)^[n + 1] z - z‖ ≤ 2 + 2 := by
    refine (norm_sub_le _ _).trans (add_le_add ?_ (h3 0))
    rw [norm_mul, norm_pow, norm_inv, hl, inv_one, one_pow, one_mul]
    exact h3 (n + 1)
  rw [h1, norm_mul, norm_mul, hl, one_mul, norm_inv, Complex.norm_natCast, one_div, mul_comm]
  push_cast
  exact mul_le_mul_of_nonneg_right (h4.trans (by norm_num)) (by positivity)

/-- A normal limit of the means linearizes `Q l` from the other side. -/
private theorem exists_limit (hl : ‖l‖ = 1) {ρ : ℝ} (hρ : 0 < ρ) (hK : ball 0 ρ ⊆ K l) :
    ∃ ψ : ℂ → ℂ, DifferentiableOn ℂ ψ (ball 0 ρ) ∧ ψ 0 = 0 ∧ deriv ψ 0 = 1 ∧
      ∀ z ∈ ball (0 : ℂ) ρ, Q l z ∈ ball (0 : ℂ) ρ → ψ (Q l z) = l * ψ z := by
  have hl0 : l ≠ 0 := norm_ne_zero_iff.1 (by rw [hl]; exact one_ne_zero)
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) ρ := mem_ball_self hρ
  obtain ⟨s, hs, ψ, hψ, hlim⟩ := MathlibExt.Analysis.Complex.NormalFamilies.montel
    (isOpen_ball (x := (0 : ℂ)) (ε := ρ)) (P l) (fun n => (differentiable_P l n).differentiableOn)
    (MathlibExt.Analysis.Complex.NormalFamilies.isLocallyUniformlyBoundedOn_of_forall_norm_le
      isOpen_ball zero_le_two fun n y hy => norm_P_le hl n (hK hy))
  have hpt : ∀ z ∈ ball (0 : ℂ) ρ, Tendsto (fun n => P l (s n) z) atTop (𝓝 (ψ z)) :=
    fun z hz => hlim.tendsto_at hz
  have hd := (hlim.deriv (Eventually.of_forall fun n =>
    (differentiable_P l (s n)).differentiableOn) isOpen_ball).tendsto_at h0
  refine ⟨ψ, hψ, ?_, ?_, fun z hz hQz => ?_⟩
  · exact tendsto_nhds_unique (hpt 0 h0) (by simp [P_zero])
  · refine tendsto_nhds_unique hd ?_
    simp only [Function.comp_apply, deriv_P hl0]
    exact tendsto_const_nhds
  · have h1 : Tendsto (fun n => P l (s n) (Q l z) - l * P l (s n) z) atTop
        (𝓝 (ψ (Q l z) - l * ψ z)) := (hpt _ hQz).sub ((hpt z hz).const_mul l)
    have h2 : Tendsto (fun n : ℕ => 4 * (1 / ((s n : ℝ) + 1))) atTop (𝓝 0) := by
      have h3 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hs.tendsto_atTop
      simpa using h3.const_mul 4
    have h3 := squeeze_zero_norm (fun n => norm_P_Q_sub_le hl (s n) (hK hz)) h2
    exact sub_eq_zero.1 (tendsto_nhds_unique h1 h3)

/-- A holomorphic germ tangent to the identity has a holomorphic local inverse. -/
private theorem exists_inverse {ψ : ℂ → ℂ} (hψ : AnalyticAt ℂ ψ 0) (h0 : ψ 0 = 0)
    (h1 : deriv ψ 0 = 1) :
    ∃ φ : ℂ → ℂ, AnalyticAt ℂ φ 0 ∧ φ 0 = 0 ∧ deriv φ 0 = 1 ∧
      (∀ᶠ z in 𝓝 0, φ (ψ z) = z) ∧ ∀ᶠ z in 𝓝 0, ψ (φ z) = z := by
  have hd : HasStrictDerivAt ψ 1 0 := h1 ▸ hψ.hasStrictDerivAt
  have hne : deriv ψ 0 ≠ 0 := by rw [h1]; exact one_ne_zero
  have ha := hψ.analyticAt_localInverse hne
  have hl := (hψ.hasStrictDerivAt.hasStrictFDerivAt_equiv hne).eventually_left_inverse
  have hr := (hψ.hasStrictDerivAt.hasStrictFDerivAt_equiv hne).eventually_right_inverse
  have hi := (hψ.hasStrictDerivAt.to_localInverse hne).hasDerivAt.deriv
  rw [h0] at ha hr hi
  refine ⟨_, ha, ?_, ?_, hl, hr⟩
  · have := hl.self_of_nhds
    rwa [h0] at this
  · rw [hi, h1, inv_one]

/-- If `0` is interior to the filled Julia set then `Q l` is linearizable. -/
private theorem lin_of_mem_interior (hl : ‖l‖ = 1) (h : (0 : ℂ) ∈ interior (K l)) : Lin l := by
  obtain ⟨ρ, hρ, hK⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 h)
  obtain ⟨ψ, hψ, h0, h1, hc⟩ := exists_limit hl hρ hK
  have hb : ball (0 : ℂ) ρ ∈ 𝓝 (0 : ℂ) := ball_mem_nhds 0 hρ
  obtain ⟨φ, ha, hφ0, hφ1, hleft, hright⟩ :=
    exists_inverse (hψ.analyticAt hb) h0 h1
  have tφ : Tendsto φ (𝓝 0) (𝓝 0) := by simpa [hφ0] using ha.continuousAt.tendsto
  have tQ : Tendsto (Q l) (𝓝 0) (𝓝 0) := by
    simpa [Q_zero] using (continuous_Q l).tendsto 0
  have hev : ∀ᶠ z in 𝓝 (0 : ℂ), AnalyticAt ℂ φ z ∧ Q l (φ z) = φ (l * z) := by
    filter_upwards [ha.eventually_analyticAt, hright, tφ.eventually hb,
      (tQ.comp tφ).eventually hb, (tQ.comp tφ).eventually hleft] with z z1 z2 z3 z4 z5
    refine ⟨z1, ?_⟩
    have h2 := hc (φ z) z3 z4
    rw [z2] at h2
    rw [← h2]
    exact z5.symm
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1 hev
  exact ⟨φ, r, hr, fun z hz => (hball z hz).1.differentiableAt.differentiableWithinAt, hφ0, hφ1,
    fun z hz => (hball z hz).2⟩

/-- `0` is not interior to `K` when `Q l` is not linearizable. -/
private theorem zero_notMem_interior {l : ℂ} (hl : ‖l‖ = 1) (hirr : ∀ q : ℕ, 0 < q → l ^ q ≠ 1)
    (hlin : ¬ Lin l) : (0 : ℂ) ∉ interior (K l) := by
  have _ := hirr
  exact fun h => hlin (lin_of_mem_interior hl h)

/-! ### The critical point -/

/-- A point outside `K` has its whole orbit away from `0`. -/
private theorem exists_away (hl : ‖l‖ = 1) {c : ℂ} (hc : c ∉ K l) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ ∀ n, ε ≤ ‖(Q l)^[n] c‖ := by
  have hne : ∀ n, 0 < ‖(Q l)^[n] c‖ := fun n => norm_pos_iff.2 fun h =>
    hc ((iter_mem_K_iff n).1 (h ▸ zero_mem_K l))
  have hfin : ∀ m : ℕ, ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ ∀ n < m, ε ≤ ‖(Q l)^[n] c‖ := fun m => by
    induction m with
    | zero => exact ⟨1, one_pos, le_rfl, by simp⟩
    | succ m ih =>
      obtain ⟨ε, h1, h2, h3⟩ := ih
      refine ⟨min ε ‖(Q l)^[m] c‖, lt_min h1 (hne m), (min_le_left _ _).trans h2, fun n hn => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hn with h | rfl
      · exact (min_le_left _ _).trans (h3 n h)
      · exact min_le_right _ _
  have hesc : ∃ m, 2 < ‖(Q l)^[m] c‖ := by
    by_contra h
    push Not at h
    exact hc ((mem_K_iff hl.le).2 h)
  obtain ⟨m, hm⟩ := hesc
  obtain ⟨ε, h1, h2, h3⟩ := hfin m
  refine ⟨ε, h1, h2, fun n => ?_⟩
  rcases lt_or_ge n m with h | h
  · exact h3 n h
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' h
    rw [Function.iterate_add_apply]
    have h4 := norm_iter_ge hl.le hm k
    have h5 : 1 ≤ (‖(Q l)^[m] c‖ - 1) ^ k := one_le_pow₀ (by linarith)
    nlinarith

/-- One step of the construction of inverse branches. -/
private theorem branch_step (hl0 : l ≠ 0) {ε : ℝ} (hε : 0 < ε) {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (ball 0 ε)) (hg0 : g 0 = 0)
    (hne : ∀ x ∈ ball (0 : ℂ) ε, g x - -l ^ 2 / 4 ≠ 0) :
    ∃ g' : ℂ → ℂ, DifferentiableOn ℂ g' (ball 0 ε) ∧ g' 0 = 0 ∧
      ∀ x ∈ ball (0 : ℂ) ε, Q l (g' x) = g x := by
  have hl2 : l / 2 ≠ 0 := div_ne_zero hl0 two_ne_zero
  have ha : exp (2 * log (l / 2)) = g 0 - -l ^ 2 / 4 := by
    rw [two_mul, exp_add, exp_log hl2, hg0]; ring
  obtain ⟨L, hL, hLa, hLe⟩ := MathlibExt.Analysis.Complex.exists_log_of_ne_zero_on_ball 0 ε
    (fun x => g x - -l ^ 2 / 4) (hg.sub_const _) hne _ ha (mem_ball_self hε)
  refine ⟨fun x => -l / 2 + exp (L x / 2), ((hL.div_const 2).cexp).const_add _, ?_, fun x hx => ?_⟩
  · beta_reduce
    rw [hLa, mul_div_cancel_left₀ _ two_ne_zero, exp_log hl2]; ring
  · have h1 : exp (L x / 2) ^ 2 = g x - -l ^ 2 / 4 := by
      rw [← exp_nat_mul, ← hLe x hx]; congr 1; push_cast; ring
    rw [Q_eq_sq, add_sub_cancel_left, h1, sub_add_cancel]

/-- Inverse branches of all iterates on a disc avoiding the critical orbit. -/
private theorem exists_branch (hl0 : l ≠ 0) {ε : ℝ} (hε : 0 < ε)
    (haway : ∀ n, ε ≤ ‖(Q l)^[n] (-l / 2)‖) (n : ℕ) :
    ∃ g : ℂ → ℂ, DifferentiableOn ℂ g (ball 0 ε) ∧ g 0 = 0 ∧
      ∀ x ∈ ball (0 : ℂ) ε, (Q l)^[n] (g x) = x := by
  induction n with
  | zero => exact ⟨id, differentiableOn_id, rfl, fun x _ => rfl⟩
  | succ n ih =>
    obtain ⟨g, hg, hg0, hgi⟩ := ih
    obtain ⟨g', h1, h2, h3⟩ := branch_step hl0 hε hg hg0 fun x hx h => by
      have h4 : Q l (-l / 2) = g x := by
        rw [Q_eq_sq, sub_self, sub_eq_zero.1 h]; ring
      have h5 := haway (n + 1)
      rw [Function.iterate_succ_apply, h4, hgi x hx] at h5
      exact absurd (mem_ball_zero_iff.1 hx) (not_lt.2 h5)
    refine ⟨g', h1, h2, fun x hx => ?_⟩
    rw [Function.iterate_succ_apply, h3 x hx, hgi x hx]

/-- Koebe's theorem for an inverse branch: iterates map a fixed disc into a fixed disc. -/
private theorem iter_mapsTo (hl : ‖l‖ = 1) {ε : ℝ} (hε : 0 < ε) {n : ℕ} {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (ball 0 ε)) (hg0 : g 0 = 0)
    (hgi : ∀ x ∈ ball (0 : ℂ) ε, (Q l)^[n] (g x) = x) {z : ℂ} (hz : z ∈ ball (0 : ℂ) (ε / 4)) :
    (Q l)^[n] z ∈ ball (0 : ℂ) ε := by
  have hε' : (ε : ℂ) ≠ 0 := by exact_mod_cast hε.ne'
  have hd : HasDerivAt g (deriv g 0) 0 :=
    (hg.differentiableAt (ball_mem_nhds 0 hε)).hasDerivAt
  have h1 : l ^ n * deriv g 0 = 1 := by
    have h2 : HasDerivAt ((Q l)^[n] ∘ g) (l ^ n * deriv g 0) 0 :=
      HasDerivAt.comp 0 (by rw [hg0]; exact hasDerivAt_iter_zero l n) hd
    have h3 : (Q l)^[n] ∘ g =ᶠ[𝓝 0] id := by
      filter_upwards [ball_mem_nhds (0 : ℂ) hε] with x hx using hgi x hx
    exact (h2.congr_of_eventuallyEq h3.symm).unique (hasDerivAt_id 0)
  have h2 : ‖deriv g 0‖ = 1 := by
    have := congrArg norm h1
    rwa [norm_mul, norm_pow, hl, one_pow, one_mul, norm_one] at this
  set a : ℂ := ε * deriv g 0 with ha
  have ha0 : a ≠ 0 := mul_ne_zero hε' (norm_ne_zero_iff.1 (by rw [h2]; exact one_ne_zero))
  have han : ‖a‖ = ε := by rw [ha, norm_mul, h2, mul_one, norm_real, Real.norm_of_nonneg hε.le]
  have hm : MapsTo (fun x : ℂ => ε * x) (ball 0 1) (ball 0 ε) := fun x hx => by
    rw [mem_ball_zero_iff] at hx ⊢
    rw [norm_mul, norm_real, Real.norm_of_nonneg hε.le]
    nlinarith
  have hq := MathlibExt.Analysis.Complex.KoebeQuarterWanted.koebe_quarter
    (fun x => g (ε * x) / a)
    ((hg.comp ((differentiable_id.const_mul _).differentiableOn) hm).div_const a)
    (fun x hx y hy hxy => by
      have h3 := (div_left_inj₀ ha0).1 hxy
      have h4 := congrArg (Q l)^[n] h3
      rw [hgi _ (hm hx), hgi _ (hm hy)] at h4
      exact mul_left_cancel₀ hε' h4) (by simp [hg0])
    (by
      have h3 : HasDerivAt (fun x : ℂ => ε * x) ε 0 := by
        simpa using (hasDerivAt_id (0 : ℂ)).const_mul (ε : ℂ)
      have h4 : HasDerivAt (fun x => g (ε * x)) (deriv g 0 * ε) 0 :=
        HasDerivAt.comp 0 (by rw [mul_zero]; exact hd) h3
      rw [(h4.div_const a).deriv, mul_comm, ← ha, div_self ha0])
  have hz' : z / a ∈ ball (0 : ℂ) (1 / 4) := by
    rw [mem_ball_zero_iff] at hz ⊢
    rw [norm_div, han, div_lt_iff₀ hε]
    linarith
  obtain ⟨x, hx, hxz⟩ := hq hz'
  rw [← (div_left_inj₀ ha0).1 hxz, hgi _ (hm hx)]
  exact hm hx

/-- The critical point lies in `K` when `Q l` is not linearizable. -/
private theorem crit_mem_K {l : ℂ} (hl : ‖l‖ = 1) (hirr : ∀ q : ℕ, 0 < q → l ^ q ≠ 1)
    (hlin : ¬ Lin l) : -l / 2 ∈ K l := by
  by_contra hc
  have hl0 : l ≠ 0 := norm_ne_zero_iff.1 (by rw [hl]; exact one_ne_zero)
  obtain ⟨ε, hε, -, haway⟩ := exists_away hl hc
  refine zero_notMem_interior hl hirr hlin (mem_interior_iff_mem_nhds.2 ?_)
  filter_upwards [ball_mem_nhds (0 : ℂ) (show 0 < ε / 4 by positivity)] with z hz
  refine ⟨ε, fun n => ?_⟩
  obtain ⟨g, hg, hg0, hgi⟩ := exists_branch hl0 hε haway n
  exact (mem_ball_zero_iff.1 (iter_mapsTo hl hε hg hg0 hgi hz)).le

end Cr.Zero
end

/-! ### Components of the interior of the filled Julia set -/

section

open Set Metric Filter Topology Complex

namespace Cr.CompPart

/-- The frontier of a component of an open set lies in the frontier of the set. -/
private theorem frontier_cc_subset {U : Set ℂ} (hU : IsOpen U) (x : ℂ) :
    frontier (connectedComponentIn U x) ⊆ frontier U := by
  intro y hy
  have ho := hU.connectedComponentIn (x := x)
  rw [ho.frontier_eq] at hy
  rw [hU.frontier_eq]
  refine ⟨closure_mono (connectedComponentIn_subset U x) hy.1, fun hyU => hy.2 ?_⟩
  obtain ⟨z, hz1, hz2⟩ := mem_closure_iff_nhds.1 hy.1 _
    (hU.connectedComponentIn.mem_nhds (mem_connectedComponentIn hyU))
  rw [connectedComponentIn_eq hz2, ← connectedComponentIn_eq hz1]
  exact mem_connectedComponentIn hyU

/-- Components are open. -/
private theorem isOpen_comp (l x : ℂ) : IsOpen (Comp l x) := isOpen_interior.connectedComponentIn

/-- Components are contained in the interior of `K`. -/
private theorem comp_subset_interior (l x : ℂ) : Comp l x ⊆ interior (K l) :=
  connectedComponentIn_subset _ _

/-- Components are contained in `K`. -/
private theorem comp_subset_K (l x : ℂ) : Comp l x ⊆ K l :=
  (comp_subset_interior l x).trans interior_subset

/-- Components are bounded. -/
private theorem isBounded_comp {l : ℂ} (hl : ‖l‖ = 1) (x : ℂ) : Bornology.IsBounded (Comp l x) :=
  (isCompact_K hl.le).isBounded.subset (comp_subset_K l x)

/-- The frontier of a component lies in the Julia set. -/
private theorem frontier_comp_subset {l : ℂ} (_hl : ‖l‖ = 1) (x : ℂ) :
    frontier (Comp l x) ⊆ frontier (K l) :=
  (frontier_cc_subset isOpen_interior x).trans frontier_interior_subset

/-- The closure of a component meets the interior of `K` only in the component. -/
private theorem mem_comp_of_mem_closure {l : ℂ} (hl : ‖l‖ = 1) {x y : ℂ}
    (hy : y ∈ closure (Comp l x))
    (hyi : y ∈ interior (K l)) : y ∈ Comp l x := by
  by_contra h
  have h1 : y ∈ frontier (Comp l x) := by
    rw [(isOpen_comp l x).frontier_eq]; exact ⟨hy, h⟩
  exact (frontier_comp_subset hl x h1).2 hyi

/-- `Q l` preserves and reflects the interior of `K`. -/
private theorem Q_mem_interior_iff {l z : ℂ} : Q l z ∈ interior (K l) ↔ z ∈ interior (K l) := by
  constructor
  · intro h
    refine mem_interior.2 ⟨Q l ⁻¹' interior (K l), fun w hw => ?_,
      isOpen_interior.preimage (continuous_Q l), h⟩
    exact Q_mem_K_iff.1 (interior_subset hw)
  · intro h
    refine mem_interior.2 ⟨Q l '' interior (K l), ?_, isOpenMap_Q l _ isOpen_interior,
      mem_image_of_mem _ h⟩
    rintro _ ⟨w, hw, rfl⟩
    exact Q_mem_K_iff.2 (interior_subset hw)

/-- Iterates preserve and reflect the interior of `K`. -/
private theorem iter_mem_interior_iff {l z : ℂ} (n : ℕ) :
    (Q l)^[n] z ∈ interior (K l) ↔ z ∈ interior (K l) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply', Q_mem_interior_iff, ih]

/-- `Q l` maps components onto components. -/
private theorem image_comp {l : ℂ} (hl : ‖l‖ = 1) {x : ℂ} (hx : x ∈ interior (K l)) :
    Q l '' Comp l x = Comp l (Q l x) := by
  have hsub : Q l '' Comp l x ⊆ interior (K l) := by
    rintro _ ⟨w, hw, rfl⟩
    exact Q_mem_interior_iff.2 (comp_subset_interior l x hw)
  have hxm : x ∈ Comp l x := mem_connectedComponentIn hx
  refine Subset.antisymm ?_ ?_
  · exact (isPreconnected_connectedComponentIn.image _
      (continuous_Q l).continuousOn).subset_connectedComponentIn (mem_image_of_mem _ hxm) hsub
  · refine isPreconnected_connectedComponentIn.subset_of_closure_inter_subset
      (isOpenMap_Q l _ (isOpen_comp l x))
      ⟨Q l x, mem_connectedComponentIn (Q_mem_interior_iff.2 hx), mem_image_of_mem _ hxm⟩ ?_
    rintro y ⟨hy, hyc⟩
    have hK : IsCompact (closure (Comp l x)) := (isBounded_comp hl x).isCompact_closure
    have h1 : closure (Q l '' Comp l x) ⊆ Q l '' closure (Comp l x) :=
      closure_minimal (image_mono subset_closure) (hK.image (continuous_Q l)).isClosed
    obtain ⟨v, hv, rfl⟩ := h1 hy
    exact mem_image_of_mem _ (mem_comp_of_mem_closure hl hv
      (Q_mem_interior_iff.1 (comp_subset_interior _ _ hyc)))

/-- Components of the complement of `K` are unbounded. -/
private theorem not_isBounded_cc_compl {l : ℂ} (hl : ‖l‖ = 1) {z : ℂ} (hz : z ∉ K l) :
    ¬ Bornology.IsBounded (connectedComponentIn (K l)ᶜ z) := by
  intro hb
  refine hz ((mem_K_iff hl.le).2 fun k => ?_)
  refine norm_le_of_forall_mem_frontier_norm_le hb (differentiable_iter l k).diffContOnCl
    (fun w hw => ?_) (subset_closure (mem_connectedComponentIn hz))
  have h1 := frontier_cc_subset (isClosed_K hl.le).isOpen_compl z hw
  rw [frontier_compl] at h1
  exact (mem_K_iff hl.le).1 ((isClosed_K hl.le).frontier_subset h1) k

/-- An unbounded preconnected plane set together with `∞` is preconnected in the sphere. -/
private theorem isPreconnected_insert_infty {S : Set ℂ} (hS : IsPreconnected S)
    (hb : ¬ Bornology.IsBounded S) :
    IsPreconnected (insert OnePoint.infty (((↑) : ℂ → OnePoint ℂ) '' S)) := by
  have h1 : IsPreconnected (((↑) : ℂ → OnePoint ℂ) '' S) :=
    hS.image _ OnePoint.continuous_coe.continuousOn
  refine h1.subset_closure (subset_insert _ _) (insert_subset ?_ subset_closure)
  rw [mem_closure_iff_nhds]
  intro t ht
  obtain ⟨s, ⟨-, hs⟩, hst⟩ := OnePoint.hasBasis_nhds_infty.mem_iff.1 ht
  have : ¬ S ⊆ s := fun h => hb (hs.isBounded.subset h)
  obtain ⟨z, hzS, hzs⟩ := not_subset.1 this
  exact ⟨z, hst (Or.inl (mem_image_of_mem _ hzs)), mem_image_of_mem _ hzS⟩

/-- The closed basin of infinity is connected in the sphere. -/
private theorem isPreconnected_closure_compl {l : ℂ} (hl : ‖l‖ = 1) :
    IsPreconnected (insert OnePoint.infty (((↑) : ℂ → OnePoint ℂ) '' closure (K l)ᶜ)) := by
  have h1 : IsPreconnected (insert OnePoint.infty (((↑) : ℂ → OnePoint ℂ) '' (K l)ᶜ)) := by
    refine isPreconnected_of_forall OnePoint.infty ?_
    rintro y (rfl | ⟨z, hz, rfl⟩)
    · exact ⟨{OnePoint.infty}, by simp, rfl, rfl, isPreconnected_singleton⟩
    · refine ⟨_, insert_subset_insert (image_mono (connectedComponentIn_subset (K l)ᶜ z)),
        mem_insert _ _, Or.inr (mem_image_of_mem _ (mem_connectedComponentIn hz)),
        isPreconnected_insert_infty isPreconnected_connectedComponentIn
          (not_isBounded_cc_compl hl hz)⟩
  refine h1.subset_closure (insert_subset_insert (image_mono subset_closure))
    (insert_subset (subset_closure (mem_insert _ _)) ?_)
  exact (image_closure_subset_closure_image OnePoint.continuous_coe).trans
    (closure_mono (subset_insert _ _))

/-- The frontier of a nonempty component is nonempty. -/
private theorem frontier_comp_nonempty {l : ℂ} (hl : ‖l‖ = 1) {x : ℂ} (hx : x ∈ interior (K l)) :
    (frontier (Comp l x)).Nonempty := by
  refine nonempty_frontier_iff.2 ⟨⟨x, mem_connectedComponentIn hx⟩, fun h => ?_⟩
  have := comp_subset_K l x (h ▸ mem_univ (3 : ℂ))
  have := K_subset hl.le this
  rw [mem_closedBall_zero_iff] at this
  norm_num at this

/-- The complement of a component in the sphere is connected. -/
private theorem isConnected_compl_comp {l : ℂ} (hl : ‖l‖ = 1) (x : ℂ) :
    IsConnected (((↑) : ℂ → OnePoint ℂ) '' Comp l x)ᶜ := by
  have hinf : OnePoint.infty ∈ (((↑) : ℂ → OnePoint ℂ) '' Comp l x)ᶜ := by simp
  have hJ : (((↑) : ℂ → OnePoint ℂ) '' closure (K l)ᶜ) ⊆
      (((↑) : ℂ → OnePoint ℂ) '' Comp l x)ᶜ := by
    rintro _ ⟨z, hz, rfl⟩ ⟨w, hw, hwz⟩
    rw [OnePoint.coe_injective hwz] at hw
    rw [closure_compl] at hz
    exact hz (comp_subset_interior l x hw)
  refine ⟨⟨_, hinf⟩, isPreconnected_of_forall OnePoint.infty fun y hy => ?_⟩
  induction y using OnePoint.rec with
  | infty => exact ⟨_, singleton_subset_iff.2 hinf, rfl, rfl, isPreconnected_singleton⟩
  | coe z =>
    by_cases hz : z ∈ interior (K l)
    · have hzx : z ∉ Comp l x := fun h => hy (mem_image_of_mem _ h)
      obtain ⟨w, hw⟩ := frontier_comp_nonempty hl hz
      have hwJ : w ∈ closure (K l)ᶜ := by
        rw [closure_compl]; exact (frontier_comp_subset hl z hw).2
      refine ⟨insert OnePoint.infty (((↑) : ℂ → OnePoint ℂ) '' closure (K l)ᶜ) ∪
        ((↑) : ℂ → OnePoint ℂ) '' closure (Comp l z), ?_, Or.inl (mem_insert _ _),
        Or.inr (mem_image_of_mem _ (subset_closure (mem_connectedComponentIn hz))),
        (isPreconnected_closure_compl hl).union (w : OnePoint ℂ)
          (Or.inr (mem_image_of_mem _ hwJ)) (mem_image_of_mem _ (frontier_subset_closure hw))
          (isPreconnected_connectedComponentIn.closure.image _
            OnePoint.continuous_coe.continuousOn)⟩
      refine union_subset (insert_subset hinf hJ) ?_
      rintro _ ⟨u, hu, rfl⟩ ⟨v, hv, hvu⟩
      rw [OnePoint.coe_injective hvu] at hv
      have h1 := mem_comp_of_mem_closure hl hu (comp_subset_interior l x hv)
      apply hzx
      change z ∈ connectedComponentIn _ x
      rw [connectedComponentIn_eq hv, ← connectedComponentIn_eq h1]
      exact mem_connectedComponentIn hz
    · refine ⟨_, insert_subset hinf hJ, mem_insert _ _, Or.inr (mem_image_of_mem _ ?_),
        isPreconnected_closure_compl hl⟩
      rw [closure_compl]; exact hz

/-- Holomorphic functions on a component have primitives. -/
private theorem exists_primitive_comp {l : ℂ} (hl : ‖l‖ = 1) (x : ℂ) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Comp l x)) :
    ∃ F : ℂ → ℂ, ∀ z ∈ Comp l x, HasDerivAt F (f z) z :=
  MathlibExt.Dynamics.CubicParameterJordanBoundary.exists_primitive (isOpen_comp l x)
    isPreconnected_connectedComponentIn (isConnected_compl_comp hl x) hf

/-- Nonvanishing holomorphic functions on a component have logarithms. -/
private theorem exists_log_comp {l : ℂ} (hl : ‖l‖ = 1) (x : ℂ) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Comp l x)) (h0 : ∀ z ∈ Comp l x, f z ≠ 0) :
    ∃ L : ℂ → ℂ, DifferentiableOn ℂ L (Comp l x) ∧ ∀ z ∈ Comp l x, exp (L z) = f z := by
  obtain ⟨L, h1, h2⟩ := MathlibExt.Dynamics.CubicParameterJordanBoundary.exists_log
    (isOpen_comp l x) isPreconnected_connectedComponentIn (isConnected_compl_comp hl x) hf h0
  exact ⟨L, h1, fun z hz => (h2 z hz).symm⟩

/-- If a component meets its image under `z ↦ -l - z`, it contains that image. -/
private theorem sigma_mem_comp {l x y : ℂ} (hy : y ∈ Comp l x) (hy' : -l - y ∈ Comp l x) {z : ℂ}
    (hz : z ∈ Comp l x) : -l - z ∈ Comp l x := by
  have h1 : IsPreconnected ((fun w => -l - w) '' Comp l x) :=
    isPreconnected_connectedComponentIn.image _ (by fun_prop)
  have h2 : (fun w => -l - w) '' Comp l x ⊆ interior (K l) := by
    rintro _ ⟨w, hw, rfl⟩
    refine Q_mem_interior_iff.1 ?_
    rw [Q_sigma]
    exact Q_mem_interior_iff.2 (comp_subset_interior l x hw)
  have h3 := h1.subset_connectedComponentIn (mem_image_of_mem _ hy) h2 (mem_image_of_mem _ hz)
  rwa [← connectedComponentIn_eq hy'] at h3

/-- `Q l` is injective on a component which misses the critical point. -/
private theorem injOn_comp {l : ℂ} (hl : ‖l‖ = 1) {x : ℂ} (hc : -l / 2 ∉ Comp l x) :
    InjOn (Q l) (Comp l x) := by
  intro a ha b hb hab
  rcases Q_eq_Q_iff.1 hab with h | h
  · exact h
  exfalso
  have hs : ∀ z ∈ Comp l x, -l - z ∈ Comp l x := fun z hz => sigma_mem_comp hb (h ▸ ha) hz
  obtain ⟨L, hL, hLe⟩ := exists_log_comp hl x (f := fun z => z + l / 2) (by fun_prop)
    fun z hz h0 => hc (by rwa [show -l / 2 = z by linear_combination -h0])
  have he : ∀ z ∈ Comp l x, exp (L (-l - z) - L z) = -1 := fun z hz => by
    have h0 : z + l / 2 ≠ 0 := fun h0 => hc (by rwa [show -l / 2 = z by linear_combination -h0])
    rw [exp_sub, hLe z hz, hLe _ (hs z hz), div_eq_iff h0]
    ring
  have hcont : ContinuousOn (fun z => (L (-l - z) - L z).im) (Comp l x) :=
    continuous_im.comp_continuousOn ((hL.continuousOn.comp (by fun_prop) hs).sub hL.continuousOn)
  have hodd : (L (-l - (-l - b)) - L (-l - b)).im = -(L (-l - b) - L b).im := by
    rw [sub_sub_cancel, ← neg_im, neg_sub]
  have h0 : (0 : ℝ) ∈ (fun z => (L (-l - z) - L z).im) '' Comp l x := by
    have hp : IsPreconnected (Comp l x) := isPreconnected_connectedComponentIn
    rcases le_total (L (-l - b) - L b).im 0 with h1 | h1
    · exact hp.intermediate_value hb (hs b hb) hcont ⟨h1, by simp only [hodd]; linarith⟩
    · exact hp.intermediate_value (hs b hb) hb hcont ⟨by simp only [hodd]; linarith, h1⟩
  obtain ⟨z, hz, hz0⟩ := h0
  have h2 := he z hz
  have h3 : Real.exp (L (-l - z) - L z).re = 1 := by
    rw [← norm_exp, h2, norm_neg, norm_one]
  have h4 : L (-l - z) - L z = 0 := Complex.ext (Real.exp_eq_one_iff _ |>.1 h3) hz0
  rw [h4, exp_zero] at h2
  norm_num at h2

end Cr.CompPart
end

/-! ### Cauchy transforms of bounded densities -/

section

open Set Metric Filter Topology Complex MeasureTheory

namespace Cr.Sul

/-- The Cauchy transform of a density. -/
private noncomputable def cau (μ : ℂ → ℂ) (z : ℂ) : ℂ := ∫ ζ, μ ζ / (ζ - z)

/-- Bounded measurable densities supported in the closed disc of radius `2`. -/
private structure Dens (μ : ℂ → ℂ) (M : ℝ) : Prop where
  meas : Measurable μ
  supp : ∀ z, 2 < ‖z‖ → μ z = 0
  bdd : ∀ z, ‖μ z‖ ≤ M

variable {μ ν : ℂ → ℂ} {M N : ℝ}

/-- The bound of a density is nonnegative. -/
private theorem Dens.nonneg (h : Dens μ M) : 0 ≤ M := (norm_nonneg _).trans (h.bdd 0)

/-- A density is dominated by a multiple of an indicator function. -/
private theorem Dens.norm_le (h : Dens μ M) (z : ℂ) :
    ‖μ z‖ ≤ (closedBall (0 : ℂ) 2).indicator (fun _ => M) z := by
  by_cases hz : z ∈ closedBall (0 : ℂ) 2
  · rw [indicator_of_mem hz]; exact h.bdd z
  · rw [indicator_of_notMem hz, h.supp z (by simpa using hz), norm_zero]

/-- The indicator function of the disc is integrable. -/
private theorem integrable_ind (M : ℝ) :
    Integrable ((closedBall (0 : ℂ) 2).indicator fun _ => M) :=
  (integrable_indicator_iff measurableSet_closedBall).2
    (integrableOn_const (isCompact_closedBall _ _).measure_lt_top.ne)

/-- A density is integrable. -/
private theorem Dens.integrable (h : Dens μ M) : Integrable μ :=
  (integrable_ind M).mono' h.meas.aestronglyMeasurable (Eventually.of_forall h.norm_le)

/-- The function `1 / z` is locally integrable in the plane. -/
private theorem integrableOn_inv (r : ℝ) : IntegrableOn (fun z : ℂ => ‖z‖⁻¹) (ball 0 r) := by
  refine integrableOn_ball_of_norm_le_rpow (C := 1) (α := 1) (by simp) (by simp)
    (Eventually.of_forall fun z => ?_) (measurable_norm.inv.aestronglyMeasurable)
  rw [Real.rpow_neg_one, one_mul, norm_inv, norm_norm]

/-- The translated kernel is integrable on the disc of radius `2`. -/
private theorem integrableOn_kernel (z : ℂ) :
    IntegrableOn (fun ζ : ℂ => ‖ζ - z‖⁻¹) (closedBall 0 2) := by
  have h1 : IntegrableOn (fun ζ : ℂ => ‖ζ - z‖⁻¹) (ball z (3 + ‖z‖)) := by
    have h2 := (integrable_indicator_iff measurableSet_ball).2 (integrableOn_inv (3 + ‖z‖))
    refine (integrable_indicator_iff measurableSet_ball).1 ((h2.comp_sub_right z).congr ?_)
    refine Eventually.of_forall fun ζ => ?_
    simp only [indicator, mem_ball, dist_eq_norm, sub_zero]
  refine h1.mono_set fun ζ hζ => ?_
  rw [mem_closedBall_zero_iff] at hζ
  rw [mem_ball, dist_eq_norm]
  linarith [norm_sub_le ζ z]

/-- The integral defining the Cauchy transform converges absolutely. -/
private theorem Dens.integrable_div (h : Dens μ M) (z : ℂ) : Integrable fun ζ => μ ζ / (ζ - z) := by
  refine (((integrable_indicator_iff measurableSet_closedBall).2
    (integrableOn_kernel z)).const_mul M).mono'
    (h.meas.div (measurable_id.sub_const z)).aestronglyMeasurable (Eventually.of_forall fun ζ => ?_)
  by_cases hz : ζ ∈ closedBall (0 : ℂ) 2
  · rw [indicator_of_mem hz, norm_div, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right (h.bdd ζ) (by positivity)
  · rw [indicator_of_notMem hz, h.supp ζ (by simpa using hz)]
    simp

/-- The Cauchy transform is additive. -/
private theorem cau_add (h : Dens μ M) (h' : Dens ν N) (z : ℂ) :
    cau (fun ζ => μ ζ + ν ζ) z = cau μ z + cau ν z := by
  unfold cau
  rw [← integral_add (h.integrable_div z) (h'.integrable_div z)]
  exact integral_congr_ae (Eventually.of_forall fun ζ => add_div _ _ _)

/-- The Cauchy transform is homogeneous. -/
private theorem cau_const_mul (a : ℂ) (μ : ℂ → ℂ) (z : ℂ) :
    cau (fun ζ => a * μ ζ) z = a * cau μ z := by
  unfold cau
  rw [← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun ζ => mul_div_assoc _ _ _)

/-- Sums of densities are densities. -/
private theorem Dens.add (h : Dens μ M) (h' : Dens ν N) : Dens (fun ζ => μ ζ + ν ζ) (M + N) :=
  ⟨h.meas.add h'.meas, fun z hz => by rw [h.supp z hz, h'.supp z hz, add_zero],
    fun z => (norm_add_le _ _).trans (add_le_add (h.bdd z) (h'.bdd z))⟩

/-- Multiples of densities are densities. -/
private theorem Dens.const_mul (h : Dens μ M) (a : ℂ) : Dens (fun ζ => a * μ ζ) (‖a‖ * M) :=
  ⟨h.meas.const_mul a, fun z hz => by rw [h.supp z hz, mul_zero],
    fun z => by rw [norm_mul]; exact mul_le_mul_of_nonneg_left (h.bdd z) (norm_nonneg a)⟩

/-- The restriction of a density to a measurable set is a density. -/
private theorem Dens.indicator (h : Dens μ M) {S : Set ℂ} (hS : MeasurableSet S) :
    Dens (S.indicator μ) M :=
  ⟨h.meas.indicator hS, fun z hz => by
    by_cases hzS : z ∈ S
    · rw [indicator_of_mem hzS, h.supp z hz]
    · exact indicator_of_notMem hzS _,
    fun z => (norm_indicator_le_norm_self μ z).trans (h.bdd z)⟩

/-- Outside the disc of radius `3` the Cauchy transform is bounded by the total mass. -/
private theorem Dens.norm_cau_le (h : Dens μ M) {z : ℂ} (hz : 3 ≤ ‖z‖) :
    ‖cau μ z‖ ≤ ∫ ζ, ‖μ ζ‖ := by
  refine norm_integral_le_of_norm_le h.integrable.norm (Eventually.of_forall fun ζ => ?_)
  rcases lt_or_ge 2 ‖ζ‖ with h1 | h1
  · rw [h.supp ζ h1]; simp
  · rw [norm_div]
    refine div_le_self (norm_nonneg _) ?_
    have := norm_sub_norm_le z ζ
    rw [norm_sub_rev] at this
    linarith

/-- The regularised kernel. -/
private noncomputable def ker (ε : ℝ) (z : ℂ) : ℂ := (starRingEnd ℂ) z / (max (‖z‖ ^ 2) (ε ^ 2) : ℝ)

/-- The regularised kernel is continuous. -/
private theorem continuous_ker {ε : ℝ} (hε : 0 < ε) : Continuous (ker ε) := by
  unfold ker
  refine continuous_conj.div (continuous_ofReal.comp (by fun_prop)) fun z => ?_
  exact ofReal_ne_zero.2 (lt_of_lt_of_le (by positivity) (le_max_right _ _)).ne'

/-- The regularised kernel is bounded. -/
private theorem norm_ker_le {ε : ℝ} (hε : 0 < ε) (z : ℂ) : ‖ker ε z‖ ≤ ε⁻¹ := by
  have h0 : 0 < max (‖z‖ ^ 2) (ε ^ 2) := lt_of_lt_of_le (by positivity) (le_max_right _ _)
  rw [ker, norm_div, norm_conj, norm_real, Real.norm_of_nonneg h0.le, div_le_iff₀ h0,
    inv_mul_eq_div, le_div_iff₀ hε]
  rcases le_total ‖z‖ ε with h | h
  · exact le_trans (by nlinarith) (le_max_right _ _)
  · exact le_trans (by nlinarith [norm_nonneg z]) (le_max_left _ _)

/-- The regularised kernel differs from `1 / z` only near `0`. -/
private theorem norm_inv_sub_ker_le {ε : ℝ} (hε : 0 < ε) (z : ℂ) :
    ‖z⁻¹ - ker ε z‖ ≤ (ball (0 : ℂ) ε).indicator (fun z => ‖z‖⁻¹) z := by
  rcases eq_or_ne z 0 with rfl | hz
  · rw [indicator_of_mem (mem_ball_self hε)]; simp [ker]
  have hz' : 0 < ‖z‖ := norm_pos_iff.2 hz
  have hcz : z * (starRingEnd ℂ) z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by rw [mul_conj']; norm_cast
  by_cases h : z ∈ ball (0 : ℂ) ε
  · rw [indicator_of_mem h]
    rw [mem_ball_zero_iff] at h
    have h1 : z⁻¹ - ker ε z = z⁻¹ * ((1 - ‖z‖ ^ 2 / ε ^ 2 : ℝ) : ℂ) := by
      rw [ker, max_eq_right (by gcongr), ofReal_sub, ofReal_div, ← hcz]
      have : ((ε ^ 2 : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (by positivity)
      field_simp
      norm_num
    have h2 : ‖z‖ ^ 2 / ε ^ 2 ≤ 1 := div_le_one_of_le₀ (by gcongr) (by positivity)
    have h3 : 0 ≤ ‖z‖ ^ 2 / ε ^ 2 := by positivity
    rw [h1, norm_mul, norm_inv, norm_real, Real.norm_of_nonneg (by linarith)]
    exact mul_le_of_le_one_right (by positivity) (by linarith)
  · rw [indicator_of_notMem h]
    rw [mem_ball_zero_iff, not_lt] at h
    rw [ker, max_eq_left (by gcongr), ← hcz, div_mul_cancel_right₀
      ((map_ne_zero (starRingEnd ℂ)).2 hz), sub_self, norm_zero]

/-- The regularised Cauchy transform is continuous. -/
private theorem Dens.continuous_reg (h : Dens μ M) {ε : ℝ} (hε : 0 < ε) :
    Continuous fun z => ∫ ζ, μ ζ * ker ε (ζ - z) := by
  refine continuous_of_dominated (bound := fun ζ => ‖μ ζ‖ * ε⁻¹) (fun z => ?_) (fun z => ?_)
    (h.integrable.norm.mul_const _) (Eventually.of_forall fun ζ => ?_)
  · exact (h.meas.mul ((continuous_ker hε).measurable.comp
      (measurable_id.sub_const z))).aestronglyMeasurable
  · refine Eventually.of_forall fun ζ => ?_
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (norm_ker_le hε _) (norm_nonneg _)
  · exact continuous_const.mul ((continuous_ker hε).comp (by fun_prop))

/-- The mass of the kernel near its pole. -/
private noncomputable def mass (ε : ℝ) : ℝ := ∫ z in ball (0 : ℂ) ε, ‖z‖⁻¹

/-- The regularised Cauchy transform is uniformly close to the Cauchy transform. -/
private theorem Dens.norm_cau_sub_reg_le (h : Dens μ M) {ε : ℝ} (hε : 0 < ε) (z : ℂ) :
    ‖cau μ z - ∫ ζ, μ ζ * ker ε (ζ - z)‖ ≤ M * mass ε := by
  have h1 : Integrable fun ζ => μ ζ * ker ε (ζ - z) := by
    refine (h.integrable.norm.mul_const ε⁻¹).mono' (h.meas.mul ((continuous_ker hε).measurable.comp
      (measurable_id.sub_const z))).aestronglyMeasurable (Eventually.of_forall fun ζ => ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (norm_ker_le hε _) (norm_nonneg _)
  have h2 := (integrable_indicator_iff measurableSet_ball).2 (integrableOn_inv ε)
  have h3 : mass ε = ∫ ζ, (ball (0 : ℂ) ε).indicator (fun z => ‖z‖⁻¹) (ζ - z) := by
    rw [mass, ← integral_indicator measurableSet_ball, integral_sub_right_eq_self]
  rw [cau, ← integral_sub (h.integrable_div z) h1, h3, ← integral_const_mul]
  refine norm_integral_le_of_norm_le ((h2.comp_sub_right z).const_mul M)
    (Eventually.of_forall fun ζ => ?_)
  rw [div_eq_mul_inv, ← mul_sub, norm_mul]
  exact mul_le_mul (h.bdd ζ) (norm_inv_sub_ker_le hε _) (norm_nonneg _) h.nonneg

/-- The mass of the kernel near its pole tends to zero. -/
private theorem tendsto_mass : Tendsto (fun n : ℕ => mass (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
  have h1 := tendsto_setIntegral_of_antitone (μ := volume) (f := fun z : ℂ => ‖z‖⁻¹)
    (s := fun n : ℕ => ball (0 : ℂ) (1 / ((n : ℝ) + 1))) (fun _ => measurableSet_ball)
    (fun m n hmn => ball_subset_ball (one_div_le_one_div_of_le (by positivity)
      (by exact_mod_cast Nat.succ_le_succ hmn))) ⟨0, integrableOn_inv _⟩
  have h2 : (⋂ n : ℕ, ball (0 : ℂ) (1 / ((n : ℝ) + 1))) = {0} := by
    ext z
    simp only [mem_iInter, mem_ball_zero_iff, mem_singleton_iff]
    refine ⟨fun h => ?_, fun h n => by rw [h, norm_zero]; positivity⟩
    by_contra hz
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (norm_pos_iff.2 hz)
    exact lt_asymm (h n) hn
  rw [h2] at h1
  simpa [mass] using h1

/-- The Cauchy transform of a density is continuous. -/
private theorem Dens.continuous_cau (h : Dens μ M) : Continuous (cau μ) := by
  refine continuous_of_uniform_approx_of_continuous fun u hu => ?_
  obtain ⟨δ, hδ, hδu⟩ := Metric.mem_uniformity_dist.1 hu
  have h1 : Tendsto (fun n : ℕ => M * mass (1 / ((n : ℝ) + 1))) atTop (𝓝 (M * 0)) :=
    tendsto_mass.const_mul M
  rw [mul_zero] at h1
  obtain ⟨n, hn⟩ := (h1.eventually (gt_mem_nhds hδ)).exists
  have hε : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  refine ⟨_, h.continuous_reg hε, fun z => hδu ?_⟩
  rw [dist_eq_norm]
  exact (h.norm_cau_sub_reg_le hε z).trans_lt hn

/-- The Cauchy transform is holomorphic where the density vanishes. -/
private theorem Dens.differentiableOn_cau (h : Dens μ M) {U : Set ℂ} (hU : IsOpen U)
    (h0 : ∀ z ∈ U, μ z = 0) : DifferentiableOn ℂ (cau μ) U := by
  intro z₀ hz₀
  obtain ⟨r, hr, hrU⟩ := Metric.isOpen_iff.1 hU z₀ hz₀
  have hr2 : 0 < r / 2 := by positivity
  have hfar : ∀ ζ, μ ζ ≠ 0 → ∀ z ∈ ball z₀ (r / 2), r / 2 ≤ ‖ζ - z‖ := fun ζ hζ z hz => by
    have h1 : r ≤ dist ζ z₀ := not_lt.1 fun hlt => hζ (h0 ζ (hrU hlt))
    rw [← dist_eq_norm]
    have := dist_triangle ζ z z₀
    rw [mem_ball] at hz
    linarith
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (𝕜 := ℂ)
    (F := fun z ζ => μ ζ / (ζ - z)) (F' := fun z ζ => μ ζ / (ζ - z) ^ 2)
    (bound := fun ζ => ‖μ ζ‖ * ((r / 2) ^ 2)⁻¹) (ball_mem_nhds z₀ hr2)
    (Eventually.of_forall fun z => (h.integrable_div z).aestronglyMeasurable)
    (h.integrable_div z₀) ?_ ?_ (h.integrable.norm.mul_const _)
    ?_).2.differentiableAt.differentiableWithinAt
  · exact (h.meas.div ((measurable_id.sub_const z₀).pow_const 2)).aestronglyMeasurable
  · refine Eventually.of_forall fun ζ z hz => ?_
    by_cases hζ : μ ζ = 0
    · simp [hζ]
    · rw [norm_div, norm_pow, div_eq_mul_inv]
      have := hfar ζ hζ z hz
      gcongr
  · refine Eventually.of_forall fun ζ z hz => ?_
    by_cases hζ : μ ζ = 0
    · simp only [hζ, zero_div]; exact hasDerivAt_const _ _
    · have h1 : ζ - z ≠ 0 := norm_pos_iff.1 (hr2.trans_le (hfar ζ hζ z hz))
      have h2 := ((hasDerivAt_id z).const_sub ζ).inv h1
      have h3 := h2.const_mul (μ ζ)
      simp only [neg_neg, id] at h3
      refine h3.congr_deriv ?_
      ring

/-- The Cauchy transform of the indicator function of a disc as an integral over a disc. -/
private theorem cau_ball_eq (b z : ℂ) (s : ℝ) : cau ((ball b s).indicator fun _ => 1) z =
    ∫ w in closedBall (0 : ℂ) s, 1 / (w + b - z) := by
  rw [cau, ← integral_add_right_eq_self _ b, ← integral_indicator measurableSet_closedBall]
  refine integral_congr_ae ?_
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 (Measure.addHaar_sphere volume (0 : ℂ) s)]
    with w hw
  have h1 : w + b ∈ ball b s ↔ w ∈ closedBall (0 : ℂ) s := by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_right, mem_closedBall_zero_iff]
    rw [mem_sphere_zero_iff_norm] at hw
    exact ⟨le_of_lt, fun h => lt_of_le_of_ne h hw⟩
  by_cases h : w ∈ closedBall (0 : ℂ) s
  · rw [indicator_of_mem h, indicator_of_mem (h1.2 h)]
  · rw [indicator_of_notMem h, indicator_of_notMem (mt h1.1 h), zero_div]

/-- The mean value property over a disc. -/
private theorem integral_disc_eq {f : ℂ → ℂ} {s : ℝ} (hs : 0 ≤ s)
    (hf : DifferentiableOn ℂ f (closedBall 0 s)) :
    ∫ w in closedBall (0 : ℂ) s, f w = Real.pi * s ^ 2 * f 0 := by
  have h1 : ∀ r ∈ uIcc (0 : ℝ) s, r • Real.circleAverage f 0 r = (r : ℂ) * f 0 := fun r hr => by
    rw [uIcc_of_le hs] at hr
    have h3 : closedBall (0 : ℂ) |r| ⊆ closedBall 0 s :=
      closedBall_subset_closedBall (by rw [abs_of_nonneg hr.1]; exact hr.2)
    have h4 : DiffContOnCl ℂ f (ball 0 |r|) :=
      (hf.mono (closure_ball_subset_closedBall.trans h3)).diffContOnCl
    rw [h4.circleAverage, real_smul]
  have h2 : ∫ r in (0 : ℝ)..s, ((r : ℝ) : ℂ) * f 0 = (s : ℂ) ^ 2 / 2 * f 0 := by
    rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_ofReal, integral_id]
    push_cast
    ring
  rw [integral_closedBall_eq_circleAverage hs hf.continuousOn, intervalIntegral.integral_congr h1,
    h2, real_smul]
  push_cast
  ring

/-- The Cauchy transform of the indicator function of a disc, outside the disc. -/
private theorem cau_ball {b z : ℂ} {s : ℝ} (hs : 0 ≤ s) (hz : z ∉ closedBall b s) :
    cau ((ball b s).indicator fun _ => 1) z = Real.pi * s ^ 2 / (b - z) := by
  have hne : ∀ w ∈ closedBall (0 : ℂ) s, w + b - z ≠ 0 := by
    intro w hw h
    apply hz
    rw [mem_closedBall_zero_iff] at hw
    have h1 : z - b = w := by linear_combination -h
    rw [mem_closedBall, dist_eq_norm, h1]
    exact hw
  have hd : DifferentiableOn ℂ (fun w : ℂ => 1 / (w + b - z)) (closedBall 0 s) := by
    apply DifferentiableOn.div (differentiableOn_const _) _ hne
    fun_prop
  have h2 := integral_disc_eq hs hd
  rw [cau_ball_eq, h2, zero_add, mul_one_div]

end Cr.Sul
end

/-! ### Change of variables under `Q` -/

section

open Set Metric Filter Topology Complex MeasureTheory

namespace Cr.Sul

variable {l : ℂ}

/-- Vertical lines are null sets. -/
private theorem volume_re_eq (a : ℝ) : volume {z : ℂ | z.re = a} = 0 := by
  have h1 : {z : ℂ | z.re = a} = measurableEquivRealProd ⁻¹' ({a} ×ˢ univ) := by
    ext z; simp [measurableEquivRealProd]
  rw [h1, volume_preserving_equiv_real_prod.measure_preimage_equiv, Measure.volume_eq_prod,
    Measure.prod_prod, Real.volume_singleton, zero_mul]

/-- Horizontal lines are null sets. -/
private theorem volume_im_eq (a : ℝ) : volume {z : ℂ | z.im = a} = 0 := by
  have h1 : {z : ℂ | z.im = a} = measurableEquivRealProd ⁻¹' (univ ×ˢ {a}) := by
    ext z; simp [measurableEquivRealProd]
  rw [h1, volume_preserving_equiv_real_prod.measure_preimage_equiv, Measure.volume_eq_prod,
    Measure.prod_prod, Real.volume_singleton, mul_zero]

/-- The real derivative of `Q l`. -/
private noncomputable def dQ (l z : ℂ) : ℂ →L[ℝ] ℂ :=
  (ContinuousLinearMap.toSpanSingleton ℂ (2 * z + l)).restrictScalars ℝ

/-- `dQ` is the real derivative of `Q l`. -/
private theorem hasFDerivAt_dQ (l z : ℂ) : HasFDerivAt (Q l) (dQ l z) z :=
  (hasDerivAt_Q l z).hasFDerivAt.restrictScalars ℝ

/-- The real Jacobian of `Q l`. -/
private theorem det_dQ (l z : ℂ) : (dQ l z).det = ‖2 * z + l‖ ^ 2 := by
  have h1 : ((dQ l z : ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ) = Algebra.lmul ℝ ℂ (2 * z + l) := by
    refine LinearMap.ext fun w => ?_
    simp [dQ]
    ring
  rw [ContinuousLinearMap.det, h1, ← Algebra.norm_apply, Algebra.norm_complex_apply,
    normSq_eq_norm_sq]

/-- The two open half planes bounded by the vertical line through the critical point. -/
private def Half (l : ℂ) (σ : ℝ) : Set ℂ := {w | 0 < σ * (2 * w + l).re}

/-- Membership in the half planes. -/
private theorem mem_half {l w : ℂ} {σ : ℝ} : w ∈ Half l σ ↔ 0 < σ * (2 * w + l).re := Iff.rfl

/-- The half planes are measurable. -/
private theorem measurableSet_half (l : ℂ) (σ : ℝ) : MeasurableSet (Half l σ) :=
  (isOpen_lt continuous_const (by fun_prop)).measurableSet

/-- `Q l` is injective on each half plane. -/
private theorem injOn_half (l : ℂ) (σ : ℝ) : InjOn (Q l) (Half l σ) := by
  intro z hz w hw h
  rcases Q_eq_Q_iff.1 h with h | h
  · exact h
  · exfalso
    have h1 : (2 * z + l).re = -(2 * w + l).re := by rw [h, ← neg_re]; congr 1; ring
    rw [mem_half] at hz hw
    rw [h1] at hz
    linarith

/-- `Q l` maps each half plane onto almost all of the plane. -/
private theorem ae_mem_image_half (l : ℂ) {σ : ℝ} (hσ : σ ≠ 0) : ∀ᵐ ζ : ℂ, ζ ∈ Q l '' Half l σ := by
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 (volume_im_eq (-l ^ 2 / 4).im)] with ζ hζ
  obtain ⟨z, rfl⟩ := surjective_Q l ζ
  have h1 : (2 * z + l).re ≠ 0 := fun h => hζ (by
    have h2 : Q l z = (2 * z + l) ^ 2 / 4 + -l ^ 2 / 4 := by unfold Q; ring
    have h3 : (2 * z + l) ^ 2 / 4 = ((-(2 * z + l).im ^ 2 / 4 : ℝ) : ℂ) := by
      conv_lhs => rw [← re_add_im (2 * z + l), h]
      push_cast
      linear_combination ((2 * z + l).im : ℂ) ^ 2 / 4 * I_sq
    change (Q l z).im = _
    rw [h2, add_im, h3, ofReal_im, zero_add])
  rcases (mul_ne_zero hσ h1).lt_or_gt with h | h
  · refine ⟨-l - z, ?_, Q_sigma l z⟩
    rw [mem_half, show 2 * (-l - z) + l = -(2 * z + l) by ring, neg_re]
    linarith
  · exact ⟨z, h, rfl⟩

/-- Change of variables on one half plane. -/
private theorem integral_half (l : ℂ) {σ : ℝ} (hσ : σ ≠ 0) (g : ℂ → ℂ) :
    ∫ w in Half l σ, ‖2 * w + l‖ ^ 2 • g (Q l w) = ∫ ζ, g ζ := by
  have h1 := integral_image_eq_integral_abs_det_fderiv_smul volume (measurableSet_half l σ)
    (fun x _ => (hasFDerivAt_dQ l x).hasFDerivWithinAt) (injOn_half l σ) g
  have h2 : (Q l '' Half l σ : Set ℂ) =ᵐ[volume] univ :=
    eventuallyEqSet_univ.2 (ae_mem_image_half l hσ)
  rw [setIntegral_congr_set h2, setIntegral_univ] at h1
  rw [h1]
  refine integral_congr_ae (Eventually.of_forall fun w => ?_)
  simp only [det_dQ]
  rw [abs_of_nonneg (by positivity)]

/-- Integrability on one half plane. -/
private theorem integrableOn_half (l : ℂ) (σ : ℝ) {g : ℂ → ℂ} (hg : Integrable g) :
    IntegrableOn (fun w => ‖2 * w + l‖ ^ 2 • g (Q l w)) (Half l σ) := by
  have h1 := (integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume
    (measurableSet_half l σ) (fun x _ => (hasFDerivAt_dQ l x).hasFDerivWithinAt)
    (injOn_half l σ) g).1 hg.integrableOn
  refine h1.congr (Eventually.of_forall fun w => ?_)
  simp only [det_dQ]
  rw [abs_of_nonneg (by positivity)]

/-- The two half planes fill almost all of the plane. -/
private theorem ae_mem_halves (l : ℂ) : ∀ᵐ w : ℂ, w ∈ Half l 1 ∪ Half l (-1) := by
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 (volume_re_eq (-l.re / 2))] with w hw
  have h1 : (2 * w + l).re ≠ 0 := fun h => hw (by
    simp only [add_re, mul_re, re_ofNat, im_ofNat, zero_mul, sub_zero] at h
    linarith)
  rcases h1.lt_or_gt with h | h
  · right; rw [mem_half]; linarith
  · left; rw [mem_half]; linarith

/-- The plane covers itself twice under `Q l`. -/
private theorem two_mul_integral (l : ℂ) {g : ℂ → ℂ} (hg : Integrable g) :
    ∫ w, ‖2 * w + l‖ ^ 2 • g (Q l w) = 2 * ∫ ζ, g ζ := by
  have hd : Disjoint (Half l 1) (Half l (-1)) := disjoint_left.2 fun w h1 h2 => by
    rw [mem_half] at h1 h2; linarith
  have h2 : (Half l 1 ∪ Half l (-1) : Set ℂ) =ᵐ[volume] univ :=
    eventuallyEqSet_univ.2 (ae_mem_halves l)
  rw [← setIntegral_univ, ← setIntegral_congr_set h2,
    setIntegral_union hd (measurableSet_half l (-1)) (integrableOn_half l 1 hg)
      (integrableOn_half l (-1) hg), integral_half l one_ne_zero,
    integral_half l (by norm_num), two_mul]

variable {μ : ℂ → ℂ} {M : ℝ}

/-- The Beltrami equation on the density. -/
private def Inv (l : ℂ) (μ : ℂ → ℂ) : Prop :=
  ∀ z, μ z * (2 * z + l) = μ (Q l z) * (starRingEnd ℂ) (2 * z + l)

/-- An invariant density is symmetric about the critical point. -/
private theorem Inv.sigma (h : Inv l μ) (z : ℂ) : μ (-l - z) = μ z := by
  have h1 := h (-l - z)
  have e : 2 * (-l - z) + l = -(2 * z + l) := by ring
  rw [Q_sigma, e, map_neg, mul_neg, mul_neg, neg_inj, ← h z] at h1
  by_cases h0 : 2 * z + l = 0
  · rw [show -l - z = z by linear_combination -h0]
  · exact mul_right_cancel₀ h0 h1

/-- The Cauchy transform of an invariant density is odd about the critical point. -/
private theorem Inv.cau_sigma (h : Inv l μ) (z : ℂ) : cau μ (-l - z) = -cau μ z := by
  rw [cau, ← integral_sub_left_eq_self _ volume (-l), cau, ← integral_neg]
  refine integral_congr_ae (Eventually.of_forall fun w => ?_)
  simp only [h.sigma]
  rw [show -l - w - (-l - z) = -(w - z) by ring, div_neg]

/-- The algebra behind the functional equation. -/
private theorem kernel_identity {z w m : ℂ} (h1 : w - z ≠ 0) (h2 : w - (-l - z) ≠ 0) :
    (2 * w + l) ^ 2 * m / (Q l w - Q l z) =
      4 * m + (2 * z + l) * (m / (w - z)) - (2 * z + l) * (m / (w - (-l - z))) := by
  rw [Q_sub_Q, show w + z + l = w - (-l - z) by ring]
  field_simp
  ring

/-- The functional equation of the Cauchy transform of an invariant density. -/
private theorem Inv.cau_Q (h : Inv l μ) (hd : Dens μ M) (z : ℂ) :
    cau μ (Q l z) = 2 * (∫ ζ, μ ζ) + (2 * z + l) * cau μ z := by
  have h1 := two_mul_integral l (hd.integrable_div (Q l z))
  have h2 : ∫ w, ‖2 * w + l‖ ^ 2 • (μ (Q l w) / (Q l w - Q l z)) =
      ∫ w, (4 * μ w + (2 * z + l) * (μ w / (w - z)) -
        (2 * z + l) * (μ w / (w - (-l - z)))) := by
    refine integral_congr_ae ?_
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 (measure_singleton z),
      measure_eq_zero_iff_ae_notMem.1 (measure_singleton (-l - z))] with w hw1 hw2
    rw [← kernel_identity (sub_ne_zero.2 hw1) (sub_ne_zero.2 hw2), real_smul, ← mul_div_assoc]
    congr 1
    rw [ofReal_pow, ← mul_conj', sq, mul_assoc, mul_assoc, mul_comm _ (μ _), ← h w,
      mul_comm (μ w)]
  have i1 := hd.integrable.const_mul 4
  have i2 := (hd.integrable_div z).const_mul (2 * z + l)
  have i3 := (hd.integrable_div (-l - z)).const_mul (2 * z + l)
  have i4 : Integrable fun w => 4 * μ w + (2 * z + l) * (μ w / (w - z)) := i1.add i2
  rw [h2, integral_sub i4 i3, integral_add i1 i2, integral_const_mul, integral_const_mul,
    integral_const_mul] at h1
  have h3 := h.cau_sigma z
  unfold cau at h3 ⊢
  rw [h3] at h1
  linear_combination -h1 / 2

/-- The functional equation when the total mass vanishes. -/
private theorem Inv.cau_Q_of_integral_eq_zero (h : Inv l μ) (hd : Dens μ M) (h0 : ∫ ζ, μ ζ = 0)
    (z : ℂ) :
    cau μ (Q l z) = (2 * z + l) * cau μ z := by
  rw [h.cau_Q hd, h0, mul_zero, zero_add]

/-- Near infinity the Cauchy transform of such a density vanishes. -/
private theorem Inv.cau_eq_zero_of_three_le (hl : ‖l‖ = 1) (h : Inv l μ) (hd : Dens μ M)
    (h0 : ∫ ζ, μ ζ = 0) {z : ℂ} (hz : 3 ≤ ‖z‖) : cau μ z = 0 := by
  have hstep : ∀ k : ℕ, ∀ z : ℂ, 3 ≤ ‖z‖ → 5 ^ k * ‖cau μ z‖ ≤ ∫ ζ, ‖μ ζ‖ := by
    intro k
    induction k with
    | zero => intro z hz; simpa using hd.norm_cau_le hz
    | succ k ih =>
      intro z hz
      have h1 : 3 ≤ ‖Q l z‖ := by
        have := norm_Q_ge hl.le (z := z) (by linarith)
        nlinarith
      have h2 : 5 ≤ ‖2 * z + l‖ := by
        have := norm_sub_norm_le (2 * z) (-l)
        rw [norm_neg, sub_neg_eq_add, norm_mul, Complex.norm_ofNat, hl] at this
        linarith
      have h3 := ih _ h1
      rw [h.cau_Q_of_integral_eq_zero hd h0, norm_mul] at h3
      refine le_trans ?_ h3
      rw [pow_succ, mul_assoc]
      gcongr
  by_contra hne
  have hpos := norm_pos_iff.2 hne
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt ((∫ ζ, ‖μ ζ‖) / ‖cau μ z‖) (by norm_num : (1:ℝ) < 5)
  rw [div_lt_iff₀ hpos] at hk
  exact absurd (hstep k z hz) (not_le.2 hk)

/-- Points outside `K` eventually leave every disc. -/
private theorem exists_iter_large {z : ℂ} (hz : z ∉ K l) : ∃ n, 3 ≤ ‖(Q l)^[n] z‖ := by
  by_contra! h
  exact hz ⟨3, fun k => (h k).le⟩

/-- The Cauchy transform of such a density vanishes outside `K`. -/
private theorem Inv.cau_eq_zero_of_notMem (hl : ‖l‖ = 1) (hc : -l / 2 ∈ K l) (h : Inv l μ)
    (hd : Dens μ M) (h0 : ∫ ζ, μ ζ = 0) {z : ℂ} (hz : z ∉ K l) : cau μ z = 0 := by
  obtain ⟨n, hn⟩ := exists_iter_large hz
  have h1 := h.cau_eq_zero_of_three_le hl hd h0 hn
  clear hn
  induction n with
  | zero => exact h1
  | succ n ih =>
    refine ih ?_
    rw [Function.iterate_succ_apply', h.cau_Q_of_integral_eq_zero hd h0] at h1
    refine (mul_eq_zero.1 h1).resolve_left fun h2 => hz ((iter_mem_K_iff n).1 ?_)
    rwa [show (Q l)^[n] z = -l / 2 by linear_combination h2 / 2]

/-- The Cauchy transform of such a density vanishes on the Julia set. -/
private theorem Inv.cau_eq_zero_of_mem_frontier (hl : ‖l‖ = 1) (hc : -l / 2 ∈ K l) (h : Inv l μ)
    (hd : Dens μ M) (h0 : ∫ ζ, μ ζ = 0) {z : ℂ} (hz : z ∈ frontier (K l)) : cau μ z = 0 := by
  have h1 : z ∈ closure (K l)ᶜ := by rw [closure_compl]; exact hz.2
  exact closure_minimal (fun w hw => h.cau_eq_zero_of_notMem hl hc hd h0 hw)
    (isClosed_singleton.preimage hd.continuous_cau) h1

end Cr.Sul
end

/-! ### Invariant densities on a grand orbit -/

section

open Set Metric Filter Topology Complex MeasureTheory Cr.CompPart

namespace Cr.Sul

/-- A wandering component none of whose forward images contains the critical point. -/
private structure Wand (l x : ℂ) : Prop where
  norm : ‖l‖ = 1
  mem : x ∈ interior (K l)
  inj : ∀ m n, Comp l ((Q l)^[m] x) = Comp l ((Q l)^[n] x) → m = n
  crit : ∀ n, -l / 2 ∉ Comp l ((Q l)^[n] x)

variable {l x : ℂ}

/-- The iterates map the wandering component onto its forward images. -/
private theorem Wand.image (h : Wand l x) (n : ℕ) :
    (Q l)^[n] '' Comp l x = Comp l ((Q l)^[n] x) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ', Set.image_comp, ih,
      CompPart.image_comp h.norm ((iter_mem_interior_iff n).2 h.mem), Function.comp_apply]

/-- The iterates map the wandering component into its forward images. -/
private theorem Wand.iter_mem (h : Wand l x) {w : ℂ} (hw : w ∈ Comp l x) (n : ℕ) :
    (Q l)^[n] w ∈ Comp l ((Q l)^[n] x) := by
  rw [← h.image]; exact mem_image_of_mem _ hw

/-- The iterates are injective on the wandering component. -/
private theorem Wand.injOn (h : Wand l x) (n : ℕ) : InjOn (Q l)^[n] (Comp l x) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ']
    exact (injOn_comp h.norm (h.crit n)).comp ih fun w hw => h.iter_mem hw n

/-- Equal iterates of two points of the wandering component coincide with equal times. -/
private theorem Wand.eq_of_iter_eq (h : Wand l x) {w w' : ℂ} (hw : w ∈ Comp l x)
    (hw' : w' ∈ Comp l x)
    {m n : ℕ} (he : (Q l)^[m] w = (Q l)^[n] w') : m = n ∧ w = w' := by
  have h1 : m = n := h.inj m n ((connectedComponentIn_eq (h.iter_mem hw m)).trans
    (he ▸ (connectedComponentIn_eq (h.iter_mem hw' n)).symm))
  subst h1
  exact ⟨rfl, h.injOn m hw hw' he⟩

/-- The derivative of the iterates. -/
private noncomputable def D (l : ℂ) (n : ℕ) (z : ℂ) : ℂ := deriv (Q l)^[n] z

/-- The chain rule for iterates. -/
private theorem D_add (l : ℂ) (j n : ℕ) (z : ℂ) : D l (j + n) z = D l j ((Q l)^[n] z) * D l n z :=
    by
  unfold D
  rw [Function.iterate_add]
  exact deriv_comp z ((differentiable_iter l j) _) ((differentiable_iter l n) _)

/-- The derivative of the first iterate. -/
private theorem D_one (l z : ℂ) : D l 1 z = 2 * z + l := by
  unfold D; rw [Function.iterate_one, deriv_Q]

/-- The derivative of the iterates is continuous. -/
private theorem continuous_D (l : ℂ) (n : ℕ) : Continuous (D l n) :=
  ((differentiable_iter l n).contDiff (n := 1)).continuous_deriv le_rfl

/-- The derivative of the iterates does not vanish on the wandering component. -/
private theorem Wand.D_ne_zero (h : Wand l x) {w : ℂ} (hw : w ∈ Comp l x) (n : ℕ) : D l n w ≠ 0 :=
    by
  induction n with
  | zero => simp [D]
  | succ n ih =>
    rw [add_comm, D_add, D_one]
    refine mul_ne_zero (fun h0 => h.crit n ?_) ih
    rw [show -l / 2 = (Q l)^[n] w by linear_combination -h0 / 2]
    exact h.iter_mem hw n

/-- The direction factor. -/
private noncomputable def th (u : ℂ) : ℂ := u / (starRingEnd ℂ) u

/-- The direction factor is multiplicative. -/
private theorem th_mul (u v : ℂ) : th (u * v) = th u * th v := by
  unfold th; rw [map_mul, mul_div_mul_comm]

/-- The direction factor does not vanish away from `0`. -/
private theorem th_ne_zero {u : ℂ} (hu : u ≠ 0) : th u ≠ 0 :=
  div_ne_zero hu ((map_ne_zero _).2 hu)

/-- The direction factor is bounded by one. -/
private theorem norm_th_le (u : ℂ) : ‖th u‖ ≤ 1 := by
  unfold th; rw [norm_div, norm_conj]; exact div_self_le_one _

/-- The inverse direction factor is bounded by one. -/
private theorem norm_th_inv_le (u : ℂ) : ‖(th u)⁻¹‖ ≤ 1 := by
  unfold th; rw [inv_div, norm_div, norm_conj]; exact div_self_le_one _

/-- The direction factor turns a number into its conjugate. -/
private theorem th_inv_mul (u : ℂ) : (th u)⁻¹ * u = (starRingEnd ℂ) u := by
  rcases eq_or_ne u 0 with rfl | hu
  · simp
  · unfold th; rw [inv_div, div_mul_cancel₀ _ hu]

/-- The direction factor is measurable. -/
private theorem measurable_th : Measurable th := by
  have h1 : Measurable fun u : ℂ => (starRingEnd ℂ) u := continuous_conj.measurable
  have h2 : Measurable fun u : ℂ => u / (starRingEnd ℂ) u := by fun_prop
  exact h2

/-- `z` has the representative `w` in `B`, at times `m` and `n`. -/
private def Rep (l : ℂ) (B : Set ℂ) (z : ℂ) (p : ℂ × ℕ × ℕ) : Prop :=
  p.1 ∈ B ∧ (Q l)^[p.2.1] z = (Q l)^[p.2.2] p.1

open Classical in
/-- The invariant density equal to `1` on `B`, supported in the grand orbit of `B`. -/
private noncomputable def mu (l : ℂ) (B : Set ℂ) (z : ℂ) : ℂ :=
  if h : ∃ p, Rep l B z p then th (D l h.choose.2.2 h.choose.1) * (th (D l h.choose.2.1 z))⁻¹
  else 0

variable {B : Set ℂ}

/-- The density vanishes off the grand orbit. -/
private theorem mu_eq_zero {z : ℂ} (h : ¬ ∃ p, Rep l B z p) : mu l B z = 0 := dite_eq_right h

/-- Two representations with ordered times give the same value. -/
private theorem Wand.value_eq (h : Wand l x) (hB : B ⊆ Comp l x) {z w w' : ℂ} {m n j n' : ℕ}
    (h1 : Rep l B z (w, m, n)) (h2 : Rep l B z (w', j + m, n')) :
    th (D l n' w') * (th (D l (j + m) z))⁻¹ = th (D l n w) * (th (D l m z))⁻¹ := by
  obtain ⟨hw, h1⟩ := h1
  obtain ⟨hw', h2⟩ := h2
  dsimp only at hw hw' h1 h2
  have h3 : (Q l)^[j + n] w = (Q l)^[n'] w' := by
    rw [← h2, Function.iterate_add_apply, Function.iterate_add_apply, h1]
  obtain ⟨rfl, rfl⟩ := h.eq_of_iter_eq (hB hw) (hB hw') h3
  have h4 : D l j ((Q l)^[n] w) ≠ 0 := fun h0 => h.D_ne_zero (hB hw) (j + n) (by
    rw [D_add, h0, zero_mul])
  rw [D_add, D_add, h1, th_mul, th_mul, mul_inv]
  field_simp [th_ne_zero h4]

/-- The density may be computed from any representation. -/
private theorem Wand.mu_eq (h : Wand l x) (hB : B ⊆ Comp l x) {z w : ℂ} {m n : ℕ}
    (h1 : Rep l B z (w, m, n)) : mu l B z = th (D l n w) * (th (D l m z))⁻¹ := by
  have hex : ∃ p, Rep l B z p := ⟨_, h1⟩
  rw [mu, dite_eq_left hex]
  have h2 := hex.choose_spec
  generalize hex.choose = p at h2 ⊢
  obtain ⟨w', m', n'⟩ := p
  dsimp only
  rcases le_total m m' with hm | hm
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hm
    exact h.value_eq hB h1 h2
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hm
    exact (h.value_eq hB h2 h1).symm

/-- The density equals `1` on `B`. -/
private theorem Wand.mu_eq_one (h : Wand l x) (hB : B ⊆ Comp l x) {z : ℂ} (hz : z ∈ B) :
    mu l B z = 1 := by
  rw [h.mu_eq hB (w := z) (m := 0) (n := 0) ⟨hz, rfl⟩]
  exact mul_inv_cancel₀ (th_ne_zero (h.D_ne_zero (hB hz) 0))

/-- The density vanishes on the rest of the wandering component. -/
private theorem Wand.mu_eq_zero_of_notMem (h : Wand l x) (hB : B ⊆ Comp l x) {z : ℂ}
    (hz : z ∈ Comp l x) (hzB : z ∉ B) : mu l B z = 0 := by
  refine mu_eq_zero ?_
  rintro ⟨⟨w, m, n⟩, hw, h1⟩
  exact hzB ((h.eq_of_iter_eq hz (hB hw) h1).2 ▸ hw)

/-- The density is bounded by one. -/
private theorem norm_mu_le (l : ℂ) (B : Set ℂ) (z : ℂ) : ‖mu l B z‖ ≤ 1 := by
  unfold mu
  split_ifs
  · rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (norm_th_le _)).trans (norm_th_inv_le _)
  · simp

/-- The density vanishes outside `K`. -/
private theorem Wand.mu_eq_zero_of_notMem_K (_h : Wand l x) (hB : B ⊆ Comp l x) {z : ℂ}
    (hz : z ∉ K l) : mu l B z = 0 := by
  refine mu_eq_zero ?_
  rintro ⟨⟨w, m, n⟩, hw, h1⟩
  exact hz ((iter_mem_K_iff m).1 (h1 ▸ (iter_mem_K_iff n).2 (comp_subset_K l x (hB hw))))

/-- The density satisfies the invariance equation. -/
private theorem Wand.inv_mu (h : Wand l x) (hB : B ⊆ Comp l x) : Inv l (mu l B) := by
  intro z
  by_cases hex : ∃ p, Rep l B (Q l z) p
  · obtain ⟨⟨w, m, n⟩, hw, h1⟩ := hex
    have h2 : Rep l B z (w, m + 1, n) := ⟨hw, h1⟩
    rw [h.mu_eq hB h2, h.mu_eq hB (z := Q l z) (w := w) (m := m) (n := n) ⟨hw, h1⟩, D_add, D_one,
      Function.iterate_one, th_mul, mul_inv, ← th_inv_mul]
    ring
  · rw [mu_eq_zero hex, zero_mul, mu_eq_zero, zero_mul]
    rintro ⟨⟨w, m, n⟩, hw, h1⟩
    refine hex ⟨(w, m, n + 1), hw, ?_⟩
    dsimp only at h1 ⊢
    rw [← Function.iterate_succ_apply, Function.iterate_succ_apply', h1,
      Function.iterate_succ_apply']

/-- A function glued from countably many measurable pieces is measurable. -/
private theorem measurable_glue {ι : Type*} [Countable ι] {f : ℂ → ℂ} {G : ι → Set ℂ}
    {F : ι → ℂ → ℂ}
    (hG : ∀ i, MeasurableSet (G i)) (hF : ∀ i, Measurable (F i)) (h : ∀ i, EqOn f (F i) (G i))
    (h0 : ∀ z ∉ ⋃ i, G i, f z = 0) : Measurable f := by
  intro T hT
  have h1 : f ⁻¹' T = (⋃ i, G i ∩ F i ⁻¹' T) ∪ ((⋃ i, G i)ᶜ ∩ {_z | (0 : ℂ) ∈ T}) := by
    ext z
    by_cases hz : z ∈ ⋃ i, G i
    · obtain ⟨i, hi⟩ := mem_iUnion.1 hz
      constructor
      · intro hT
        exact Or.inl (mem_iUnion.2 ⟨i, hi, by rw [mem_preimage, ← h i hi]; exact hT⟩)
      · rintro (h2 | h2)
        · obtain ⟨j, hj, hjT⟩ := mem_iUnion.1 h2
          rw [mem_preimage, h j hj]; exact hjT
        · exact absurd hz h2.1
    · constructor
      · intro hT
        exact Or.inr ⟨hz, by rw [mem_preimage, h0 z hz] at hT; exact hT⟩
      · rintro (h2 | h2)
        · obtain ⟨j, hj, -⟩ := mem_iUnion.1 h2
          exact absurd (mem_iUnion.2 ⟨j, hj⟩) hz
        · rw [mem_preimage, h0 z hz]; exact h2.2
  rw [h1]
  exact (MeasurableSet.iUnion fun i => (hG i).inter (hF i hT)).union
    ((MeasurableSet.iUnion hG).compl.inter (MeasurableSet.const _))

/-- The iterates are open maps. -/
private theorem isOpenMap_iter (l : ℂ) (n : ℕ) : IsOpenMap (Q l)^[n] := by
  induction n with
  | zero => exact IsOpenMap.id
  | succ n ih => rw [Function.iterate_succ']; exact (isOpenMap_Q l).comp ih

/-- The inverse branch of an iterate is continuous on the image of an open set. -/
private theorem Wand.continuousOn_inv (h : Wand l x) (hBo : IsOpen B) (hB : B ⊆ Comp l x) (n : ℕ) :
    ContinuousOn (Function.invFunOn (Q l)^[n] B) ((Q l)^[n] '' B) := by
  have hinj : InjOn (Q l)^[n] B := (h.injOn n).mono hB
  rintro _ ⟨w, hw, rfl⟩
  refine ContinuousAt.continuousWithinAt fun O hO => ?_
  rw [hinj.leftInvOn_invFunOn hw] at hO
  obtain ⟨V, hVO, hVo, hwV⟩ := _root_.mem_nhds_iff.1 hO
  have ho : IsOpenMap (Q l)^[n] := isOpenMap_iter l n
  refine mem_map.2 (mem_of_superset
    ((ho _ (hVo.inter hBo)).mem_nhds (mem_image_of_mem _ ⟨hwV, hw⟩)) ?_)
  rintro _ ⟨u, hu, rfl⟩
  rw [mem_preimage, hinj.leftInvOn_invFunOn hu.2]
  exact hVO hu.1

/-- The set of points with a representative at given times. -/
private noncomputable def Piece (l : ℂ) (B : Set ℂ) (p : ℕ × ℕ) : Set ℂ :=
  (Q l)^[p.1] ⁻¹' ((Q l)^[p.2] '' B)

/-- The pieces are open. -/
private theorem isOpen_piece (l : ℂ) (hBo : IsOpen B) (p : ℕ × ℕ) : IsOpen (Piece l B p) :=
  (isOpenMap_iter l p.2 _ hBo).preimage (continuous_iter l p.1)

/-- The formula for the density on a piece. -/
private noncomputable def pieceFun (l : ℂ) (B : Set ℂ) (p : ℕ × ℕ) (z : ℂ) : ℂ :=
  th (D l p.2 ((Piece l B p).indicator
    (fun z => Function.invFunOn (Q l)^[p.2] B ((Q l)^[p.1] z)) z)) * (th (D l p.1 z))⁻¹

open Classical in
/-- The formula on a piece is measurable. -/
private theorem Wand.measurable_pieceFun (h : Wand l x) (hBo : IsOpen B) (hB : B ⊆ Comp l x)
    (p : ℕ × ℕ) : Measurable (pieceFun l B p) := by
  have h1 : ContinuousOn (fun z => Function.invFunOn (Q l)^[p.2] B ((Q l)^[p.1] z))
      (Piece l B p) :=
    (h.continuousOn_inv hBo hB p.2).comp (continuous_iter l p.1).continuousOn fun z hz => hz
  have h2 : Measurable ((Piece l B p).indicator
      (fun z => Function.invFunOn (Q l)^[p.2] B ((Q l)^[p.1] z))) := by
    rw [← piecewise_eq_indicator]
    exact h1.measurable_piecewise continuousOn_const (isOpen_piece l hBo p).measurableSet
  exact (measurable_th.comp ((continuous_D l p.2).measurable.comp h2)).mul
    (measurable_th.comp (continuous_D l p.1).measurable).inv

/-- The density is measurable. -/
private theorem Wand.measurable_mu (h : Wand l x) (hBo : IsOpen B) (hB : B ⊆ Comp l x) :
    Measurable (mu l B) := by
  refine measurable_glue (G := Piece l B) (F := pieceFun l B)
    (fun p => (isOpen_piece l hBo p).measurableSet) (h.measurable_pieceFun hBo hB) ?_ ?_
  · rintro ⟨m, n⟩ z hz
    have hz' := hz
    obtain ⟨w, hw, h1⟩ := hz
    dsimp only at h1
    rw [h.mu_eq hB (w := w) (m := m) (n := n) ⟨hw, h1.symm⟩, pieceFun, indicator_of_mem hz']
    dsimp only
    rw [← h1, ((h.injOn n).mono hB).leftInvOn_invFunOn hw]
  · intro z hz
    refine mu_eq_zero ?_
    rintro ⟨⟨w, m, n⟩, hw, h1⟩
    exact hz (mem_iUnion.2 ⟨(m, n), w, hw, h1.symm⟩)

/-- The density is a density in the sense of `Dens`. -/
private theorem Wand.dens_mu (h : Wand l x) (hBo : IsOpen B) (hB : B ⊆ Comp l x) : Dens
    (mu l B) 1 :=
  ⟨h.measurable_mu hBo hB, fun _ hz =>
    h.mu_eq_zero_of_notMem_K hB (not_mem_K_of_two_lt h.norm.le hz), norm_mu_le l B⟩

end Cr.Sul
end

/-! ### There are no wandering components -/

section

open Set Metric Filter Topology Complex MeasureTheory Cr.CompPart

namespace Cr.Sul

variable {l x : ℂ}

/-- The invariance equation is preserved by linear combinations. -/
private theorem Inv.lin {μ ν : ℂ → ℂ} (h : Inv l μ) (h' : Inv l ν) (a b : ℂ) :
    Inv l fun z => a * μ z + b * ν z := fun z => by
  linear_combination a * h z + b * h' z

/-- The indicator function of a set in a component is a density. -/
private theorem dens_ind (hl : ‖l‖ = 1) {B : Set ℂ} (hBo : IsOpen B) (hB : B ⊆ Comp l x) :
    Dens (B.indicator fun _ => 1) 1 := by
  refine ⟨measurable_const.indicator hBo.measurableSet, fun z hz => ?_, fun z => ?_⟩
  · exact indicator_of_notMem (fun h =>
      not_mem_K_of_two_lt hl.le hz (comp_subset_K l x (hB h))) _
  · exact (norm_indicator_le_norm_self _ _).trans (by simp)

/-- On the wandering component the density is an indicator function. -/
private theorem Wand.mu_eq_ind (h : Wand l x) {B : Set ℂ} (hB : B ⊆ Comp l x) {z : ℂ}
    (hz : z ∈ Comp l x) : mu l B z = B.indicator (fun _ => 1) z := by
  by_cases hzB : z ∈ B
  · rw [indicator_of_mem hzB, h.mu_eq_one hB hzB]
  · rw [indicator_of_notMem hzB, h.mu_eq_zero_of_notMem hB hz hzB]

/-- Splitting of the Cauchy transform into the part from the component and the rest. -/
private theorem Wand.cau_split (h : Wand l x) {B C : Set ℂ} (hBo : IsOpen B) (hB : B ⊆ Comp l x)
    (hCo : IsOpen C) (hC : C ⊆ Comp l x) (a b z : ℂ) :
    cau (fun z => a * mu l B z + b * mu l C z) z =
      cau ((Comp l x)ᶜ.indicator fun z => a * mu l B z + b * mu l C z) z +
        (a * cau (B.indicator fun _ => 1) z + b * cau (C.indicator fun _ => 1) z) := by
  have h1 := ((h.dens_mu hBo hB).const_mul a).add ((h.dens_mu hCo hC).const_mul b)
  have h2 := h1.indicator (isOpen_comp l x).measurableSet.compl
  have h3 := (dens_ind h.norm hBo hB).const_mul a
  have h4 := (dens_ind h.norm hCo hC).const_mul b
  rw [← cau_const_mul, ← cau_const_mul, ← cau_add h3 h4, ← cau_add h2 (h3.add h4)]
  congr 1
  funext w
  by_cases hw : w ∈ Comp l x
  · rw [indicator_of_notMem (notMem_compl_iff.2 hw), zero_add, h.mu_eq_ind hB hw,
      h.mu_eq_ind hC hw]
  · rw [indicator_of_mem (mem_compl hw), indicator_of_notMem fun h => hw (hB h),
      indicator_of_notMem fun h => hw (hC h), mul_zero, mul_zero, add_zero, add_zero]

/-- A holomorphic function on a component vanishing on its frontier vanishes. -/
private theorem eq_zero_of_frontier (hl : ‖l‖ = 1) {F : ℂ → ℂ}
    (hd : DifferentiableOn ℂ F (Comp l x))
    (hc : Continuous F) (h0 : ∀ z ∈ frontier (Comp l x), F z = 0) {z : ℂ} (hz : z ∈ Comp l x) :
    F z = 0 := by
  rw [← norm_le_zero_iff]
  exact norm_le_of_forall_mem_frontier_norm_le (isBounded_comp hl x) ⟨hd, hc.continuousOn⟩
    (fun w hw => by rw [h0 w hw, norm_zero]) (subset_closure hz)

/-- If the total mass vanishes, both coefficients vanish. -/
private theorem Wand.coeff_eq_zero (h : Wand l x) (hc : -l / 2 ∈ K l) {b c : ℂ} {s : ℝ} (hs : 0 < s)
    (hbc : b ≠ c) (hb : closedBall b s ⊆ Comp l x) (hc' : closedBall c s ⊆ Comp l x)
    {a a' : ℂ} (h0 : ∫ z, (a * mu l (ball b s) z + a' * mu l (ball c s) z) = 0) :
    a = 0 ∧ a' = 0 := by
  have hB := ball_subset_closedBall.trans hb
  have hC := ball_subset_closedBall.trans hc'
  have h1 := ((h.dens_mu isOpen_ball hB).const_mul a).add ((h.dens_mu isOpen_ball hC).const_mul a')
  have h2 := (h.inv_mu hB).lin (h.inv_mu hC) a a'
  have h3 := h1.indicator (isOpen_comp l x).measurableSet.compl
  set ν := (Comp l x)ᶜ.indicator fun z => a * mu l (ball b s) z + a' * mu l (ball c s) z
  have hν : DifferentiableOn ℂ (cau ν) (Comp l x) :=
    h3.differentiableOn_cau (isOpen_comp l x) fun z hz =>
      indicator_of_notMem (notMem_compl_iff.2 hz) _
  have hπ : (Real.pi * s ^ 2 : ℂ) ≠ 0 := by
    have := Real.pi_pos
    exact_mod_cast (by positivity : Real.pi * s ^ 2 ≠ 0)
  have hF : ∀ z ∈ Comp l x, (b - z) * (c - z) * cau ν z +
      Real.pi * s ^ 2 * (a * (c - z) + a' * (b - z)) = 0 := by
    refine fun z hz => eq_zero_of_frontier h.norm (F := fun z => (b - z) * (c - z) * cau ν z +
      Real.pi * s ^ 2 * (a * (c - z) + a' * (b - z))) ?_ ?_ ?_ hz
    · exact (DifferentiableOn.mul (by fun_prop) hν).add (by fun_prop)
    · exact (Continuous.mul (by fun_prop) h3.continuous_cau).add (by fun_prop)
    · intro w hw
      have hwU : w ∉ Comp l x := by
        rw [(isOpen_comp l x).frontier_eq] at hw; exact hw.2
      have e1 := h2.cau_eq_zero_of_mem_frontier h.norm hc h1 h0 (frontier_comp_subset h.norm x hw)
      rw [h.cau_split isOpen_ball hB isOpen_ball hC, cau_ball hs.le fun h => hwU (hb h),
        cau_ball hs.le fun h => hwU (hc' h)] at e1
      have n1 : b - w ≠ 0 := fun h => hwU (sub_eq_zero.1 h ▸ hb (mem_closedBall_self hs.le))
      have n2 : c - w ≠ 0 := fun h => hwU (sub_eq_zero.1 h ▸ hc' (mem_closedBall_self hs.le))
      have e2 := congrArg (fun t => (b - w) * (c - w) * t) e1
      simp only [mul_zero] at e2
      rw [← e2]
      field_simp
      ring
  have f1 := hF b (hb (mem_closedBall_self hs.le))
  have f2 := hF c (hc' (mem_closedBall_self hs.le))
  simp only [sub_self, zero_mul, mul_zero, add_zero, zero_add] at f1 f2
  exact ⟨((mul_eq_zero.1 ((mul_eq_zero.1 f1).resolve_left hπ)).resolve_right
    (sub_ne_zero.2 hbc.symm)), ((mul_eq_zero.1 ((mul_eq_zero.1 f2).resolve_left hπ)).resolve_right
    (sub_ne_zero.2 hbc))⟩

/-- Two small discs with distinct centers in the component. -/
private theorem Wand.exists_discs (h : Wand l x) : ∃ (b c : ℂ) (s : ℝ), 0 < s ∧ b ≠ c ∧
    closedBall b s ⊆ Comp l x ∧ closedBall c s ⊆ Comp l x := by
  obtain ⟨r, hr, hrU⟩ := Metric.isOpen_iff.1 (isOpen_comp l x) x (mem_connectedComponentIn h.mem)
  have h1 : ‖((r / 4 : ℝ) : ℂ)‖ = r / 4 := by
    rw [norm_real, Real.norm_of_nonneg (by positivity)]
  refine ⟨x, x + (r / 4 : ℝ), r / 4, by positivity, fun h2 => ?_,
    (closedBall_subset_ball (by linarith)).trans hrU, (closedBall_subset_ball' ?_).trans hrU⟩
  · have h3 : ((r / 4 : ℝ) : ℂ) = 0 := by linear_combination -h2
    rw [h3, norm_zero] at h1
    linarith
  · rw [dist_eq_norm, add_sub_cancel_left, h1]
    linarith

/-- There is no wandering component whose forward images avoid the critical point. -/
private theorem Wand.false (h : Wand l x) (hc : -l / 2 ∈ K l) : False := by
  obtain ⟨b, c, s, hs, hbc, hb, hc'⟩ := h.exists_discs
  have i1 := (h.dens_mu isOpen_ball (ball_subset_closedBall.trans hb)).integrable
  have i2 := (h.dens_mu isOpen_ball (ball_subset_closedBall.trans hc')).integrable
  have key : ∀ a a' : ℂ, a * (∫ z, mu l (ball b s) z) + a' * (∫ z, mu l (ball c s) z) = 0 →
      a = 0 ∧ a' = 0 := fun a a' h0 => by
    refine h.coeff_eq_zero hc hs hbc hb hc' ?_
    rw [integral_add (i1.const_mul a) (i2.const_mul a'), integral_const_mul, integral_const_mul, h0]
  have h1 := key (∫ z, mu l (ball c s) z) (-∫ z, mu l (ball b s) z) (by ring)
  exact one_ne_zero (key 1 0 (by rw [neg_eq_zero.1 h1.2, mul_zero, zero_mul, add_zero])).1

/-- No component of the interior of the filled Julia set is wandering. -/
private theorem no_wandering {l : ℂ} (hl : ‖l‖ = 1) (_hl1 : l ≠ 1) (hc : -l / 2 ∈ K l) {x : ℂ}
    (hx : x ∈ interior (K l)) :
    ∃ m n : ℕ, m < n ∧ connectedComponentIn (interior (K l)) ((Q l)^[m] x) =
      connectedComponentIn (interior (K l)) ((Q l)^[n] x) := by
  by_contra! hne
  have hinj : ∀ m n, Comp l ((Q l)^[m] x) = Comp l ((Q l)^[n] x) → m = n := fun m n he => by
    rcases lt_trichotomy m n with h | h | h
    · exact absurd he (hne m n h)
    · exact h
    · exact absurd he.symm (hne n m h)
  obtain ⟨N, hN⟩ : ∃ N, ∀ n, -l / 2 ∉ Comp l ((Q l)^[n + N] x) := by
    by_cases h : ∃ N, -l / 2 ∈ Comp l ((Q l)^[N] x)
    · obtain ⟨N, hN⟩ := h
      refine ⟨N + 1, fun n hn => ?_⟩
      have := hinj N (n + (N + 1))
        ((connectedComponentIn_eq hN).trans (connectedComponentIn_eq hn).symm)
      omega
    · exact ⟨0, fun n hn => h ⟨_, hn⟩⟩
  refine Wand.false (x := (Q l)^[N] x) ⟨hl, (iter_mem_interior_iff N).2 hx, fun m n he => ?_,
    fun n => ?_⟩ hc
  · rw [← Function.iterate_add_apply, ← Function.iterate_add_apply] at he
    exact Nat.add_right_cancel (hinj _ _ he)
  · rw [← Function.iterate_add_apply]
    exact hN n

end Cr.Sul
end

/-! ### Limits of iterates on a domain -/

section

open Set Metric Filter Topology Complex
open MathlibExt.Analysis.Complex.NormalFamilies

namespace Cr.Per

variable {V : Set ℂ} {T : ℂ → ℂ}

/-- Bounded holomorphic iterates have a locally uniformly convergent subsequence. -/
private theorem montel_iter (hV : IsOpen V) (hT : Differentiable ℂ T)
    (hb : ∀ n, ∀ z ∈ V, ‖T^[n] z‖ ≤ 2) (n : ℕ → ℕ) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ g : ℂ → ℂ, DifferentiableOn ℂ g V ∧
      TendstoLocallyUniformlyOn (fun k => T^[n (φ k)]) g atTop V :=
  montel hV (fun k => T^[n k]) (fun _ => (hT.iterate _).differentiableOn)
    (isLocallyUniformlyBoundedOn_of_forall_norm_le hV zero_le_two fun _ z hz => hb _ z hz)

/-- A holomorphic function that fixes a nonempty open part of `V` fixes `V`. -/
private theorem eq_id_of_open (hV : IsOpen V) (hVc : IsPreconnected V) {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g V) {W : Set ℂ} (hW : IsOpen W) (hWV : W ⊆ V) (hne : W.Nonempty)
    (h : ∀ z ∈ W, g z = z) : ∀ z ∈ V, g z = z := by
  obtain ⟨w, hw⟩ := hne
  exact (hg.analyticOnNhd hV).eqOn_of_preconnected_of_eventuallyEq
    (differentiable_id.differentiableOn.analyticOnNhd hV) hVc (hWV hw)
    (eventually_of_mem (hW.mem_nhds hw) h)

/-- An iterate close to the identity on one disc is close to it on every compact set. -/
private theorem close_of_close (hV : IsOpen V) (hVc : IsPreconnected V) (hT : Differentiable ℂ T)
    (hb : ∀ n, ∀ z ∈ V, ‖T^[n] z‖ ≤ 2) {z₀ : ℂ} {r : ℝ} (hr : 0 < r)
    (hD : closedBall z₀ r ⊆ V) {L : Set ℂ} (hL : IsCompact L) (hLV : L ⊆ V) {ε : ℝ}
    (hε : 0 < ε) : ∃ δ > 0, ∀ n, (∀ z ∈ closedBall z₀ r, ‖T^[n] z - z‖ ≤ δ) →
      ∀ z ∈ L, ‖T^[n] z - z‖ < ε := by
  by_contra hcon
  push Not at hcon
  choose n hn z hz hzε using fun k : ℕ => hcon (1 / ((k : ℝ) + 1)) (by positivity)
  obtain ⟨φ, hφ, g, hg, hlim⟩ := montel_iter hV hT hb n
  have hball : ∀ w ∈ ball z₀ r, g w = w := fun w hw => by
    have h1 := hlim.tendsto_at (hD (ball_subset_closedBall hw))
    have h2 : Tendsto (fun k => T^[n (φ k)] w - w) atTop (𝓝 0) :=
      squeeze_zero_norm (fun k => hn (φ k) w (ball_subset_closedBall hw))
        (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop)
    exact sub_eq_zero.1 (tendsto_nhds_unique (h1.sub_const w) h2)
  have hid := eq_id_of_open hV hVc hg isOpen_ball (ball_subset_closedBall.trans hD)
    ⟨z₀, mem_ball_self hr⟩ hball
  have hu := (tendstoLocallyUniformlyOn_iff_forall_isCompact hV).1 hlim L hLV hL
  obtain ⟨k, hk⟩ := (Metric.tendstoUniformlyOn_iff.1 hu ε hε).exists
  have h3 := hk (z (φ k)) (hz (φ k))
  rw [hid _ (hLV (hz _)), dist_comm, dist_eq_norm] at h3
  exact absurd h3 (not_lt.2 (hzε (φ k)))

/-- One step of the approximate linearity `T^[i+m] - T^[i] ≈ T^[m] - id`. -/
private theorem step_bound (hT : Differentiable ℂ T) {z : ℂ} {r : ℝ} (hr : 0 < r) {i m : ℕ}
    (hi : ∀ w ∈ ball z (2 * r), ‖T^[i] w - w‖ < r / 3) (hm : ‖T^[m] z - z‖ < r / 3) :
    ‖T^[i + m] z - T^[i] z - (T^[m] z - z)‖ ≤ 1 / 2 * ‖T^[m] z - z‖ := by
  have hz : z ∈ ball z (2 * r) := mem_ball_self (by linarith)
  have hw : T^[m] z ∈ ball z (2 * r) := by rw [mem_ball, dist_eq_norm]; linarith
  have hd : DifferentiableOn ℂ (fun w => T^[i] w - w) (ball z (2 * r)) :=
    ((hT.iterate i).sub differentiable_id).differentiableOn
  have hmaps : MapsTo (fun w => T^[i] w - w) (ball z (2 * r))
      (ball ((fun w => T^[i] w - w) z) r) := fun w hw => by
    rw [mem_ball, dist_eq_norm]
    have h1 := norm_sub_le (T^[i] w - w) (T^[i] z - z)
    have h2 := hi w hw
    have h3 := hi z hz
    exact h1.trans_lt (by linarith)
  have h := Complex.dist_le_div_mul_dist_of_mapsTo_ball hd
    (hmaps.mono_right ball_subset_closedBall) hw
  rw [dist_eq_norm, dist_eq_norm] at h
  have e1 : r / (2 * r) = 1 / 2 := by field_simp
  have e2 : T^[i + m] z - T^[i] z - (T^[m] z - z) = T^[i] (T^[m] z) - T^[m] z - (T^[i] z - z) := by
    rw [Function.iterate_add_apply]; ring
  rw [e2, ← e1]
  exact h

/-- Approximate linearity of `i ↦ T^[i * m] - id` while the iterates stay near the identity. -/
private theorem linear_approx (hT : Differentiable ℂ T) {z : ℂ} {r : ℝ} (hr : 0 < r) {m N : ℕ}
    (h : ∀ i < N, ∀ w ∈ ball z (2 * r), ‖T^[i * m] w - w‖ < r / 3) :
    ‖T^[N * m] z - z - N * (T^[m] z - z)‖ ≤ N / 2 * ‖T^[m] z - z‖ := by
  induction N with
  | zero => simp
  | succ N ih =>
    have h1 := ih fun i hi => h i (hi.trans N.lt_succ_self)
    have h2 : ‖T^[N * m + m] z - T^[N * m] z - (T^[m] z - z)‖ ≤ 1 / 2 * ‖T^[m] z - z‖ := by
      rcases Nat.eq_zero_or_pos N with rfl | hN
      · simp
      · refine step_bound hT hr (h N N.lt_succ_self) ?_
        have h3 := h 1 (by omega) z (mem_ball_self (by linarith))
        rwa [one_mul] at h3
    have e : T^[(N + 1) * m] z - z - ((N + 1 : ℕ) : ℂ) * (T^[m] z - z) =
        (T^[N * m] z - z - N * (T^[m] z - z)) +
          (T^[N * m + m] z - T^[N * m] z - (T^[m] z - z)) := by
      rw [Nat.succ_mul]; push_cast; ring
    rw [e]
    refine (norm_add_le _ _).trans ((add_le_add h1 h2).trans (le_of_eq ?_))
    push_cast; ring

/-- Two-sided comparison of `T^[N * m] - id` with `N * (T^[m] - id)`. -/
private theorem linear_approx' {a b : ℂ} {N : ℕ} (h : ‖b - N * a‖ ≤ N / 2 * ‖a‖) :
    N / 2 * ‖a‖ ≤ ‖b‖ ∧ ‖b‖ ≤ 3 / 2 * (N * ‖a‖) := by
  have h1 : ‖(N : ℂ) * a‖ = N * ‖a‖ := by rw [norm_mul, Complex.norm_natCast]
  have h2 := norm_sub_norm_le ((N : ℂ) * a) b
  have h3 := norm_sub_norm_le b ((N : ℂ) * a)
  rw [norm_sub_rev] at h2
  constructor <;> linarith

/-- The displacement `T^[m] - id` on a compact set is controlled by its size on one disc. -/
private theorem comparison (hV : IsOpen V) (hVc : IsPreconnected V) (hT : Differentiable ℂ T)
    (hb : ∀ n, ∀ z ∈ V, ‖T^[n] z‖ ≤ 2) (hfix : ∀ m, 0 < m → ∀ z ∈ V, T^[m] z ≠ z)
    {z₀ : ℂ} {r : ℝ} (hr : 0 < r) (hD : closedBall z₀ r ⊆ V) {L : Set ℂ} (hL : IsCompact L)
    (hLV : L ⊆ V) : ∃ C : ℝ, 0 ≤ C ∧ ∀ m, 0 < m → ∀ s : ℝ,
      (∀ z ∈ closedBall z₀ r, ‖T^[m] z - z‖ ≤ s) → ∀ z ∈ L, ‖T^[m] z - z‖ ≤ C * s := by
  have hMc : IsCompact (L ∪ closedBall z₀ r) := hL.union (isCompact_closedBall _ _)
  obtain ⟨ρ, hρ, hρV⟩ := hMc.exists_cthickening_subset_open hV (union_subset hLV hD)
  obtain ⟨δ, hδ, hclose⟩ := close_of_close hV hVc hT hb hr hD hMc.cthickening hρV
    (ε := ρ / 2 / 3) (by positivity)
  have hsub : ∀ z ∈ L ∪ closedBall z₀ r, ball z (2 * (ρ / 2)) ⊆
      cthickening ρ (L ∪ closedBall z₀ r) := fun z hz w hw => by
    refine mem_cthickening_of_dist_le w z ρ _ hz ?_
    rw [mem_ball] at hw; linarith
  have h4 : ∀ n, ∀ z ∈ V, ‖T^[n] z - z‖ ≤ 4 := fun n z hz => by
    have h1 := norm_sub_le (T^[n] z) z
    have h2 := hb n z hz
    have h3 := hb 0 z hz
    rw [Function.iterate_zero, id] at h3
    linarith
  refine ⟨12 / δ, by positivity, fun m hm s hs z hz => ?_⟩
  have key : ∀ N : ℕ, (∀ i < N, ∀ w ∈ closedBall z₀ r, ‖T^[i * m] w - w‖ ≤ δ) →
      ∀ w ∈ L ∪ closedBall z₀ r, N / 2 * ‖T^[m] w - w‖ ≤ ‖T^[N * m] w - w‖ ∧
        ‖T^[N * m] w - w‖ ≤ 3 / 2 * (N * ‖T^[m] w - w‖) := fun N hN w hw =>
    linear_approx' (linear_approx hT (half_pos hρ) fun i hi y hy =>
      hclose _ (hN i hi) y (hsub w hw hy))
  have hex : ∃ N : ℕ, ¬ ∀ w ∈ closedBall z₀ r, ‖T^[N * m] w - w‖ ≤ δ := by
    by_contra hcon
    push Not at hcon
    have hpos : 0 < ‖T^[m] z - z‖ := norm_pos_iff.2 (sub_ne_zero.2 (hfix m hm z (hLV hz)))
    obtain ⟨N, hN⟩ := exists_nat_gt (8 / ‖T^[m] z - z‖)
    rw [div_lt_iff₀ hpos] at hN
    have h1 := (key N (fun i _ => hcon i) z (.inl hz)).1
    have h2 := h4 (N * m) z (hLV hz)
    linarith
  classical
  have hlt := Nat.find_spec hex
  have hbefore : ∀ i < Nat.find hex, ∀ w ∈ closedBall z₀ r, ‖T^[i * m] w - w‖ ≤ δ :=
    fun i hi => not_not.1 (Nat.find_min hex hi)
  generalize Nat.find hex = N at hlt hbefore
  push Not at hlt
  obtain ⟨w, hw, hwδ⟩ := hlt
  have h1 := (key N hbefore w (.inr hw)).2
  have h2 := (key N hbefore z (.inl hz)).1.trans (h4 (N * m) z (hLV hz))
  have h3 : (N : ℝ) * ‖T^[m] w - w‖ ≤ N * s := mul_le_mul_of_nonneg_left (hs w hw) N.cast_nonneg
  have h5 : δ ≤ 3 / 2 * (N * s) := by linarith
  have hs0 : 0 ≤ s := (norm_nonneg _).trans (hs w hw)
  have h6 := mul_le_mul_of_nonneg_left h5 (norm_nonneg (T^[m] z - z))
  have h7 := mul_le_mul_of_nonneg_right h2 hs0
  rw [div_mul_eq_mul_div, le_div_iff₀ hδ]
  linarith

end Cr.Per
end

/-! ### Invariant fields; limits of iterates are constant -/

section

open Set Metric Filter Topology Complex
open MathlibExt.Analysis.Complex.NormalFamilies

namespace Cr.Per

variable {V : Set ℂ} {T : ℂ → ℂ}

/-- `T` commutes with its iterates. -/
private theorem iter_comm (T : ℂ → ℂ) (n : ℕ) (z : ℂ) : T^[n] (T z) = T (T^[n] z) := by
  rw [← Function.iterate_succ_apply, Function.iterate_succ_apply']

/-- If iterates of `T` converge to the identity, then `T` has a holomorphic invariant field
without zeros. -/
private theorem exists_field (hV : IsOpen V) (hVc : IsPreconnected V) (hne : V.Nonempty)
    (hT : Differentiable ℂ T) (hTV : MapsTo T V V) (hb : ∀ n, ∀ z ∈ V, ‖T^[n] z‖ ≤ 2)
    (hfix : ∀ m, 0 < m → ∀ z ∈ V, T^[m] z ≠ z) {m : ℕ → ℕ} (hm : ∀ k, 0 < m k)
    (hid : ∀ z ∈ V, Tendsto (fun k => T^[m k] z) atTop (𝓝 z)) :
    ∃ X : ℂ → ℂ, DifferentiableOn ℂ X V ∧ (∀ z ∈ V, X z ≠ 0) ∧
      ∀ z ∈ V, X (T z) = deriv T z * X z := by
  obtain ⟨z₀, hz₀⟩ := hne
  obtain ⟨r, hr, hD⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hV.mem_nhds hz₀)
  have hcont : ∀ k, Continuous fun z => ‖T^[m k] z - z‖ := fun k =>
    ((hT.continuous.iterate _).sub continuous_id).norm
  choose ζ hζ hmax using fun k => (isCompact_closedBall z₀ r).exists_isMaxOn
    ⟨z₀, mem_closedBall_self hr.le⟩ (hcont k).continuousOn
  have hs : ∀ k, 0 < ‖T^[m k] (ζ k) - ζ k‖ := fun k =>
    norm_pos_iff.2 (sub_ne_zero.2 (hfix _ (hm k) _ (hD (hζ k))))
  set F : ℕ → ℂ → ℂ := fun k z => (T^[m k] z - z) / (‖T^[m k] (ζ k) - ζ k‖ : ℂ) with hF
  have hFd : ∀ k, DifferentiableOn ℂ (F k) V := fun k =>
    (((hT.iterate _).sub differentiable_id).div_const _).differentiableOn
  have hFn : ∀ k z, ‖F k z‖ = ‖T^[m k] z - z‖ / ‖T^[m k] (ζ k) - ζ k‖ := fun k z => by
    rw [hF, norm_div, Complex.norm_real, norm_norm]
  have hF0 : ∀ k, ∀ z ∈ V, F k z ≠ 0 := fun k z hz => by
    rw [← norm_pos_iff, hFn]
    exact div_pos (norm_pos_iff.2 (sub_ne_zero.2 (hfix _ (hm k) _ hz))) (hs k)
  have hFb : IsLocallyUniformlyBoundedOn V F := fun x hx => by
    obtain ⟨ρ, hρ, hρV⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hV.mem_nhds hx)
    obtain ⟨C, hC, hcomp⟩ := comparison hV hVc hT hb hfix hr hD (isCompact_closedBall x ρ) hρV
    refine ⟨ball x ρ, isOpen_ball, mem_ball_self hρ, ball_subset_closedBall.trans hρV, C, hC,
      fun k y hy => ?_⟩
    rw [hFn, div_le_iff₀ (hs k)]
    exact hcomp (m k) (hm k) _ (fun z hz => hmax k hz) y (ball_subset_closedBall hy)
  obtain ⟨φ, hφ, X, hX, hlim⟩ := montel hV F hFd hFb
  refine ⟨X, hX, ?_, fun z hz => ?_⟩
  · refine (hlim.eqOn_zero_or_ne_zero (.of_forall fun k => hFd _) hV hVc
      (.of_forall fun k => hF0 _)).resolve_left fun h0 => ?_
    have hu := (tendstoLocallyUniformlyOn_iff_forall_isCompact hV).1 hlim _ hD
      (isCompact_closedBall _ _)
    obtain ⟨k, hk⟩ := (Metric.tendstoUniformlyOn_iff.1 hu 1 one_pos).exists
    have h1 := hk (ζ (φ k)) (hζ _)
    rw [h0 (hD (hζ _)), Pi.zero_apply, dist_zero_left, hFn, div_self (hs _).ne'] at h1
    exact lt_irrefl _ h1
  · have h1 := hlim.tendsto_at (hTV hz)
    have h2 : Tendsto (fun k => slope T z (T^[m (φ k)] z)) atTop (𝓝 (deriv T z)) := by
      refine (hasDerivAt_iff_tendsto_slope.1 (hT z).hasDerivAt).comp
        (tendsto_nhdsWithin_iff.2 ⟨(hid z hz).comp hφ.tendsto_atTop, ?_⟩)
      exact .of_forall fun k => hfix _ (hm _) z hz
    refine tendsto_nhds_unique h1 ((h2.mul (hlim.tendsto_at hz)).congr fun k => ?_)
    have h3 : T^[m (φ k)] z - z ≠ 0 := sub_ne_zero.2 (hfix _ (hm _) z hz)
    rw [slope_def_field, hF]
    simp only [iter_comm]
    field_simp

/-- Iterates `T^[m k]`, `m k > 0`, of a self-map without periodic points do not converge to
the identity, if `V` has primitives. -/
private theorem not_recurrent (hV : IsOpen V) (hVc : IsPreconnected V) (hne : V.Nonempty)
    (hT : Differentiable ℂ T) (hTV : MapsTo T V V) (hb : ∀ n, ∀ z ∈ V, ‖T^[n] z‖ ≤ 2)
    (hfix : ∀ m, 0 < m → ∀ z ∈ V, T^[m] z ≠ z)
    (hprim : ∀ f : ℂ → ℂ, DifferentiableOn ℂ f V → ∃ F : ℂ → ℂ, ∀ z ∈ V, HasDerivAt F (f z) z)
    {m : ℕ → ℕ} (hm : ∀ k, 0 < m k)
    (hid : ∀ z ∈ V, Tendsto (fun k => T^[m k] z) atTop (𝓝 z)) : False := by
  obtain ⟨X, hX, hX0, hXT⟩ := exists_field hV hVc hne hT hTV hb hfix hm hid
  obtain ⟨Φ, hΦ⟩ := hprim (fun z => (X z)⁻¹) (hX.inv hX0)
  have hd : ∀ z ∈ V, HasDerivAt (fun z => Φ (T z) - Φ z) 0 z := fun z hz => by
    have h1 := ((hΦ _ (hTV hz)).comp z (hT z).hasDerivAt).sub (hΦ z hz)
    have h2 := hX0 _ (hTV hz)
    have h3 := hX0 _ hz
    rw [hXT z hz] at h1 h2
    have h4 := left_ne_zero_of_mul h2
    have e : (deriv T z * X z)⁻¹ * deriv T z - (X z)⁻¹ = 0 := by field_simp; ring
    rw [e] at h1
    exact h1
  obtain ⟨β, hβ⟩ := hV.exists_is_const_of_deriv_eq_zero hVc
    (fun z hz => (hd z hz).differentiableAt.differentiableWithinAt) fun z hz => (hd z hz).deriv
  obtain ⟨z, hz⟩ := hne
  have hn : ∀ n : ℕ, T^[n] z ∈ V ∧ Φ (T^[n] z) = Φ z + n * β := fun n => by
    induction n with
    | zero => simpa using hz
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      refine ⟨hTV ih.1, ?_⟩
      have h1 := hβ _ ih.1
      push_cast
      linear_combination h1 + ih.2
  have h0 : Tendsto (fun k => Φ (T^[m k] z) - Φ z) atTop (𝓝 0) := by
    have h1 := ((hΦ z hz).continuousAt.tendsto.comp (hid z hz)).sub_const (Φ z)
    rwa [sub_self] at h1
  have hβ0 : β = 0 := by
    have h1 : ‖β‖ ≤ 0 := by
      refine ge_of_tendsto (by simpa using h0.norm) (.of_forall fun k => ?_)
      rw [(hn (m k)).2, add_sub_cancel_left, norm_mul, Complex.norm_natCast]
      exact le_mul_of_one_le_left (norm_nonneg _) (by exact_mod_cast hm k)
    exact norm_le_zero_iff.1 h1
  have hev := (hΦ z hz).eventually_ne (c := Φ z) (inv_ne_zero (hX0 z hz))
  obtain ⟨k, hk⟩ := ((tendsto_nhdsWithin_iff.2 ⟨hid z hz,
    .of_forall fun k => hfix _ (hm k) z hz⟩).eventually hev).exists
  exact hk (by rw [(hn (m k)).2, hβ0, mul_zero, add_zero])

/-- No locally uniform limit of a subsequence of iterates maps `V` onto an open subset
of `V`. -/
private theorem not_open_limit (hV : IsOpen V) (hVc : IsPreconnected V) (hne : V.Nonempty)
    (hT : Differentiable ℂ T) (hTV : MapsTo T V V) (hb : ∀ n, ∀ z ∈ V, ‖T^[n] z‖ ≤ 2)
    (hfix : ∀ m, 0 < m → ∀ z ∈ V, T^[m] z ≠ z)
    (hprim : ∀ f : ℂ → ℂ, DifferentiableOn ℂ f V → ∃ F : ℂ → ℂ, ∀ z ∈ V, HasDerivAt F (f z) z)
    {n : ℕ → ℕ} (hn : StrictMono n) {g : ℂ → ℂ}
    (hg : TendstoLocallyUniformlyOn (fun k => T^[n k]) g atTop V) (hgV : g '' V ⊆ V)
    (hgo : IsOpen (g '' V)) : False := by
  obtain ⟨φ, hφ, h, hh, hlim⟩ := montel_iter hV hT hb fun k => n (k + 1) - n k
  have hcomp : ∀ w ∈ g '' V, h w = w := by
    rintro _ ⟨z, hz, rfl⟩
    have h1 : Tendsto (fun j => T^[n (φ j)] z) atTop (𝓝 (g z)) :=
      (hg.tendsto_at hz).comp hφ.tendsto_atTop
    have h2 : Tendsto (fun j => T^[n (φ j + 1)] z) atTop (𝓝 (g z)) :=
      (hg.tendsto_at hz).comp ((tendsto_add_atTop_nat 1).comp hφ.tendsto_atTop)
    have hgz : g z ∈ V := hgV (mem_image_of_mem g hz)
    have h3 := hlim.tendsto_comp (hh.continuousOn _ hgz) hgz
      (tendsto_nhdsWithin_iff.2 ⟨h1, .of_forall fun j => hTV.iterate _ hz⟩)
    refine tendsto_nhds_unique (h3.congr fun j => ?_) h2
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel (hn (Nat.lt_succ_self _)).le]
  have hid := eq_id_of_open hV hVc hh hgo hgV (hne.image g) hcomp
  refine not_recurrent hV hVc hne hT hTV hb hfix hprim
    (m := fun j => n (φ j + 1) - n (φ j)) (fun j => Nat.sub_pos_of_lt (hn (Nat.lt_succ_self _)))
    fun z hz => ?_
  have h1 := hlim.tendsto_at hz
  rwa [hid z hz] at h1

end Cr.Per
end

/-! ### Convergence of the iterates to a point -/

section

open Set Metric Filter Topology Complex

namespace Cr.Per

variable {V : Set ℂ} {T : ℂ → ℂ}

/-- Every subsequence of the iterates has a further subsequence converging on `V` to one
fixed point of `T`. -/
private theorem exists_fixed_limit (hV : IsOpen V) (hVc : IsPreconnected V) (hne : V.Nonempty)
    (hT : Differentiable ℂ T) (hTV : MapsTo T V V) (hb : ∀ n, ∀ z ∈ V, ‖T^[n] z‖ ≤ 2)
    (hfix : ∀ m, 0 < m → ∀ z ∈ V, T^[m] z ≠ z)
    (hprim : ∀ f : ℂ → ℂ, DifferentiableOn ℂ f V → ∃ F : ℂ → ℂ, ∀ z ∈ V, HasDerivAt F (f z) z)
    (hreg : ∀ U : Set ℂ, IsOpen U → U ⊆ closure V → U ⊆ V) {n : ℕ → ℕ} (hn : StrictMono n) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ w, T w = w ∧
      ∀ z ∈ V, Tendsto (fun k => T^[n (φ k)] z) atTop (𝓝 w) := by
  obtain ⟨φ, hφ, g, hg, hlim⟩ := montel_iter hV hT hb n
  refine ⟨φ, hφ, ?_⟩
  rcases (hg.analyticOnNhd hV).is_constant_or_isOpen hVc with ⟨w, hw⟩ | hopen
  · have hlim' : ∀ z ∈ V, Tendsto (fun k => T^[n (φ k)] z) atTop (𝓝 w) := fun z hz => by
      have h1 := hlim.tendsto_at hz
      rwa [hw z hz] at h1
    refine ⟨w, ?_, hlim'⟩
    obtain ⟨z, hz⟩ := hne
    refine tendsto_nhds_unique (((hT.continuous.tendsto w).comp (hlim' z hz)).congr fun k => ?_)
      (hlim' (T z) (hTV hz))
    rw [Function.comp_apply, iter_comm]
  · have hgo := hopen V subset_rfl hV
    refine (not_open_limit hV hVc hne hT hTV hb hfix hprim (hn.comp hφ) hlim
      (hreg _ hgo ?_) hgo).elim
    rintro _ ⟨z, hz, rfl⟩
    exact mem_closure_of_tendsto (hlim.tendsto_at hz) (.of_forall fun k => hTV.iterate _ hz)

/-- A map expands distances to a repelling fixed point. -/
private theorem exists_expansion {w : ℂ} (hT : Differentiable ℂ T) (hw : T w = w)
    (h : 1 < ‖deriv T w‖) :
    ∃ δ > 0, ∃ ρ : ℝ, 1 < ρ ∧ ∀ x, ‖x - w‖ ≤ δ → ρ * ‖x - w‖ ≤ ‖T x - w‖ := by
  obtain ⟨ρ, hρ1, hρ2⟩ := exists_between h
  have h1 := (hasDerivAt_iff_isLittleO.1 (hT w).hasDerivAt).def (sub_pos.2 hρ2)
  obtain ⟨δ, hδ, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.1 h1
  refine ⟨δ, hδ, ρ, hρ1, fun x hx => ?_⟩
  have h2 : ‖T x - T w - (x - w) • deriv T w‖ ≤ (‖deriv T w‖ - ρ) * ‖x - w‖ :=
    hball (by rwa [mem_closedBall, dist_eq_norm])
  rw [hw, smul_eq_mul, norm_sub_rev] at h2
  have h3 := norm_sub_norm_le ((x - w) * deriv T w) (T x - w)
  rw [norm_mul] at h3
  linarith

/-- An orbit that never meets a repelling fixed point leaves its neighbourhood. -/
private theorem exists_exit {w : ℂ} {δ ρ : ℝ} (hρ : 1 < ρ)
    (hexp : ∀ x, ‖x - w‖ ≤ δ → ρ * ‖x - w‖ ≤ ‖T x - w‖) {x : ℕ → ℂ}
    (hx : ∀ n, x (n + 1) = T (x n)) (hxw : ∀ n, x n ≠ w) {n : ℕ} (hn : ‖x n - w‖ ≤ δ) :
    ∃ k ≥ n, ‖x k - w‖ ≤ δ ∧ δ < ‖x (k + 1) - w‖ := by
  by_contra hcon
  push Not at hcon
  have h1 : ∀ j, ‖x (n + j) - w‖ ≤ δ ∧ ρ ^ j * ‖x n - w‖ ≤ ‖x (n + j) - w‖ := fun j => by
    induction j with
    | zero => simpa using hn
    | succ j ih =>
      refine ⟨hcon _ (Nat.le_add_right _ _) ih.1, ?_⟩
      rw [← add_assoc, hx]
      refine le_trans ?_ (hexp _ ih.1)
      rw [pow_succ', mul_assoc]
      exact mul_le_mul_of_nonneg_left ih.2 (by linarith)
  have hpos : 0 < ‖x n - w‖ := norm_pos_iff.2 (sub_ne_zero.2 (hxw n))
  obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt (δ / ‖x n - w‖) hρ
  rw [div_lt_iff₀ hpos] at hj
  linarith [(h1 j).1, (h1 j).2]

/-- If every nonzero fixed point of `T` is repelling, all orbits in `V` converge to `0`. -/
private theorem tendsto_zero (hV : IsOpen V) (hVc : IsPreconnected V)
    (hT : Differentiable ℂ T) (hTV : MapsTo T V V) (hb : ∀ n, ∀ z ∈ V, ‖T^[n] z‖ ≤ 2)
    (hfix : ∀ m, 0 < m → ∀ z ∈ V, T^[m] z ≠ z)
    (hprim : ∀ f : ℂ → ℂ, DifferentiableOn ℂ f V → ∃ F : ℂ → ℂ, ∀ z ∈ V, HasDerivAt F (f z) z)
    (hreg : ∀ U : Set ℂ, IsOpen U → U ⊆ closure V → U ⊆ V)
    (hrep : ∀ w, T w = w → w ≠ 0 → 1 < ‖deriv T w‖) {z : ℂ} (hz : z ∈ V) :
    Tendsto (fun n => T^[n] z) atTop (𝓝 0) := by
  have hne : V.Nonempty := ⟨z, hz⟩
  refine tendsto_of_subseq_tendsto fun ns hns => ?_
  obtain ⟨ψ, hψ, hψ'⟩ := strictMono_subseq_of_tendsto_atTop hns
  obtain ⟨φ, hφ, w, hw, hlim⟩ :=
    exists_fixed_limit hV hVc hne hT hTV hb hfix hprim hreg hψ'
  refine ⟨ψ ∘ φ, ?_⟩
  suffices h0 : w = 0 by rw [← h0]; exact hlim z hz
  by_contra hw0
  obtain ⟨δ, hδ, ρ, hρ, hexp⟩ := exists_expansion hT hw (hrep w hw hw0)
  have hwV : w ∉ V := fun h => hfix 1 one_pos w h hw
  have hxw : ∀ n, T^[n] z ≠ w := fun n h => hwV (h ▸ hTV.iterate n hz)
  have hfreq : ∃ᶠ k in atTop, ‖T^[k] z - w‖ ≤ δ ∧ δ < ‖T^[k + 1] z - w‖ := by
    refine frequently_atTop.2 fun N => ?_
    have h1 := (hlim z hz).eventually (closedBall_mem_nhds w hδ)
    obtain ⟨k, hk, hkN⟩ := (h1.and ((hψ'.comp hφ).tendsto_atTop.eventually_ge_atTop N)).exists
    obtain ⟨j, hj, hj'⟩ := exists_exit (x := fun n => T^[n] z) hρ hexp
      (fun n => Function.iterate_succ_apply' T n z) hxw (mem_closedBall_iff_norm.1 hk)
    exact ⟨j, le_trans hkN hj, hj'⟩
  obtain ⟨n, hn, hnP⟩ := extraction_of_frequently_atTop hfreq
  obtain ⟨φ', -, w', hw', hlim'⟩ :=
    exists_fixed_limit hV hVc hne hT hTV hb hfix hprim hreg hn
  have h1 : ‖w' - w‖ ≤ δ :=
    le_of_tendsto ((hlim' z hz).sub_const w).norm (.of_forall fun k => (hnP _).1)
  have h2 := hexp w' h1
  rw [hw'] at h2
  have h3 : ‖w' - w‖ ≤ 0 := by
    by_contra h
    have h5 := mul_lt_mul_of_pos_right hρ (not_le.1 h)
    linarith
  have h4 : δ ≤ ‖w' - w‖ := by
    have h5 : Tendsto (fun k => T^[n (φ' k) + 1] z) atTop (𝓝 w') := by
      have h6 := (hT.continuous.tendsto w').comp (hlim' z hz)
      rw [hw'] at h6
      exact h6.congr fun k => (Function.iterate_succ_apply' T _ z).symm
    exact ge_of_tendsto (h5.sub_const w).norm (.of_forall fun k => (hnP _).2.le)
  linarith

end Cr.Per
end

/-! ### Logarithms along an orbit -/

section

open Set Metric Filter Topology Complex
open MathlibExt.Analysis.Complex.NormalFamilies

namespace Cr.Per

/-- Bloch's theorem: a holomorphic function on a disc no two values of which differ by `2πi`
has a bounded derivative at the centre. -/
private theorem exists_bloch_bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ (f : ℂ → ℂ) (z : ℂ) (r : ℝ), 0 < r →
    DifferentiableOn ℂ f (ball z r) →
    (∀ a ∈ ball z r, ∀ b ∈ ball z r, f a - f b ≠ 2 * Real.pi * I) → ‖deriv f z‖ * r ≤ C := by
  obtain ⟨B, hB, hbloch⟩ := MathlibExt.Analysis.Complex.BlochWanted.bloch
  refine ⟨4 / B, by positivity, fun f z r hr hf hne => ?_⟩
  by_contra hcon
  rw [not_le, div_lt_iff₀ hB] at hcon
  set a := deriv f z * r with ha
  have hna : ‖a‖ = ‖deriv f z‖ * r := by
    rw [ha, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le]
  rw [← hna] at hcon
  have ha0 : a ≠ 0 := by
    rintro h
    rw [h, norm_zero, zero_mul] at hcon
    linarith
  have hmaps : MapsTo (fun ζ : ℂ => z + r * ζ) (ball 0 1) (ball z r) := fun ζ hζ => by
    rw [mem_ball_zero_iff] at hζ
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hr.le]
    exact mul_lt_of_lt_one_right hr hζ
  have hline : ∀ ζ : ℂ, HasDerivAt (fun ζ : ℂ => z + r * ζ) (r : ℂ) ζ := fun ζ => by
    simpa using ((hasDerivAt_id ζ).const_mul (r : ℂ)).const_add z
  have hF : DifferentiableOn ℂ (fun ζ => f (z + r * ζ) / a) (ball 0 1) :=
    (hf.comp (fun ζ _ => (hline ζ).differentiableAt.differentiableWithinAt) hmaps).div_const a
  have hF' : deriv (fun ζ => f (z + r * ζ) / a) 0 = 1 := by
    have h1 : HasDerivAt f (deriv f z) (z + r * 0) := by
      rw [mul_zero, add_zero]
      exact (hf.differentiableAt (ball_mem_nhds z hr)).hasDerivAt
    have h2 := ((h1.comp (0 : ℂ) (hline 0)).div_const a).deriv
    rw [← ha, div_self ha0] at h2
    exact h2
  obtain ⟨W, w, -, hW, -, -, himg⟩ := hbloch _ hF hF'
  have hmem : ∀ t : ℂ, ‖t‖ ≤ 4 → w + t / a ∈ ball w B := fun t ht => by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_div,
      div_lt_iff₀ (norm_pos_iff.2 ha0)]
    linarith
  have hpi : ‖(Real.pi : ℂ) * I‖ ≤ 4 := by
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
    exact Real.pi_le_four
  have h1 := hmem _ hpi
  have h2 := hmem (-(Real.pi * I)) (by rwa [norm_neg])
  rw [← himg] at h1 h2
  obtain ⟨x, hx, hx'⟩ := h1
  obtain ⟨y, hy, hy'⟩ := h2
  refine hne _ (hmaps (hW hx)) _ (hmaps (hW hy)) ?_
  have hx2 := (div_eq_iff ha0).1 hx'
  have hy2 := (div_eq_iff ha0).1 hy'
  rw [hx2, hy2]
  field_simp
  ring

/-- Holomorphic functions with controlled derivatives and a common zero are locally bounded. -/
private theorem locallyBounded_of_deriv {V : Set ℂ} (hV : IsOpen V) (hVc : IsPreconnected V)
    {F : ℕ → ℂ → ℂ} (hF : ∀ n, DifferentiableOn ℂ (F n) V) {C : ℝ}
    (hC : ∀ n z r, 0 < r → ball z r ⊆ V → ‖deriv (F n) z‖ * r ≤ C) {z₀ : ℂ} (hz₀ : z₀ ∈ V)
    (h0 : ∀ n, F n z₀ = 0) : IsLocallyUniformlyBoundedOn V F := by
  have hloc : ∀ x ∈ V, ∃ r > 0, ball x r ⊆ V ∧ ∀ y ∈ ball x r, ∀ n, ‖F n y - F n x‖ ≤ C := by
    intro x hx
    obtain ⟨ε, hε, hεV⟩ := Metric.isOpen_iff.1 hV x hx
    refine ⟨ε / 2, half_pos hε, (ball_subset_ball (half_le_self hε.le)).trans hεV,
      fun y hy n => ?_⟩
    have hsub : ∀ w ∈ ball x (ε / 2), ball w (ε / 2) ⊆ V := fun w hw v hv => by
      refine hεV ?_
      rw [mem_ball] at hw hv ⊢
      linarith [dist_triangle v w x]
    have h1 := (convex_ball x (ε / 2)).norm_image_sub_le_of_norm_deriv_le (𝕜 := ℂ) (f := F n)
      (C := C / (ε / 2)) (fun w hw => (hF n).differentiableAt
        (hV.mem_nhds (hsub w hw (mem_ball_self (half_pos hε)))))
      (fun w hw => (le_div_iff₀ (half_pos hε)).2 (hC n w _ (half_pos hε) (hsub w hw)))
      (mem_ball_self (half_pos hε)) hy
    have hC0 : 0 ≤ C := (mul_nonneg (norm_nonneg _) (half_pos hε).le).trans
      (hC n x _ (half_pos hε) (hsub x (mem_ball_self (half_pos hε))))
    rw [mem_ball, dist_eq_norm] at hy
    refine h1.trans ?_
    rw [div_mul_eq_mul_div, div_le_iff₀ (half_pos hε)]
    exact mul_le_mul_of_nonneg_left hy.le hC0
  have hbdd : ∀ x ∈ V, ∃ A : ℝ, ∀ n, ‖F n x‖ ≤ A := by
    intro x hx
    refine (hVc.induction₂ (fun x y => (∃ A : ℝ, ∀ n, ‖F n x‖ ≤ A) ↔ ∃ A : ℝ, ∀ n, ‖F n y‖ ≤ A)
      (fun x hx => ?_) (fun x y z _ _ _ h1 h2 => h1.trans h2) (fun x y _ _ h => h.symm)
      hz₀ hx).1 ⟨0, fun n => by rw [h0, norm_zero]⟩
    obtain ⟨r, hr, -, hb⟩ := hloc x hx
    refine mem_nhdsWithin_of_mem_nhds (mem_of_superset (ball_mem_nhds x hr) fun y hy => ?_)
    constructor
    · rintro ⟨A, hA⟩
      exact ⟨C + A, fun n => by linarith [norm_sub_norm_le (F n y) (F n x), hb y hy n, hA n]⟩
    · rintro ⟨A, hA⟩
      exact ⟨C + A, fun n => by
        linarith [norm_sub_norm_le (F n x) (F n y), norm_sub_rev (F n x) (F n y), hb y hy n, hA n]⟩
  intro x hx
  obtain ⟨r, hr, hrV, hb⟩ := hloc x hx
  obtain ⟨A, hA⟩ := hbdd x hx
  refine ⟨ball x r, isOpen_ball, mem_ball_self hr, hrV, |C + A|, abs_nonneg _, fun n y hy => ?_⟩
  exact le_trans (by linarith [norm_sub_norm_le (F n y) (F n x), hb y hy n, hA n]) (le_abs_self _)

/-- Dirichlet: a nonzero multiple of `i` has a positive multiple close to a nonzero multiple
of `2πi`. -/
private theorem exists_close_multiple {β : ℂ} (hre : β.re = 0) (hβ : β ≠ 0) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (m : ℕ) (k : ℤ), k ≠ 0 ∧ ‖(k : ℂ) * (2 * Real.pi * I) - m * β‖ < δ := by
  have h2pi : 0 < 2 * Real.pi := by positivity
  have hβn : 0 < ‖β‖ := norm_pos_iff.2 hβ
  have him : β = β.im * I := by
    apply Complex.ext <;> simp [hre]
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * Real.pi / min δ ‖β‖)
  have hN0 : (0 : ℝ) < N := lt_of_le_of_lt (by positivity) hN
  obtain ⟨m, hm, -, hmN⟩ := Real.exists_nat_abs_mul_sub_round_le (β.im / (2 * Real.pi))
    (n := N) (by exact_mod_cast hN0)
  generalize round ((m : ℝ) * (β.im / (2 * Real.pi))) = k at hmN
  have hnorm : ‖(k : ℂ) * (2 * Real.pi * I) - m * β‖ =
      2 * Real.pi * |m * (β.im / (2 * Real.pi)) - k| := by
    have e : (k : ℂ) * (2 * Real.pi * I) - m * β =
        ((-(2 * Real.pi * (m * (β.im / (2 * Real.pi)) - k)) : ℝ) : ℂ) * I := by
      conv_lhs => rw [him]
      push_cast
      field_simp
      ring
    rw [e, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, norm_neg, Real.norm_eq_abs,
      abs_mul, abs_of_pos h2pi]
  have hlt : ‖(k : ℂ) * (2 * Real.pi * I) - m * β‖ < min δ ‖β‖ := by
    rw [hnorm]
    rw [div_lt_iff₀ (lt_min hδ hβn), mul_comm (N : ℝ), ← div_lt_iff₀ hN0] at hN
    refine lt_of_le_of_lt ?_ hN
    rw [div_eq_mul_one_div (2 * Real.pi) (N : ℝ)]
    refine mul_le_mul_of_nonneg_left (hmN.trans ?_) h2pi.le
    exact one_div_le_one_div_of_le hN0 (by linarith)
  refine ⟨m, k, fun hk => ?_, hlt.trans_le (min_le_left _ _)⟩
  rw [hk, Int.cast_zero, zero_mul, zero_sub, norm_neg, norm_mul, Complex.norm_natCast] at hlt
  have h1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  linarith [hlt.trans_le (min_le_right _ _), le_mul_of_one_le_left hβn.le h1]

end Cr.Per
end

/-! ### Orbits in a domain do not converge to a neutral fixed point -/

section

open Set Metric Filter Topology Complex
open MathlibExt.Analysis.Complex.NormalFamilies

namespace Cr.Per

variable {V : Set ℂ} {T : ℂ → ℂ} {ℓ : ℂ → ℂ}

/-- Values of a logarithm never differ by a nonzero multiple of `2πi`. -/
private theorem log_sub_ne (hexp : ∀ z ∈ V, exp (ℓ z) = z) {y y' : ℂ} (hy : y ∈ V) (hy' : y' ∈ V)
    {k : ℤ} (h : ℓ y - ℓ y' = k * (2 * Real.pi * I)) : k = 0 := by
  have h1 : y = y' := by
    rw [← hexp y hy, ← hexp y' hy']
    exact Complex.exp_eq_exp_iff_exists_int.2 ⟨k, by rw [← h]; ring⟩
  rw [h1, sub_self, eq_comm, mul_eq_zero] at h
  exact_mod_cast h.resolve_right (by simp [Real.pi_ne_zero])

/-- The normalised logarithms of the iterates are locally bounded. -/
private theorem log_iter_locallyBounded (hV : IsOpen V) (hVc : IsPreconnected V)
    (hT : Differentiable ℂ T) (hTV : MapsTo T V V) (hℓ : DifferentiableOn ℂ ℓ V)
    (hexp : ∀ z ∈ V, exp (ℓ z) = z) {z₀ : ℂ} (hz₀ : z₀ ∈ V) :
    (∀ n, DifferentiableOn ℂ (fun z => ℓ (T^[n] z) - ℓ (T^[n] z₀)) V) ∧
      IsLocallyUniformlyBoundedOn V fun n z => ℓ (T^[n] z) - ℓ (T^[n] z₀) := by
  have hd : ∀ n, DifferentiableOn ℂ (fun z => ℓ (T^[n] z) - ℓ (T^[n] z₀)) V := fun n =>
    (hℓ.comp (hT.iterate n).differentiableOn (hTV.iterate n)).sub_const _
  obtain ⟨C, -, hC⟩ := exists_bloch_bound
  refine ⟨hd, locallyBounded_of_deriv hV hVc hd (C := C) (fun n z r hr hrV => ?_) hz₀
    fun n => sub_self _⟩
  refine hC _ z r hr ((hd n).mono hrV) fun a ha b hb hab => ?_
  refine one_ne_zero (log_sub_ne hexp (hTV.iterate n (hrV ha)) (hTV.iterate n (hrV hb)) (k := 1) ?_)
  rw [Int.cast_one, one_mul, ← hab]
  ring

/-- Along orbits converging to `0` the limit of the normalised logarithms is an Abel function. -/
private theorem abel_of_limit (hV : IsOpen V) (hVc : IsPreconnected V)
    (hT : Differentiable ℂ T) (hTV : MapsTo T V V) (hexp : ∀ z ∈ V, exp (ℓ z) = z)
    (hT0 : T 0 = 0) (hlim : ∀ z ∈ V, Tendsto (fun n => T^[n] z) atTop (𝓝 0)) {z₀ : ℂ}
    {φ : ℕ → ℕ} (hφ : StrictMono φ) {u : ℂ → ℂ} (hu : DifferentiableOn ℂ u V)
    (hlu : ∀ z ∈ V, Tendsto (fun j => ℓ (T^[φ j] z) - ℓ (T^[φ j] z₀)) atTop (𝓝 (u z))) :
    ∃ β, (∀ z ∈ V, exp β = deriv T 0) ∧ ∀ z ∈ V, u (T z) = u z + β := by
  have h1 : ∀ z ∈ V, exp (u (T z) - u z) = deriv T 0 := fun z hz => by
    have h2 := (Complex.continuous_exp.tendsto _).comp ((hlu _ (hTV hz)).sub (hlu z hz))
    have h3 : Tendsto (fun j => slope T 0 (T^[φ j] z)) atTop (𝓝 (deriv T 0)) := by
      refine (hasDerivAt_iff_tendsto_slope.1 (hT 0).hasDerivAt).comp
        (tendsto_nhdsWithin_iff.2 ⟨(hlim z hz).comp hφ.tendsto_atTop, .of_forall fun j h => ?_⟩)
      exact Complex.exp_ne_zero _ ((hexp _ (hTV.iterate (φ j) hz)).trans h)
    refine tendsto_nhds_unique h2 (h3.congr fun j => ?_)
    have h4 : T^[φ j] (T z) = T (T^[φ j] z) := by
      rw [← Function.iterate_succ_apply, Function.iterate_succ_apply']
    have h5 := hTV.iterate (φ j) hz
    rw [Function.comp_apply, sub_sub_sub_cancel_right, h4, Complex.exp_sub, hexp _ (hTV h5),
      hexp _ h5, slope_def_field, hT0, sub_zero, sub_zero]
  have hud : ∀ z ∈ V, HasDerivAt u (deriv u z) z := fun z hz =>
    (hu.differentiableAt (hV.mem_nhds hz)).hasDerivAt
  have hd : ∀ z ∈ V, HasDerivAt (fun z => u (T z) - u z) 0 z := fun z hz => by
    have h2 := ((hud _ (hTV hz)).comp z (hT z).hasDerivAt).sub (hud z hz)
    have h3 : HasDerivAt (fun z => exp (u (T z) - u z)) 0 z :=
      (hasDerivAt_const z (deriv T 0)).congr_of_eventuallyEq
        (eventually_of_mem (hV.mem_nhds hz) h1)
    have h4 := (mul_eq_zero.1 (h2.cexp.unique h3)).resolve_left (Complex.exp_ne_zero _)
    rw [h4] at h2
    exact h2
  obtain ⟨β, hβ⟩ := hV.exists_is_const_of_deriv_eq_zero hVc
    (fun z hz => (hd z hz).differentiableAt.differentiableWithinAt) fun z hz => (hd z hz).deriv
  exact ⟨β, fun z hz => by rw [← hβ z hz]; exact h1 z hz,
    fun z hz => by linear_combination hβ z hz⟩

/-- Hurwitz step: the limit of the normalised logarithms omits `2πik - mβ` for `k ≠ 0`. -/
private theorem limit_omits (hV : IsOpen V) (hVc : IsPreconnected V)
    (hT : Differentiable ℂ T) (hTV : MapsTo T V V) (hexp : ∀ z ∈ V, exp (ℓ z) = z)
    {z₀ : ℂ} (hz₀ : z₀ ∈ V) {φ : ℕ → ℕ} {u : ℂ → ℂ}
    (hd : ∀ n, DifferentiableOn ℂ (fun z => ℓ (T^[n] z) - ℓ (T^[n] z₀)) V)
    (hlu : TendstoLocallyUniformlyOn (fun j z => ℓ (T^[φ j] z) - ℓ (T^[φ j] z₀)) u atTop V)
    {β : ℂ} (hβ0 : β ≠ 0) (hβ : ∀ z ∈ V, u (T z) = u z + β) {m : ℕ} {k : ℤ} (hk : k ≠ 0) :
    ∀ z ∈ V, u z ≠ (k : ℂ) * (2 * Real.pi * I) - m * β := by
  set c : ℂ := (k : ℂ) * (2 * Real.pi * I) with hc
  have hum : ∀ n : ℕ, ∀ z ∈ V, u (T^[n] z) = u z + n * β := fun n z hz => by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply', hβ _ (hTV.iterate n hz), ih]
      push_cast; ring
  have hcomp := hlu.comp T^[m] (hTV.iterate m) (hT.iterate m).continuous.continuousOn
  have hG : TendstoLocallyUniformlyOn
      (fun j z => ℓ (T^[φ j] (T^[m] z)) - ℓ (T^[φ j] z₀) - c) (fun z => u (T^[m] z) - c)
      atTop V := by
    rw [Metric.tendstoLocallyUniformlyOn_iff] at hcomp ⊢
    intro ε hε x hx
    obtain ⟨t, ht, h⟩ := hcomp ε hε x hx
    exact ⟨t, ht, h.mono fun j hj y hy => by rw [dist_sub_right]; exact hj y hy⟩
  have hGd : ∀ j, DifferentiableOn ℂ
      (fun z => ℓ (T^[φ j] (T^[m] z)) - ℓ (T^[φ j] z₀) - c) V := fun j =>
    ((hd (φ j)).comp (hT.iterate m).differentiableOn (hTV.iterate m)).sub_const c
  have hG0 : ∀ j, ∀ z ∈ V, ℓ (T^[φ j] (T^[m] z)) - ℓ (T^[φ j] z₀) - c ≠ 0 := fun j z hz h =>
    hk (log_sub_ne hexp (hTV.iterate _ (hTV.iterate _ hz)) (hTV.iterate _ hz₀) (sub_eq_zero.1 h))
  intro z hz hzc
  rcases hG.eqOn_zero_or_ne_zero (.of_forall hGd) hV hVc (.of_forall hG0) with h | h
  · have h1 : u (T^[m] z₀) - c = 0 := h hz₀
    have h2 : u (T^[m] (T z₀)) - c = 0 := h (hTV hz₀)
    rw [hum m _ hz₀] at h1
    rw [hum m _ (hTV hz₀), hβ _ hz₀] at h2
    exact hβ0 (by linear_combination h2 - h1)
  · exact h z hz (by rw [hum m z hz, hzc]; ring)

/-- **Snail lemma.** Orbits in `V` cannot converge to a neutral fixed point outside `V` whose
multiplier is not `1`, if `V` carries a logarithm. -/
private theorem snail (hV : IsOpen V) (hVc : IsPreconnected V) (hne : V.Nonempty)
    (hT : Differentiable ℂ T) (hTV : MapsTo T V V) (hℓ : DifferentiableOn ℂ ℓ V)
    (hexp : ∀ z ∈ V, exp (ℓ z) = z) (hT0 : T 0 = 0)
    (hlim : ∀ z ∈ V, Tendsto (fun n => T^[n] z) atTop (𝓝 0)) (hn : ‖deriv T 0‖ = 1)
    (h1 : deriv T 0 ≠ 1) : False := by
  obtain ⟨z₀, hz₀⟩ := hne
  obtain ⟨hd, hb⟩ := log_iter_locallyBounded hV hVc hT hTV hℓ hexp hz₀
  obtain ⟨φ, hφ, u, hu, hlu⟩ := montel hV _ hd hb
  obtain ⟨β, hβe, hβ⟩ := abel_of_limit hV hVc hT hTV hexp hT0 hlim hφ hu
    fun z hz => hlu.tendsto_at hz
  have hu0 : u z₀ = 0 := tendsto_nhds_unique (hlu.tendsto_at hz₀) (by simp)
  have hβ0 : β ≠ 0 := by
    rintro rfl
    exact h1 (by rw [← hβe z₀ hz₀, Complex.exp_zero])
  have hre : β.re = 0 := by
    rw [← hβe z₀ hz₀, Complex.norm_exp] at hn
    exact Real.exp_eq_one_iff _ |>.1 hn
  rcases (hu.analyticOnNhd hV).is_constant_or_isOpen hVc with ⟨w, hw⟩ | hopen
  · have h2 := hβ z₀ hz₀
    rw [hw _ (hTV hz₀), hw _ hz₀] at h2
    exact hβ0 (by linear_combination -h2)
  · have h2 : u '' V ∈ 𝓝 (0 : ℂ) :=
      (hopen V subset_rfl hV).mem_nhds ⟨z₀, hz₀, hu0⟩
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 h2
    obtain ⟨m, k, hk, hmk⟩ := exists_close_multiple hre hβ0 hδ
    obtain ⟨z, hz, hzu⟩ := hball (mem_ball_zero_iff.2 hmk)
    exact limit_omits hV hVc hT hTV hexp hz₀ hd hlu hβ0 hβ hk z hz hzu

end Cr.Per
end

/-! ### There are no periodic components -/

section

open Set Metric Filter Topology Complex

namespace Cr.Per

/-- Iterates of `Q l` map a component of the interior of `K l` into the component of the
image point. -/
private theorem mapsTo_comp {l : ℂ} (hl : ‖l‖ = 1) {x : ℂ} (hx : x ∈ interior (K l)) (n : ℕ) :
    (Q l)^[n] x ∈ interior (K l) ∧
      MapsTo (Q l)^[n] (Cr.Comp l x) (Cr.Comp l ((Q l)^[n] x)) := by
  induction n with
  | zero => exact ⟨hx, mapsTo_id _⟩
  | succ n ih =>
    have h1 : MapsTo (Q l)^[n + 1]
        (Cr.Comp l x) (Cr.Comp l ((Q l)^[n + 1] x)) := by
      intro z hz
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
        ← Cr.CompPart.image_comp hl ih.1]
      exact mem_image_of_mem _ (ih.2 hz)
    exact ⟨connectedComponentIn_subset _ _ (h1 (mem_connectedComponentIn hx)), h1⟩

/-- The interior of `K l` contains no periodic point. -/
private theorem no_fixed {l : ℂ} (hl : ‖l‖ = 1) (h0 : (0 : ℂ) ∉ interior (K l)) {m : ℕ} (hm : 0 < m)
    {z : ℂ} (hz : z ∈ interior (K l)) : (Q l)^[m] z ≠ z := by
  intro hfix
  have hrep := Cr.Att.repelling_of_ne_zero hl hm hfix fun h => h0 (h ▸ hz)
  obtain ⟨r, hr, hD⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (isOpen_interior.mem_nhds hz)
  have hb : ∀ n : ℕ, ‖deriv (Q l)^[m] z‖ ^ n ≤ 2 / r := fun n => by
    have h1 := (HasDerivAt.iterate z (differentiable_iter l m z).hasDerivAt hfix n).deriv
    rw [← norm_pow, ← h1, ← Function.iterate_mul]
    refine Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr
      (differentiable_iter l _).diffContOnCl fun w hw => ?_
    exact (mem_K_iff hl.le).1 (interior_subset (hD (sphere_subset_closedBall hw))) _
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (2 / r) hrep
  exact absurd hn (not_lt.2 (hb n))

/-- An open subset of the closure of a component of the interior of `K l` lies in the
component. -/
private theorem comp_regular {l : ℂ} (hl : ‖l‖ = 1) (x : ℂ) {U : Set ℂ} (hU : IsOpen U)
    (hUV : U ⊆ closure (Cr.Comp l x)) : U ⊆ Cr.Comp l x := by
  intro y hy
  have hK : closure (Cr.Comp l x) ⊆ K l :=
    closure_minimal ((connectedComponentIn_subset _ _).trans interior_subset) (isClosed_K hl.le)
  have hyK : y ∈ interior (K l) := interior_maximal (hUV.trans hK) hU hy
  have hyc : y ∈ Cr.Comp l y := mem_connectedComponentIn hyK
  obtain ⟨w, hwy, hwx⟩ := mem_closure_iff.1 (hUV hy) _ isOpen_interior.connectedComponentIn hyc
  rw [Cr.Comp, connectedComponentIn_eq hwx, ← connectedComponentIn_eq hwy]
  exact hyc

/-- C3: no periodic component. -/
private theorem no_periodic {l : ℂ} (hl : ‖l‖ = 1) (hirr : ∀ q : ℕ, 0 < q → l ^ q ≠ 1)
    (hlin : ¬ Lin l)
    {x : ℂ} (hx : x ∈ interior (K l)) {p : ℕ} (hp : 0 < p)
    (hper : connectedComponentIn (interior (K l)) ((Q l)^[p] x) =
      connectedComponentIn (interior (K l)) x) : False := by
  have h0 := Cr.Zero.zero_notMem_interior hl hirr hlin
  have hVK : Cr.Comp l x ⊆ interior (K l) := connectedComponentIn_subset _ _
  have hV : IsOpen (Cr.Comp l x) := isOpen_interior.connectedComponentIn
  have hVc : IsPreconnected (Cr.Comp l x) := isPreconnected_connectedComponentIn
  have hne : (Cr.Comp l x).Nonempty := ⟨x, mem_connectedComponentIn hx⟩
  have hT := differentiable_iter l p
  have hTV : MapsTo (Q l)^[p] (Cr.Comp l x) (Cr.Comp l x) := by
    have h1 := (mapsTo_comp hl hx p).2
    rwa [Cr.Comp, Cr.Comp, hper] at h1
  have hfix : ∀ m, 0 < m → ∀ z ∈ Cr.Comp l x, ((Q l)^[p])^[m] z ≠ z := fun m hm z hz => by
    rw [← Function.iterate_mul]
    exact no_fixed hl h0 (Nat.mul_pos hp hm) (hVK hz)
  have hlim : ∀ z ∈ Cr.Comp l x, Tendsto (fun n => ((Q l)^[p])^[n] z) atTop (𝓝 0) :=
    fun z hz => tendsto_zero hV hVc hT hTV
      (fun n z hz => by
        rw [← Function.iterate_mul]
        exact (mem_K_iff hl.le).1 (interior_subset (hVK hz)) _)
      hfix (fun f hf => Cr.CompPart.exists_primitive_comp hl x hf)
      (fun U hU hUV => comp_regular hl x hU hUV)
      (fun w hw hw0 => Cr.Att.repelling_of_ne_zero hl hp hw hw0) hz
  obtain ⟨ℓ, hℓ, hexp⟩ := Cr.CompPart.exists_log_comp hl x (f := fun z => z) differentiableOn_id
    fun z hz h => h0 (h ▸ hVK hz)
  have hd : deriv (Q l)^[p] 0 = l ^ p := by
    have h1 := hasDerivAt_Q l 0
    rw [mul_zero, zero_add] at h1
    exact (HasDerivAt.iterate 0 h1 (Q_zero l) p).deriv
  exact snail hV hVc hne hT hTV hℓ hexp (iter_zero l p) hlim
    (by rw [hd, norm_pow, hl, one_pow]) (by rw [hd]; exact hirr p hp)

end Cr.Per
end

/-! ### Growth of univalent maps -/

section

open Set Metric Filter Topology Complex

namespace Cr.Grow

/-- Rescaled Koebe quarter theorem: the image of a ball contains a ball. -/
private theorem ball_subset_image {F : ℂ → ℂ} {w : ℂ} {ρ : ℝ} (hρ : 0 < ρ)
    (hd : DifferentiableOn ℂ F (ball w ρ)) (hi : InjOn F (ball w ρ)) :
    ball (F w) (ρ * ‖deriv F w‖ / 4) ⊆ F '' ball w ρ := by
  have hw : w ∈ ball w ρ := mem_ball_self hρ
  have hD : deriv F w ≠ 0 := Complex.deriv_ne_zero_of_injOn isOpen_ball hd hi hw
  have hρ' : (ρ : ℂ) ≠ 0 := ofReal_ne_zero.2 hρ.ne'
  have hm : ∀ z ∈ ball (0 : ℂ) 1, w + ρ * z ∈ ball w ρ := fun z hz => by
    rw [mem_ball_zero_iff] at hz
    rw [mem_ball_iff_norm, add_sub_cancel_left, norm_mul, norm_real, Real.norm_of_nonneg hρ.le]
    nlinarith
  set k : ℂ := (ρ * deriv F w)⁻¹ with hk
  have hk0 : ρ * deriv F w ≠ 0 := mul_ne_zero hρ' hD
  have haff : ∀ z, HasDerivAt (fun z : ℂ => w + ρ * z) ρ z := fun z => by
    simpa using ((hasDerivAt_id z).const_mul (ρ : ℂ)).const_add w
  have hg : ∀ z ∈ ball (0 : ℂ) 1, HasDerivAt (fun z => k * (F (w + ρ * z) - F w))
      (k * (deriv F (w + ρ * z) * ρ)) z := fun z hz => by
    have h1 := (hd.differentiableAt (isOpen_ball.mem_nhds (hm z hz))).hasDerivAt
    exact ((h1.comp z (haff z)).sub_const _).const_mul k
  have key := MathlibExt.Analysis.Complex.KoebeQuarterWanted.koebe_quarter
    (fun z => k * (F (w + ρ * z) - F w))
    (fun z hz => (hg z hz).differentiableAt.differentiableWithinAt)
    (fun x hx y hy hxy => by
      have h1 := mul_left_cancel₀ (inv_ne_zero hk0) hxy
      have h2 := hi (hm x hx) (hm y hy) (sub_left_injective h1)
      exact mul_left_cancel₀ hρ' (add_left_cancel h2))
    (by simp)
    (by
      rw [(hg 0 (mem_ball_self one_pos)).deriv, mul_zero, add_zero, mul_comm (deriv F w), hk]
      exact inv_mul_cancel₀ hk0)
  intro y hy
  rw [mem_ball_iff_norm] at hy
  have h1 : k * (y - F w) ∈ ball (0 : ℂ) (1 / 4) := by
    have h3 : 0 < ρ * ‖deriv F w‖ := mul_pos hρ (norm_pos_iff.2 hD)
    rw [mem_ball_zero_iff, hk, norm_mul, norm_inv, norm_mul, norm_real,
      Real.norm_of_nonneg hρ.le, inv_mul_lt_iff₀ h3]
    linarith
  obtain ⟨z, hz, hzy⟩ := key h1
  refine ⟨w + ρ * z, hm z hz, ?_⟩
  exact sub_left_injective (mul_left_cancel₀ (inv_ne_zero hk0) hzy)

/-- The derivative of an injective map omitting `S` is controlled by the distance to `S`. -/
private theorem norm_deriv_le {F : ℂ → ℂ} {S : Set ℂ} (hS : S.Nonempty) {w : ℂ} {ρ : ℝ} (hρ : 0 < ρ)
    (hd : DifferentiableOn ℂ F (ball w ρ)) (hi : InjOn F (ball w ρ))
    (hm : MapsTo F (ball w ρ) Sᶜ) : ‖deriv F w‖ ≤ 4 / ρ * infDist (F w) S := by
  have h1 : ρ * ‖deriv F w‖ / 4 ≤ infDist (F w) S := by
    refine (le_infDist hS).2 fun y hy => ?_
    by_contra h
    obtain ⟨z, hz, rfl⟩ := ball_subset_image hρ hd hi
      (show y ∈ ball (F w) _ by rw [mem_ball, dist_comm]; exact not_le.1 h)
    exact hm hz hy
  rw [div_mul_eq_mul_div, le_div_iff₀ hρ]
  linarith

/-- Koebe growth: moving along a segment changes an injective map omitting `S` by a multiple of
the distance to `S`. -/
private theorem growth {F : ℂ → ℂ} {S : Set ℂ} (hS : S.Nonempty) (_hSc : IsClosed S) {w₀ w₁ : ℂ}
    {ρ : ℝ}
    (hρ : 0 < ρ) (hF : ∀ w ∈ segment ℝ w₀ w₁, DifferentiableOn ℂ F (ball w ρ) ∧
      InjOn F (ball w ρ) ∧ MapsTo F (ball w ρ) Sᶜ) :
    ‖F w₁ - F w₀‖ ≤ (Real.exp (4 * ‖w₁ - w₀‖ / ρ) - 1) * infDist (F w₀) S := by
  rcases eq_or_ne w₁ w₀ with rfl | hne
  · simp
  have hL : 0 < ‖w₁ - w₀‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
  set D := infDist (F w₀) S with hD
  set k : ℝ := 4 * ‖w₁ - w₀‖ / ρ with hk
  have hk0 : 0 < k := by positivity
  have hseg : ∀ t ∈ Icc (0 : ℝ) 1, w₀ + t * (w₁ - w₀) ∈ segment ℝ w₀ w₁ := fun t ht => by
    rw [segment_eq_image']
    exact ⟨t, ht, by simp⟩
  have haff : ∀ t : ℝ, HasDerivAt (fun t : ℝ => w₀ + t * (w₁ - w₀)) (w₁ - w₀) t := fun t => by
    simpa using ((hasDerivAt_id t).ofReal_comp.mul_const (w₁ - w₀)).const_add w₀
  have hder : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt (fun t : ℝ => F (w₀ + t * (w₁ - w₀)) - F w₀)
      (deriv F (w₀ + t * (w₁ - w₀)) * (w₁ - w₀)) t := fun t ht => by
    have h1 := ((hF _ (hseg t ht)).1.differentiableAt
      (isOpen_ball.mem_nhds (mem_ball_self hρ))).hasDerivAt
    exact (h1.comp_of_eq t (haff t) rfl).sub_const _
  have hbound : ∀ t ∈ Ico (0 : ℝ) 1, ‖deriv F (w₀ + t * (w₁ - w₀)) * (w₁ - w₀)‖ ≤
      k * ‖F (w₀ + t * (w₁ - w₀)) - F w₀‖ + k * D := fun t ht => by
    obtain ⟨h1, h2, h3⟩ := hF _ (hseg t (Ico_subset_Icc_self ht))
    have h4 := norm_deriv_le hS hρ h1 h2 h3
    have h5 : infDist (F (w₀ + t * (w₁ - w₀))) S ≤ D + ‖F (w₀ + t * (w₁ - w₀)) - F w₀‖ := by
      rw [← dist_eq_norm]
      exact infDist_le_infDist_add_dist
    rw [norm_mul]
    calc _ ≤ 4 / ρ * (D + ‖F (w₀ + t * (w₁ - w₀)) - F w₀‖) * ‖w₁ - w₀‖ := by
          gcongr
          exact h4.trans (by gcongr)
      _ = _ := by rw [hk]; ring
  have h := norm_le_gronwallBound_of_norm_deriv_right_le (δ := 0)
    (fun t ht => (hder t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hder t (Ico_subset_Icc_self ht)).hasDerivWithinAt) (by simp) hbound 1
    (right_mem_Icc.2 zero_le_one)
  rw [gronwallBound_of_K_ne_0 hk0.ne'] at h
  have h6 : k * D / k = D := by field_simp
  simp only [ofReal_one, one_mul, add_sub_cancel, zero_mul, zero_add, sub_zero, mul_one, h6] at h
  linarith

end Cr.Grow
end

/-! ### The Böttcher map: construction -/

section

open Set Metric Filter Topology Complex

namespace Cr.BottPart

/-- The square root `exp (log x / 2)`. -/
private noncomputable def csq (x : ℂ) : ℂ := exp (log x / 2)

/-- Facts about the square root near `1`. -/
private theorem csq_spec {x : ℂ} (hx : ‖x - 1‖ ≤ 33 / 64) :
    x ∈ slitPlane ∧ csq x ^ 2 = x ∧ 2 / 3 ≤ (csq x).re := by
  have h1 : 31 / 64 ≤ x.re := by
    have h2 := (abs_le.1 ((abs_re_le_norm (x - 1)).trans hx)).1
    rw [sub_re, one_re] at h2
    linarith
  have hs : x ∈ slitPlane := .inl (by linarith)
  have h0 : x ≠ 0 := slitPlane_ne_zero hs
  have h2 : csq x ^ 2 = x := by
    rw [csq, ← exp_nat_mul]
    rw [show ((2 : ℕ) : ℂ) * (log x / 2) = log x by push_cast; ring, exp_log h0]
  refine ⟨hs, h2, ?_⟩
  have h3 : 0 < (csq x).re := by
    have h5 : (log x / 2).im = arg x / 2 := by rw [div_ofNat_im, log_im]
    rw [csq, exp_re, h5]
    have h6 := neg_pi_lt_arg x
    have h7 := arg_le_pi x
    have h8 : |arg x| < Real.pi / 2 := abs_arg_lt_pi_div_two_iff.2 (.inl (by linarith))
    rw [abs_lt] at h8
    exact mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩)
  have h4 : x.re = (csq x).re ^ 2 - (csq x).im ^ 2 := by
    conv_lhs => rw [← h2]
    rw [sq, mul_re]; ring
  nlinarith [sq_nonneg (csq x).im]

/-- Two square roots with large real parts are closer than their squares. -/
private theorem norm_sub_le_of_sq {x y a b : ℂ} (hx : x ^ 2 = a) (hy : y ^ 2 = b) {k : ℝ}
    (hk : 0 < k)
    (hr : k ≤ x.re + y.re) : ‖x - y‖ ≤ ‖a - b‖ / k := by
  rw [le_div_iff₀ hk, ← hx, ← hy, show x ^ 2 - y ^ 2 = (x - y) * (x + y) by ring, norm_mul]
  gcongr
  calc k ≤ (x + y).re := by rw [add_re]; exact hr
    _ ≤ _ := re_le_norm _

/-- Successive approximations of the Böttcher parametrisation. -/
private noncomputable def W (l : ℂ) : ℕ → ℂ → ℂ
  | 0, _ => 1
  | n + 1, u => -l / 2 * u + csq (W l n (u ^ 2) - -l ^ 2 / 4 * u ^ 2)

variable {l : ℂ}

/-- Squaring maps a ball of radius at most `1` about `0` into itself. -/
private theorem sq_mem_ball {u : ℂ} {r : ℝ} (hr : r ≤ 1) (hu : u ∈ ball (0 : ℂ) r) :
    u ^ 2 ∈ ball (0 : ℂ) r := by
  rw [mem_ball_zero_iff] at *
  rw [norm_pow]
  nlinarith [norm_nonneg u]

/-- The argument of the square root is close to `1`. -/
private theorem arg_near (hl : ‖l‖ = 1) {u y : ℂ} (hu : u ∈ ball (0 : ℂ) (1 / 4))
    (hy : ‖y - 1‖ ≤ 1 / 2) :
    ‖y - -l ^ 2 / 4 * u ^ 2 - 1‖ ≤ 33 / 64 := by
  rw [mem_ball_zero_iff] at hu
  have h1 : ‖-l ^ 2 / 4 * u ^ 2‖ ≤ 1 / 64 := by
    rw [norm_mul, norm_div, norm_neg, norm_pow, norm_pow, hl]
    norm_num
    nlinarith [norm_nonneg u]
  calc _ = ‖(y - 1) - -l ^ 2 / 4 * u ^ 2‖ := by congr 1; ring
    _ ≤ _ := norm_sub_le _ _
    _ ≤ 33 / 64 := by linarith

/-- The approximations stay within `1 / 2` of `1` near `0`. -/
private theorem W_near (hl : ‖l‖ = 1) (n : ℕ) : ∀ u ∈ ball (0 : ℂ)
    (1 / 4), ‖W l n u - 1‖ ≤ 1 / 2 := by
  induction n with
  | zero => intro u _; simp [W]
  | succ n ih =>
    intro u hu
    have h1 := arg_near hl hu (ih _ (sq_mem_ball (by norm_num) hu))
    obtain ⟨-, h2, h3⟩ := csq_spec h1
    have h4 := norm_sub_le_of_sq h2 (one_pow 2) (k := 5 / 3) (by norm_num)
      (by rw [one_re]; linarith)
    have h5 : ‖-l / 2 * u‖ ≤ 1 / 8 := by
      rw [mem_ball_zero_iff] at hu
      rw [norm_mul, norm_div, norm_neg, hl]
      norm_num
      linarith
    calc ‖W l (n + 1) u - 1‖
        = ‖-l / 2 * u + (csq (W l n (u ^ 2) - -l ^ 2 / 4 * u ^ 2) - 1)‖ := by rw [W]; congr 1; ring
      _ ≤ _ := norm_add_le _ _
      _ ≤ 1 / 8 + 33 / 64 / (5 / 3) := add_le_add h5 (h4.trans (by gcongr))
      _ ≤ 1 / 2 := by norm_num

/-- The recursion for the approximations, without the square root. -/
private theorem W_sq (hl : ‖l‖ = 1) (n : ℕ) {u : ℂ} (hu : u ∈ ball (0 : ℂ) (1 / 4)) :
    (W l (n + 1) u - -l / 2 * u) ^ 2 = W l n (u ^ 2) - -l ^ 2 / 4 * u ^ 2 := by
  have h1 := arg_near hl hu (W_near hl n _ (sq_mem_ball (by norm_num) hu))
  rw [W, add_sub_cancel_left]
  exact (csq_spec h1).2.1

/-- Successive approximations differ by a geometrically small amount. -/
private theorem W_step (hl : ‖l‖ = 1) (n : ℕ) :
    ∀ u ∈ ball (0 : ℂ) (1 / 4), ‖W l (n + 1) u - W l n u‖ ≤ 1 / 2 * (3 / 4) ^ n := by
  induction n with
  | zero => intro u hu; simpa [W] using W_near hl 1 u hu
  | succ n ih =>
    intro u hu
    have hu2 := sq_mem_ball (by norm_num) hu
    have h1 := csq_spec (arg_near hl hu (W_near hl n _ hu2))
    have h2 := csq_spec (arg_near hl hu (W_near hl (n + 1) _ hu2))
    have h3 := norm_sub_le_of_sq h2.2.1 h1.2.1 (k := 4 / 3) (by norm_num)
      (by linarith [h1.2.2, h2.2.2])
    rw [sub_sub_sub_cancel_right] at h3
    calc _ = ‖csq (W l (n + 1) (u ^ 2) - -l ^ 2 / 4 * u ^ 2) -
          csq (W l n (u ^ 2) - -l ^ 2 / 4 * u ^ 2)‖ := by
          rw [W, W.eq_2 l u n, add_sub_add_left_eq_sub]
      _ ≤ _ := h3
      _ ≤ _ := by rw [pow_succ (3 / 4 : ℝ)]; linarith [ih _ hu2]

/-- The approximations are holomorphic near `0`. -/
private theorem W_diff (hl : ‖l‖ = 1) (n : ℕ) : DifferentiableOn ℂ (W l n)
    (ball (0 : ℂ) (1 / 4)) := by
  induction n with
  | zero => exact differentiableOn_const _
  | succ n ih =>
    have h1 : DifferentiableOn ℂ (fun u : ℂ => W l n (u ^ 2) - -l ^ 2 / 4 * u ^ 2)
        (ball (0 : ℂ) (1 / 4)) :=
      (ih.comp (differentiable_pow 2).differentiableOn fun u hu =>
        sq_mem_ball (by norm_num) hu).sub (by fun_prop)
    have h2 := h1.clog fun u hu =>
      (csq_spec (arg_near hl hu (W_near hl n _ (sq_mem_ball (by norm_num) hu)))).1
    exact (show DifferentiableOn ℂ (fun u : ℂ => -l / 2 * u) _ by fun_prop).add
      (h2.div_const 2).cexp

/-- The conjugacy equation on `ball 0 r`, in the coordinate `u = 1 / w`. -/
private structure Good (l : ℂ) (r : ℝ) (ω : ℂ → ℂ) : Prop where
  diff : DifferentiableOn ℂ ω (ball 0 r)
  zero : ω 0 = 1
  eqn : ∀ u ∈ ball (0 : ℂ) r, (ω u - -l / 2 * u) ^ 2 = ω (u ^ 2) - -l ^ 2 / 4 * u ^ 2

/-- A point is an accumulation point of each of its neighbourhoods. -/
private theorem accPt_of_mem_nhds {x : ℂ} {S : Set ℂ} (h : S ∈ 𝓝 x) : AccPt x (𝓟 S) := by
  rw [AccPt, inf_eq_left.2 (le_principal_iff.2 (nhdsWithin_le_nhds h))]
  infer_instance

/-- Local solution. -/
private theorem exists_good_local (hl : ‖l‖ = 1) : ∃ ω, Good l (1 / 4) ω := by
  have hb : ∀ n, ∀ u ∈ ball (0 : ℂ) (1 / 4), ‖W l n u‖ ≤ 3 / 2 := fun n u hu => by
    have h1 := W_near hl n u hu
    have h2 := norm_add_le (W l n u - 1) 1
    rw [sub_add_cancel, norm_one] at h2
    linarith
  have hlim : ∀ u ∈ ball (0 : ℂ) (1 / 4), ∃ y, Tendsto (fun n => W l n u) atTop (𝓝 y) :=
    fun u hu => cauchySeq_tendsto_of_complete
      (cauchySeq_of_le_geometric (3 / 4) (1 / 2) (by norm_num) fun n => by
        rw [dist_eq_norm, norm_sub_rev]; exact W_step hl n u hu)
  choose! g hg using hlim
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) (1 / 4) := mem_ball_self (by norm_num)
  obtain ⟨f, hf, hfg, -⟩ := MathlibExt.Analysis.Complex.NormalFamilies.vitali isOpen_ball
    (convex_ball (0 : ℂ) (1 / 4)).isPreconnected (W l) (W_diff hl)
    (MathlibExt.Analysis.Complex.NormalFamilies.isLocallyUniformlyBoundedOn_of_forall_norm_le
      isOpen_ball (by norm_num) hb) subset_rfl
    ⟨0, h0, accPt_of_mem_nhds (isOpen_ball.mem_nhds h0)⟩ g hg
  have hft : ∀ u ∈ ball (0 : ℂ) (1 / 4), Tendsto (fun n => W l n u) atTop (𝓝 (f u)) :=
    fun u hu => by rw [hfg u hu]; exact hg u hu
  have hW0 : ∀ n, W l n 0 = 1 := fun n => by
    induction n with
    | zero => rfl
    | succ n ih => simp [W, ih, csq]
  refine ⟨f, hf, ?_, fun u hu => ?_⟩
  · refine tendsto_nhds_unique (hft 0 h0) ?_
    simp only [hW0]
    exact tendsto_const_nhds
  · have h1 := ((hft u hu).comp (tendsto_add_atTop_nat 1)).sub_const (-l / 2 * u) |>.pow 2
    have h2 := (hft _ (sq_mem_ball (by norm_num) hu)).sub_const (-l ^ 2 / 4 * u ^ 2)
    refine tendsto_nhds_unique h1 (h2.congr fun n => ?_)
    exact (W_sq hl n hu).symm

end Cr.BottPart
end

/-! ### The Böttcher map: convergence -/

section

open Set Metric Filter Topology Complex

namespace Cr.BottPart

variable {l : ℂ} {r : ℝ} {ω : ℂ → ℂ}

/-- The conjugacy equation only depends on the values on the ball. -/
private theorem Good.congr (hg : Good l r ω) (hr0 : 0 < r) (hr : r ≤ 1) {T : ℂ → ℂ}
    (h : EqOn T ω (ball 0 r)) : Good l r T where
  diff := hg.diff.congr h
  zero := by rw [h (mem_ball_self hr0), hg.zero]
  eqn u hu := by rw [h hu, h (sq_mem_ball hr hu), hg.eqn u hu]

/-- The map `u ↦ ω u / u` conjugates squaring to the polynomial. -/
private theorem Good.conj (hg : Good l r ω) {u : ℂ} (hu : u ∈ ball (0 : ℂ) r) (h0 : u ≠ 0) :
    Q l (ω u / u) = ω (u ^ 2) / u ^ 2 := by
  have h1 := hg.eqn u hu
  rw [Q_eq_sq]
  field_simp
  linear_combination 16 * h1

/-- Iterated squares stay in a ball of radius at most `1` about `0`. -/
private theorem pow_mem_ball (hr : r ≤ 1) {u : ℂ} (hu : u ∈ ball (0 : ℂ) r) (n : ℕ) :
    u ^ 2 ^ n ∈ ball (0 : ℂ) r := by
  induction n with
  | zero => simpa using hu
  | succ n ih => rw [pow_succ, pow_mul]; exact sq_mem_ball hr ih

/-- The map `u ↦ ω u / u` conjugates iterated squaring to the iterates of the polynomial. -/
private theorem Good.conj_iter (hg : Good l r ω) (hr : r ≤ 1) {u : ℂ} (hu : u ∈ ball (0 : ℂ) r)
    (h0 : u ≠ 0) (n : ℕ) : (Q l)^[n] (ω u / u) = ω (u ^ 2 ^ n) / u ^ 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, hg.conj (pow_mem_ball hr hu n) (pow_ne_zero _ h0),
      ← pow_mul, ← pow_succ]

/-- Iterated squares tend to `0`. -/
private theorem tendsto_sq_iter {u : ℂ} (hu : ‖u‖ < 1) : Tendsto (fun n : ℕ => u ^ 2 ^ n) atTop
    (𝓝 0) :=
  (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hu).comp
    (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)

/-- A solution of the conjugacy equation is continuous at `0`. -/
private theorem Good.continuousAt_zero (hg : Good l r ω) (hr0 : 0 < r) : ContinuousAt ω 0 :=
  (hg.diff.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self hr0))).continuousAt

/-- Values of the parametrisation are outside the filled Julia set. -/
private theorem Good.notMem (hg : Good l r ω) (hl : ‖l‖ = 1) (hr : r ≤ 1) {u : ℂ}
    (hu : u ∈ ball (0 : ℂ) r) (h0 : u ≠ 0) : ω u / u ∉ K l := by
  intro hK
  have hu1 : ‖u‖ < 1 := (mem_ball_zero_iff.1 hu).trans_le hr
  have hr0 : 0 < r := pos_of_mem_ball hu
  have h1 : ∀ᶠ x in 𝓝 (0 : ℂ), 1 / 2 < ‖ω x‖ := by
    refine (hg.continuousAt_zero hr0).norm.eventually (lt_mem_nhds ?_)
    simp only [hg.zero, norm_one]; norm_num
  have h2 : ∀ᶠ x in 𝓝 (0 : ℂ), ‖x‖ < 1 / 4 := by
    filter_upwards [ball_mem_nhds (0 : ℂ) (show (0 : ℝ) < 1 / 4 by norm_num)] with x hx
    exact mem_ball_zero_iff.1 hx
  obtain ⟨n, hn1, hn2⟩ := ((tendsto_sq_iter hu1).eventually (h1.and h2)).exists
  have h3 := (mem_K_iff hl.le).1 hK n
  rw [hg.conj_iter hr hu h0, norm_div, div_le_iff₀ (norm_pos_iff.2 (pow_ne_zero _ h0))] at h3
  linarith

/-- The critical value lies in the filled Julia set when the critical point does. -/
private theorem v_mem (hc : -l / 2 ∈ K l) : -l ^ 2 / 4 ∈ K l := by
  have h : Q l (-l / 2) = -l ^ 2 / 4 := by unfold Q; ring
  rw [← h]
  exact Q_mem_K_iff.2 hc

/-- The parametrisation avoids the critical value. -/
private theorem Good.ne (hg : Good l r ω) (hl : ‖l‖ = 1) (hc : -l / 2 ∈ K l) (hr : r ≤ 1) {u : ℂ}
    (hu : u ∈ ball (0 : ℂ) r) : ω u - -l ^ 2 / 4 * u ≠ 0 := by
  rcases eq_or_ne u 0 with rfl | h0
  · simp [hg.zero]
  · intro h
    refine hg.notMem hl hr hu h0 ?_
    rw [sub_eq_zero.1 h, mul_div_cancel_right₀ _ h0]
    exact v_mem hc

/-- Squaring maps the ball of radius `√r` into the ball of radius `r`. -/
private theorem sq_mem_ball_sqrt {u : ℂ} (hu : u ∈ ball (0 : ℂ) √r) :
    u ^ 2 ∈ ball (0 : ℂ) r := by
  rw [mem_ball_zero_iff] at *
  rw [norm_pow]
  exact (Real.lt_sqrt (norm_nonneg _)).1 hu

/-- One extension step. -/
private theorem Good.extend (hg : Good l r ω) (hl : ‖l‖ = 1) (hc : -l / 2 ∈ K l) (hr0 : 0 < r)
    (hr : r < 1) : ∃ ω', Good l √r ω' ∧ EqOn ω' ω (ball 0 r) := by
  have hrs : r ≤ √r := Real.le_sqrt_of_sq_le (by nlinarith)
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) √r := mem_ball_self (Real.sqrt_pos.2 hr0)
  have hgd : DifferentiableOn ℂ (fun u : ℂ => ω (u ^ 2) - -l ^ 2 / 4 * u ^ 2) (ball 0 √r) :=
    (hg.diff.comp (differentiable_pow 2).differentiableOn
      fun u hu => sq_mem_ball_sqrt hu).sub (by fun_prop)
  obtain ⟨L, hL, hL0, hLe⟩ := MathlibExt.Analysis.Complex.exists_log_of_ne_zero_on_ball 0 √r _ hgd
    (fun u hu => hg.ne hl hc hr.le (sq_mem_ball_sqrt hu)) 0 (by simp [hg.zero]) h0
  have hs : ∀ u ∈ ball (0 : ℂ) √r, exp (L u / 2) ^ 2 = ω (u ^ 2) - -l ^ 2 / 4 * u ^ 2 :=
    fun u hu => by
      rw [← hLe u hu, ← exp_nat_mul]
      congr 1; push_cast; ring
  have hsd : DifferentiableOn ℂ (fun u => exp (L u / 2)) (ball 0 √r) := (hL.div_const 2).cexp
  have heq : EqOn (fun u => ω u - -l / 2 * u) (fun u => exp (L u / 2)) (ball 0 r) := by
    refine (convex_ball (0 : ℂ) r).isPreconnected.eq_of_sq_eq
      (hg.diff.continuousOn.sub (by fun_prop)) (hsd.continuousOn.mono (ball_subset_ball hrs))
      (fun u hu => ?_) (fun _ => exp_ne_zero _) (mem_ball_self hr0) (by simp [hg.zero, hL0])
    exact (hg.eqn u hu).trans (hs u (ball_subset_ball hrs hu)).symm
  have hE : EqOn (fun u => -l / 2 * u + exp (L u / 2)) ω (ball 0 r) := fun u hu => by
    have h1 := heq hu
    simp only at h1 ⊢
    rw [← h1]; ring
  refine ⟨_, ⟨(show DifferentiableOn ℂ (fun u : ℂ => -l / 2 * u) _ by fun_prop).add hsd,
    by simp [hL0], fun u hu => ?_⟩, hE⟩
  have h1 := hE (sq_mem_ball_sqrt hu)
  simp only at h1
  simp only [Pi.add_apply]
  rw [h1, ← hs u hu]
  ring

/-- The Taylor series at `0` of a function, summed. -/
private noncomputable def tay (f : ℂ → ℂ) (u : ℂ) : ℂ :=
  ∑' n : ℕ, (n.factorial : ℂ)⁻¹ * iteratedDeriv n f 0 * (u - 0) ^ n

/-- The Taylor series at `0` represents every holomorphic extension of the germ. -/
private theorem tay_eq {f g : ℂ → ℂ} (hg : DifferentiableOn ℂ g (ball 0 r)) (h : g =ᶠ[𝓝 0] f) :
    EqOn (tay f) g (ball 0 r) := fun u hu => by
  rw [← Complex.taylorSeries_eq_on_ball' hu hg, tay]
  congr 1
  funext n
  rw [h.iteratedDeriv_eq]

/-- Radii of the successive extensions. -/
private noncomputable def rad (n : ℕ) : ℝ := (1 / 4 : ℝ) ^ ((1 / 2 : ℝ) ^ n)

/-- The radii are positive. -/
private theorem rad_pos (n : ℕ) : 0 < rad n := Real.rpow_pos_of_pos (by norm_num) _

/-- The radii are less than `1`. -/
private theorem rad_lt (n : ℕ) : rad n < 1 := Real.rpow_lt_one (by norm_num) (by norm_num)
    (by positivity)

/-- Each radius is the square root of the previous one. -/
private theorem rad_succ (n : ℕ) : rad (n + 1) = √(rad n) := by
  rw [Real.sqrt_eq_rpow, rad, rad, ← Real.rpow_mul (by norm_num), pow_succ]

/-- The radii tend to `1`. -/
private theorem tendsto_rad : Tendsto rad atTop (𝓝 1) := by
  have h1 : Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have h2 := ((Real.continuous_const_rpow (a := (1 / 4 : ℝ)) (by norm_num)).tendsto 0).comp h1
  rwa [Real.rpow_zero] at h2

/-- The Böttcher parametrisation on the whole unit disc, in the coordinate `1 / w`. -/
private theorem exists_good (hl : ‖l‖ = 1) (hc : -l / 2 ∈ K l) : ∃ ω, Good l 1 ω := by
  obtain ⟨f, hf⟩ := exists_good_local hl
  have h4 : (0 : ℝ) < 1 / 4 := by norm_num
  have hT : EqOn (tay f) f (ball 0 (1 / 4)) := tay_eq hf.diff (.refl _ _)
  have key : ∀ n, Good l (rad n) (tay f) := fun n => by
    induction n with
    | zero =>
      have : rad 0 = 1 / 4 := by simp [rad]
      rw [this]
      exact hf.congr h4 (by norm_num) hT
    | succ n ih =>
      obtain ⟨ω', h1, h2⟩ := ih.extend hl hc (rad_pos n) (rad_lt n)
      rw [rad_succ]
      refine h1.congr (Real.sqrt_pos.2 (rad_pos n)) (Real.sqrt_le_one.2 (rad_lt n).le)
        (tay_eq h1.diff ?_)
      exact (h2.eventuallyEq_of_mem (ball_mem_nhds _ (rad_pos n))).trans
        (hT.eventuallyEq_of_mem (ball_mem_nhds _ h4))
  have hex : ∀ u ∈ ball (0 : ℂ) 1, ∃ n, u ∈ ball (0 : ℂ) (rad n) := fun u hu => by
    rw [mem_ball_zero_iff] at hu
    obtain ⟨n, hn⟩ := (tendsto_rad.eventually (lt_mem_nhds hu)).exists
    exact ⟨n, mem_ball_zero_iff.2 hn⟩
  refine ⟨tay f, fun u hu => ?_, (key 0).zero, fun u hu => ?_⟩
  · obtain ⟨n, hn⟩ := hex u hu
    exact ((key n).diff.differentiableAt (isOpen_ball.mem_nhds hn)).differentiableWithinAt
  · obtain ⟨n, hn⟩ := hex u hu
    exact (key n).eqn u hn

end Cr.BottPart
end

/-! ### The Böttcher map: parametrization of the complement of `K` -/

section

open Set Metric Filter Topology Complex

namespace Cr.BottPart

variable {l : ℂ} {ω : ℂ → ℂ}

/-- The parametrisation in the coordinate `w`, with `1 < ‖w‖`. -/
private noncomputable def Psi (ω : ℂ → ℂ) (w : ℂ) : ℂ := w * ω w⁻¹

/-- Inversion maps the outside of the closed unit disc into the unit disc. -/
private theorem inv_mem {w : ℂ} (hw : 1 < ‖w‖) : w⁻¹ ∈ ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff, norm_inv]
  exact inv_lt_one_of_one_lt₀ hw

/-- A number of norm more than `1` is nonzero. -/
private theorem ne_zero_of_one_lt {w : ℂ} (hw : 1 < ‖w‖) : w ≠ 0 := by
  rintro rfl
  rw [norm_zero] at hw
  linarith

/-- The square of a number of norm more than `1` has norm more than `1`. -/
private theorem one_lt_sq {w : ℂ} (hw : 1 < ‖w‖) : 1 < ‖w ^ 2‖ := by
  rw [norm_pow]; exact one_lt_pow₀ hw two_ne_zero

/-- The parametrisation in terms of `u = w⁻¹`. -/
private theorem Psi_eq (ω : ℂ → ℂ) (w : ℂ) : Psi ω w = ω w⁻¹ / w⁻¹ := by
  rw [Psi, div_inv_eq_mul, mul_comm]

/-- The parametrisation takes its values outside the filled Julia set. -/
private theorem Psi_notMem (hg : Good l 1 ω) (hl : ‖l‖ = 1) {w : ℂ} (hw : 1 < ‖w‖) :
    Psi ω w ∉ K l := by
  rw [Psi_eq]
  exact hg.notMem hl le_rfl (inv_mem hw) (inv_ne_zero (ne_zero_of_one_lt hw))

/-- The parametrisation conjugates squaring to the polynomial. -/
private theorem Psi_conj (hg : Good l 1 ω) {w : ℂ} (hw : 1 < ‖w‖) : Q l (Psi ω w) = Psi ω
    (w ^ 2) := by
  rw [Psi_eq, Psi_eq, hg.conj (inv_mem hw) (inv_ne_zero (ne_zero_of_one_lt hw)), inv_pow]

/-- The parametrisation at `-u`. -/
private theorem Good.neg (hg : Good l 1 ω) (hl : ‖l‖ = 1) (hc : -l / 2 ∈ K l) {u : ℂ}
    (hu : u ∈ ball (0 : ℂ) 1) : ω (-u) = ω u + l * u := by
  have hm : ∀ u ∈ ball (0 : ℂ) 1, -u ∈ ball (0 : ℂ) 1 := fun u hu => by simpa using hu
  have h1 : EqOn (fun u => ω (-u) - -l / 2 * -u) (fun u => ω u - -l / 2 * u) (ball 0 1) := by
    refine (convex_ball (0 : ℂ) 1).isPreconnected.eq_of_sq_eq
      ((hg.diff.continuousOn.comp continuousOn_neg hm).sub (by fun_prop))
      (hg.diff.continuousOn.sub (by fun_prop)) (fun u hu => ?_) (fun {u} hu h => ?_)
      (mem_ball_self one_pos) (by simp)
    · have h2 := hg.eqn _ (hm u hu)
      rw [neg_sq] at h2
      exact h2.trans (hg.eqn u hu).symm
    · have h2 := hg.eqn u hu
      rw [h] at h2
      exact hg.ne hl hc le_rfl (sq_mem_ball le_rfl hu) (by rw [← h2]; ring)
  have h2 := h1 hu
  simp only at h2
  linear_combination h2

/-- Opposite points are mapped to points with the same image under the polynomial. -/
private theorem Psi_neg (hg : Good l 1 ω) (hl : ‖l‖ = 1) (hc : -l / 2 ∈ K l) {w : ℂ}
    (hw : 1 < ‖w‖) :
    Psi ω (-w) = -l - Psi ω w := by
  have h0 := ne_zero_of_one_lt hw
  rw [Psi, Psi, inv_neg, hg.neg hl hc (inv_mem hw)]
  field_simp
  ring

/-- The parametrisation is a local homeomorphism at infinity. -/
private theorem exists_near (hg : Good l 1 ω) :
    (∃ S ∈ 𝓝 (0 : ℂ), InjOn (fun u => u / ω u) S) ∧
      ∀ T ∈ 𝓝 (0 : ℂ), (fun u => u / ω u) '' T ∈ 𝓝 (0 : ℂ) := by
  have h0 : ball (0 : ℂ) 1 ∈ 𝓝 0 := ball_mem_nhds _ one_pos
  have hs : HasStrictDerivAt ω (deriv ω 0) 0 :=
    (hg.diff.analyticAt h0).hasStrictDerivAt
  have h1 : HasStrictDerivAt (fun u => u / ω u) 1 0 := by
    have h := (hasStrictDerivAt_id (0 : ℂ)).div hs (by rw [hg.zero]; exact one_ne_zero)
    have h' : (1 * ω 0 - id 0 * deriv ω 0) / ω 0 ^ 2 = 1 := by simp [hg.zero]
    rw [h'] at h
    exact h
  have h2 := h1.hasStrictFDerivAt_equiv one_ne_zero
  refine ⟨⟨_, (h2.toOpenPartialHomeomorph _).open_source.mem_nhds
    h2.mem_toOpenPartialHomeomorph_source, (h2.toOpenPartialHomeomorph _).injOn⟩, fun T hT => ?_⟩
  have h3 := h1.map_nhds_eq one_ne_zero
  rw [zero_div] at h3
  rw [← h3]
  exact image_mem_map hT

/-- Iterated squares of a number of norm more than `1` have norm more than `1`. -/
private theorem one_lt_pow_iter {w : ℂ} (hw : 1 < ‖w‖) (n : ℕ) : 1 < ‖w ^ 2 ^ n‖ := by
  rw [norm_pow]; exact one_lt_pow₀ hw (by positivity)

/-- Backward step for injectivity. -/
private theorem Psi_descend (hg : Good l 1 ω) (hl : ‖l‖ = 1) (hc : -l / 2 ∈ K l) (n : ℕ) :
    ∀ w w' : ℂ, 1 < ‖w‖ → 1 < ‖w'‖ → Psi ω w = Psi ω w' → w ^ 2 ^ n = w' ^ 2 ^ n → w = w' := by
  induction n with
  | zero => intro w w' _ _ _ h; simpa using h
  | succ n ih =>
    intro w w' hw hw' h hp
    have h1 : w ^ 2 = w' ^ 2 := by
      refine ih _ _ (one_lt_sq hw) (one_lt_sq hw') ?_ ?_
      · rw [← Psi_conj hg hw, ← Psi_conj hg hw', h]
      · rwa [← pow_mul, ← pow_mul, ← pow_succ']
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 h1 with h2 | h2
    · exact h2
    · exfalso
      rw [h2, Psi_neg hg hl hc hw'] at h
      refine Psi_notMem hg hl hw' ?_
      have : Psi ω w' = -l / 2 := by linear_combination -h / 2
      rwa [this]

/-- The parametrisation conjugates iterated squaring to the iterates of the polynomial. -/
private theorem Psi_iter (hg : Good l 1 ω) {w : ℂ} (hw : 1 < ‖w‖) (n : ℕ) :
    (Q l)^[n] (Psi ω w) = Psi ω (w ^ 2 ^ n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, Psi_conj hg (one_lt_pow_iter hw n), ← pow_mul, ← pow_succ]

/-- The parametrisation is injective. -/
private theorem Psi_inj (hg : Good l 1 ω) (hl : ‖l‖ = 1) (hc : -l / 2 ∈ K l) {w w' : ℂ}
    (hw : 1 < ‖w‖)
    (hw' : 1 < ‖w'‖) (h : Psi ω w = Psi ω w') : w = w' := by
  obtain ⟨⟨S, hS, hinj⟩, -⟩ := exists_near hg
  have h1 := (tendsto_sq_iter (mem_ball_zero_iff.1 (inv_mem hw))).eventually hS
  have h2 := (tendsto_sq_iter (mem_ball_zero_iff.1 (inv_mem hw'))).eventually hS
  obtain ⟨n, hn1, hn2⟩ := (h1.and h2).exists
  refine Psi_descend hg hl hc n w w' hw hw' h ?_
  have h3 : Psi ω (w ^ 2 ^ n) = Psi ω (w' ^ 2 ^ n) := by
    rw [← Psi_iter hg hw, ← Psi_iter hg hw', h]
  rw [Psi_eq, Psi_eq, ← inv_inj, inv_div, inv_div, ← inv_pow, ← inv_pow] at h3
  have h4 := hinj hn1 hn2 h3
  rwa [inv_pow, inv_pow, inv_inj] at h4

/-- A point is in the image as soon as one of its iterates is. -/
private theorem Psi_lift (hg : Good l 1 ω) (hl : ‖l‖ = 1) (hc : -l / 2 ∈ K l) (n : ℕ) :
    ∀ z : ℂ, (∃ w, 1 < ‖w‖ ∧ Psi ω w = (Q l)^[n] z) → ∃ w, 1 < ‖w‖ ∧ Psi ω w = z := by
  induction n with
  | zero => intro z h; simpa using h
  | succ n ih =>
    intro z h
    obtain ⟨y, hy, hyz⟩ := ih (Q l z) (by rwa [← Function.iterate_succ_apply])
    obtain ⟨x, hx⟩ := IsAlgClosed.exists_pow_nat_eq y (n := 2) (by norm_num)
    have hx1 : 1 < ‖x‖ := by
      rw [← hx, norm_pow] at hy
      by_contra h2
      nlinarith [norm_nonneg x]
    have h2 : Q l z = Q l (Psi ω x) := by rw [Psi_conj hg hx1, hx, hyz]
    rcases Q_eq_Q_iff.1 h2 with h3 | h3
    · exact ⟨x, hx1, h3.symm⟩
    · exact ⟨-x, by rwa [norm_neg], by rw [Psi_neg hg hl hc hx1, h3]⟩

/-- The parametrisation is onto the complement of the filled Julia set. -/
private theorem Psi_surj (hg : Good l 1 ω) (hl : ‖l‖ = 1) (hc : -l / 2 ∈ K l) {z : ℂ}
    (hz : z ∉ K l) :
    ∃ w, 1 < ‖w‖ ∧ Psi ω w = z := by
  obtain ⟨-, h⟩ := exists_near hg
  obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhds_iff.1 (h _ (ball_mem_nhds (0 : ℂ) one_pos))
  have h1 : ∃ n, ε⁻¹ < ‖(Q l)^[n] z‖ := by
    by_contra h2
    push Not at h2
    exact hz ⟨_, h2⟩
  obtain ⟨n, hn⟩ := h1
  refine Psi_lift hg hl hc n z ?_
  have h0 : 0 < ‖(Q l)^[n] z‖ := (inv_pos.2 hε).trans hn
  obtain ⟨u, hu, hue⟩ := hsub (show ((Q l)^[n] z)⁻¹ ∈ ball (0 : ℂ) ε by
    rw [mem_ball_zero_iff, norm_inv]
    exact inv_lt_of_inv_lt₀ hε hn)
  have hu0 : u ≠ 0 := by
    rintro rfl
    simp only [zero_div] at hue
    exact (norm_pos_iff.1 h0) (inv_eq_zero.1 hue.symm)
  refine ⟨u⁻¹, ?_, ?_⟩
  · rw [norm_inv]
    exact (one_lt_inv₀ (norm_pos_iff.2 hu0)).2 (mem_ball_zero_iff.1 hu)
  · rw [Psi_eq, inv_inv, ← inv_inj, inv_div]
    exact hue

/-- The parametrisation is continuous. -/
private theorem Psi_continuousOn (hg : Good l 1 ω) : ContinuousOn (Psi ω) {w | 1 < ‖w‖} := by
  refine continuousOn_id.mul (hg.diff.continuousOn.comp ?_ fun w hw => inv_mem hw)
  exact continuousOn_id.inv₀ fun w hw => ne_zero_of_one_lt hw

/-- Boundedness of the parametrisation near the unit circle. -/
private theorem Psi_bound (hg : Good l 1 ω) (hl : ‖l‖ = 1) :
    ∃ B, ∀ w : ℂ, 1 < ‖w‖ → ‖w‖ ≤ 4 → ‖Psi ω w‖ ≤ B := by
  have hc : IsCompact (closedBall (0 : ℂ) 4 ∩ {w | 2 ≤ ‖w‖}) :=
    (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const continuous_norm)
  obtain ⟨B, hB⟩ := hc.exists_bound_of_continuousOn
    ((Psi_continuousOn hg).mono fun w hw => show 1 < ‖w‖ from
      lt_of_lt_of_le one_lt_two hw.2)
  have key : ∀ n : ℕ, ∀ w : ℂ, 1 < ‖w‖ → ‖w‖ ≤ 4 → 2 ≤ ‖w‖ ^ 2 ^ n → ‖Psi ω w‖ ≤ max B 3 := by
    intro n
    induction n with
    | zero =>
      intro w _ h4 h2
      rw [pow_zero, pow_one] at h2
      exact (hB w ⟨mem_closedBall_zero_iff.2 h4, h2⟩).trans (le_max_left _ _)
    | succ n ih =>
      intro w h1 h4 h2
      rcases le_or_gt 2 ‖w‖ with h3 | h3
      · exact (hB w ⟨mem_closedBall_zero_iff.2 h4, h3⟩).trans (le_max_left _ _)
      have h5 := ih (w ^ 2) (one_lt_sq h1) (by rw [norm_pow]; nlinarith)
        (by rwa [norm_pow, ← pow_mul, ← pow_succ'])
      rw [← Psi_conj hg h1] at h5
      by_contra h6
      rw [not_le] at h6
      have h7 : 3 < ‖Psi ω w‖ := (le_max_right _ _).trans_lt h6
      have h8 := norm_Q_ge hl.le (show 2 < ‖Psi ω w‖ by linarith)
      nlinarith
  refine ⟨max B 3, fun w h1 h4 => ?_⟩
  obtain ⟨n, hn⟩ := ((tendsto_pow_atTop_atTop_of_one_lt h1).comp
    (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)).eventually_ge_atTop 2 |>.exists
  exact key n w h1 h4 hn

/-- `Psi` differs from the identity by a bounded function. -/
private theorem Psi_sub_bound (hg : Good l 1 ω) (hl : ‖l‖ = 1) :
    ∃ M, ∀ w : ℂ, 1 < ‖w‖ → ‖Psi ω w - w‖ ≤ M := by
  obtain ⟨B, hB⟩ := Psi_bound hg hl
  have hd : ContinuousOn (dslope ω 0) (closedBall (0 : ℂ) (1 / 4)) := by
    have h1 : ContinuousOn (dslope ω 0) (ball (0 : ℂ) 1) :=
      (continuousOn_dslope (ball_mem_nhds _ one_pos)).2 ⟨hg.diff.continuousOn,
        hg.diff.differentiableAt (ball_mem_nhds _ one_pos)⟩
    exact h1.mono (closedBall_subset_ball (by norm_num))
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : ℂ) (1 / 4)).exists_bound_of_continuousOn hd
  refine ⟨max C (B + 4), fun w hw => ?_⟩
  have h0 := ne_zero_of_one_lt hw
  rcases le_or_gt ‖w‖ 4 with h4 | h4
  · exact ((norm_sub_le _ _).trans (add_le_add (hB w hw h4) h4)).trans (le_max_right _ _)
  · have h1 : w⁻¹ ∈ closedBall (0 : ℂ) (1 / 4) := by
      rw [mem_closedBall_zero_iff, norm_inv, one_div]
      exact inv_anti₀ (by norm_num) h4.le
    have h2 := hC _ h1
    rw [dslope_of_ne _ (inv_ne_zero h0), slope_def_field, hg.zero, sub_zero, div_inv_eq_mul] at h2
    refine le_trans (le_of_eq ?_) (h2.trans (le_max_left _ _))
    rw [Psi]; congr 1; ring

/-- The exponential maps the right half plane outside the closed unit disc. -/
private theorem one_lt_norm_exp {w : ℂ} (hw : 0 < w.re) : 1 < ‖exp w‖ := by
  rw [norm_exp]; exact Real.one_lt_exp_iff.2 hw

/-- The Böttcher parametrisation of the complement of the filled Julia set. -/
private theorem exists_bott {l : ℂ} (hl : ‖l‖ = 1) (hc : -l / 2 ∈ K l) : ∃ E, Cr.Bott l E := by
  obtain ⟨ω, hg⟩ := exists_good hl hc
  have h2 : ∀ w : ℂ, 0 < w.re → 0 < (2 * w).re := fun w hw => by simpa using hw
  refine ⟨fun w => Psi ω (exp w), fun w hw => ?_, fun w hw => Psi_notMem hg hl (one_lt_norm_exp hw),
    fun z hz => ?_, fun w w' hw hw' => ?_, fun w hw => ?_, fun w hw => ?_, ?_⟩
  · have h1 := (hg.diff.differentiableAt (isOpen_ball.mem_nhds (inv_mem (one_lt_norm_exp hw))))
    have h3 : DifferentiableAt ℂ (fun w => (exp w)⁻¹) w :=
      differentiable_exp.differentiableAt.inv (exp_ne_zero _)
    exact (differentiable_exp.differentiableAt.mul
      (h1.comp w h3)).differentiableWithinAt
  · obtain ⟨w, hw, rfl⟩ := Psi_surj hg hl hc hz
    refine ⟨log w, ?_, ?_⟩
    · rw [log_re]; exact Real.log_pos hw
    · simp only [exp_log (ne_zero_of_one_lt hw)]
  · constructor
    · intro h
      obtain ⟨n, hn⟩ := exp_eq_exp_iff_exists_int.1
        (Psi_inj hg hl hc (one_lt_norm_exp hw) (one_lt_norm_exp hw') h)
      exact ⟨n, by rw [hn]; ring⟩
    · rintro ⟨n, hn⟩
      have : exp w = exp w' := exp_eq_exp_iff_exists_int.2 ⟨n, by linear_combination hn⟩
      simp only [this]
  · rw [Psi_conj hg (one_lt_norm_exp hw), ← exp_nat_mul]
    norm_num
  · rw [exp_add, exp_pi_mul_I, mul_neg_one, Psi_neg hg hl hc (one_lt_norm_exp hw)]
  · obtain ⟨M, hM⟩ := Psi_sub_bound hg hl
    exact ⟨M, fun w hw => hM _ (one_lt_norm_exp hw)⟩

end Cr.BottPart
end

/-! ### Area and length estimates -/

section

open Set Metric Filter Topology Complex MeasureTheory
open scoped ENNReal

namespace Cr.Ray

/-- A bounded injective holomorphic function has finite Dirichlet integral. -/
private theorem area_ne_top {F : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U) (hF : DifferentiableOn ℂ F U)
    (hi : InjOn F U) {B : ℝ} (hB : ∀ z ∈ U, ‖F z‖ ≤ B) : ∫⁻ z in U, ‖deriv F z‖ₑ ^ 2 ≠ ⊤ := by
  have h := MathlibExt.Dynamics.CubicParameterJordanBoundary.lintegral_sq_enorm_deriv_le hU hF
    hU.measurableSet subset_rfl (measurableSet_closedBall (x := (0 : ℂ)) (ε := B))
    (fun z hz => mem_closedBall_zero_iff.2 (hB z hz)) (d := 1) (fun w _ => by
      rw [Nat.cast_one, encard_le_one_iff]
      rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
      exact hi ha hb (ha'.trans hb'.symm))
  refine ne_top_of_le_ne_top ?_ h
  rw [Nat.cast_one, one_mul]
  exact measure_closedBall_lt_top.ne

/-- An elementary replacement for the Cauchy-Schwarz inequality. -/
private theorem lintegral_le_add (f : ℂ → ℝ≥0∞) (hf : Measurable f) (V : Set ℂ) {δ : ℝ≥0∞}
    (h0 : δ ≠ 0)
    (ht : δ ≠ ⊤) : ∫⁻ z in V, f z ≤ δ * volume V + δ⁻¹ * ∫⁻ z in V, f z ^ 2 := by
  rw [← setLIntegral_const, ← lintegral_const_mul _ (hf.pow_const 2),
    ← lintegral_add_left measurable_const]
  refine lintegral_mono fun z => ?_
  rcases le_total (f z) δ with h | h
  · exact h.trans le_self_add
  · refine le_trans ?_ le_add_self
    calc f z = δ⁻¹ * (δ * f z) := by rw [← mul_assoc, ENNReal.inv_mul_cancel h0 ht, one_mul]
      _ ≤ δ⁻¹ * (f z ^ 2) := by rw [sq]; gcongr

/-- Tonelli in the plane, vertical slices inside. -/
private theorem tonelli (f : ℂ → ℝ≥0∞) (hf : Measurable f) {A B : Set ℝ} (hA : MeasurableSet A)
    (hB : MeasurableSet B) :
    ∫⁻ z in A ×ℂ B, f z = ∫⁻ x in A, ∫⁻ y in B, f (x + y * I) := by
  have hm : Measurable fun p : ℝ × ℝ => f (p.1 + p.2 * I) := hf.comp (by fun_prop)
  have h1 : A ×ℂ B = measurableEquivRealProd ⁻¹' (A ×ˢ B) := by
    ext z; simp [mem_reProdIm, measurableEquivRealProd_apply]
  have h2 : ∀ z : ℂ, f z = (fun p : ℝ × ℝ => f (p.1 + p.2 * I)) (measurableEquivRealProd z) :=
    fun z => by simp [measurableEquivRealProd_apply, re_add_im]
  rw [h1, setLIntegral_congr_fun ((hA.prod hB).preimage measurableEquivRealProd.measurable)
      fun z _ => h2 z,
    volume_preserving_equiv_real_prod.setLIntegral_comp_preimage (hA.prod hB) hm,
    Measure.volume_eq_prod, ← Measure.prod_restrict, lintegral_prod _ hm.aemeasurable]

/-- Tonelli in the plane, horizontal slices inside. -/
private theorem tonelli' (f : ℂ → ℝ≥0∞) (hf : Measurable f) {A B : Set ℝ} (hA : MeasurableSet A)
    (hB : MeasurableSet B) :
    ∫⁻ z in A ×ℂ B, f z = ∫⁻ y in B, ∫⁻ x in A, f (x + y * I) := by
  rw [tonelli f hf hA hB]
  refine lintegral_lintegral_swap (Measurable.aemeasurable ?_)
  exact hf.comp (by fun_prop)

/-- The displacement along a segment is at most the integral of the derivative. -/
private theorem enorm_sub_le {F : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U) (hF : DifferentiableOn ℂ F U)
    {z v : ℂ} (hv : ‖v‖ = 1) {a b : ℝ} (hab : a ≤ b) (hs : ∀ s ∈ Icc a b, z + s * v ∈ U) :
    ‖F (z + b * v) - F (z + a * v)‖ₑ ≤ ∫⁻ s in Icc a b, ‖deriv F (z + s * v)‖ₑ := by
  have haff : ∀ s : ℝ, HasDerivAt (fun s : ℝ => z + s * v) v s := fun s => by
    simpa using ((hasDerivAt_id s).ofReal_comp.mul_const v).const_add z
  have hd : ∀ s ∈ Icc a b, HasDerivAt (fun s : ℝ => F (z + s * v)) (deriv F (z + s * v) * v) s :=
    fun s hs' => ((hF.differentiableAt (hU.mem_nhds (hs s hs'))).hasDerivAt).comp s (haff s)
  have hc : ContinuousOn (fun s : ℝ => deriv F (z + s * v) * v) (Icc a b) :=
    ((hF.deriv hU).continuousOn.comp (by fun_prop) hs).mul continuousOn_const
  have hi : IntervalIntegrable (fun s : ℝ => deriv F (z + s * v) * v) volume a b :=
    (hc.mono (uIcc_of_le hab).subset).intervalIntegrable
  rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s hs' => hd s (uIcc_of_le hab ▸ hs')) hi, intervalIntegral.integral_of_le hab]
  refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
  refine (lintegral_mono fun s => ?_).trans (lintegral_mono_set Ioc_subset_Icc_self)
  rw [eNorm_mul, ← ofReal_norm v, hv, ENNReal.ofReal_one, mul_one]

/-- A continuous real function without a limit crosses, modulo `2π`, every height of some interval
at arbitrarily late times. -/
private theorem crossing {h : ℝ → ℝ} (hc : Continuous h) (hn : ¬ ∃ θ, Tendsto h atTop (𝓝 θ)) :
    ∃ a b : ℝ, a < b ∧ ∀ y ∈ Ioo a b, ∀ N : ℝ, ∃ s ≥ N, ∃ k : ℤ, h s = y + 2 * Real.pi * k := by
  have hivt : ∀ {N y : ℝ}, (∃ s ≥ N, h s ≤ y) → (∃ s ≥ N, y ≤ h s) → ∃ s ≥ N, h s = y := by
    rintro N y ⟨s, hs, hsy⟩ ⟨t, ht, hty⟩
    exact isPreconnected_Ici.intermediate_value₂ (s := Ici N) hs ht hc.continuousOn
      continuousOn_const hsy hty
  have hpi := Real.two_pi_pos
  by_cases hub : IsBoundedUnder (· ≤ ·) atTop h
  · by_cases hlb : IsBoundedUnder (· ≥ ·) atTop h
    · have h1 : ∃ a b : ℝ, a < b ∧ (∃ᶠ s in atTop, h s < a) ∧ ∃ᶠ s in atTop, b < h s := by
        by_contra h2
        exact hn (tendsto_of_no_upcrossings dense_univ
          (fun a _ b _ hab h3 => h2 ⟨a, b, hab, h3⟩) hub hlb)
      obtain ⟨a, b, hab, ha, hb⟩ := h1
      refine ⟨a, b, hab, fun y hy N => ?_⟩
      obtain ⟨s, hs, hsa⟩ := frequently_atTop.1 ha N
      obtain ⟨t, ht, htb⟩ := frequently_atTop.1 hb N
      obtain ⟨u, hu, huy⟩ := hivt ⟨s, hs, (hsa.trans hy.1).le⟩ ⟨t, ht, (hy.2.trans htb).le⟩
      exact ⟨u, hu, 0, by simpa using huy⟩
    · refine ⟨0, 1, one_pos, fun y _ N => ?_⟩
      obtain ⟨k, hk⟩ := exists_int_lt ((h N - y) / (2 * Real.pi))
      rw [lt_div_iff₀ hpi] at hk
      have h1 : ∃ s ≥ N, h s ≤ y + 2 * Real.pi * k := by
        by_contra h2
        push Not at h2
        exact hlb ⟨y + 2 * Real.pi * k, eventually_map.2
          ((eventually_ge_atTop N).mono fun s hs => (h2 s hs).le)⟩
      obtain ⟨s, hs, h3⟩ := hivt h1 ⟨N, le_rfl, by linarith⟩
      exact ⟨s, hs, k, h3⟩
  · refine ⟨0, 1, one_pos, fun y _ N => ?_⟩
    obtain ⟨k, hk⟩ := exists_int_gt ((h N - y) / (2 * Real.pi))
    rw [div_lt_iff₀ hpi] at hk
    have h1 : ∃ s ≥ N, y + 2 * Real.pi * k ≤ h s := by
      by_contra h2
      push Not at h2
      exact hub ⟨y + 2 * Real.pi * k, eventually_map.2
        ((eventually_ge_atTop N).mono fun s hs => (h2 s hs).le)⟩
    obtain ⟨s, hs, h3⟩ := hivt ⟨N, le_rfl, by linarith⟩ h1
    exact ⟨s, hs, k, h3⟩

end Cr.Ray
end

/-! ### Lifting a path to the half plane -/

section

open Set Metric Filter Topology Complex

namespace Cr.Ray

variable {l : ℂ} {E : ℂ → ℂ}

/-- The right half plane is open. -/
private theorem isOpen_H : IsOpen {w : ℂ | 0 < w.re} := isOpen_lt continuous_const continuous_re

/-- Two points have the same image exactly when they have the same exponential. -/
private theorem Bott_eq_iff_exp (hE : Bott l E) {w w' : ℂ} (hw : 0 < w.re) (hw' : 0 < w'.re) :
    E w = E w' ↔ exp w = exp w' := by
  rw [hE.eq_iff w w' hw hw', exp_eq_exp_iff_exists_int]
  refine exists_congr fun n => ⟨fun h => by linear_combination h, fun h => by rw [h]; ring⟩

/-- The parametrisation has period `2πi`. -/
private theorem Bott_periodic (hE : Bott l E) {w : ℂ} (hw : 0 < w.re) (n : ℤ) :
    E (w + 2 * Real.pi * I * n) = E w := by
  refine (hE.eq_iff _ _ ?_ hw).2 ⟨n, by ring⟩
  simpa using hw

/-- The parametrisation is injective on sets of height less than `2π`. -/
private theorem Bott_injOn (hE : Bott l E) {U : Set ℂ} (hU : ∀ w ∈ U, 0 < w.re)
    (h : ∀ z ∈ U, ∀ w ∈ U, |z.im - w.im| < 2 * Real.pi) : InjOn E U := by
  intro z hz w hw hzw
  obtain ⟨n, hn⟩ := (hE.eq_iff z w (hU z hz) (hU w hw)).1 hzw
  have h1 : z.im - w.im = 2 * Real.pi * n := by
    have h2 := congrArg im hn
    simpa using h2
  have h3 := h z hz w hw
  have h0 : n = 0 := by
    rw [h1, abs_mul, abs_of_pos Real.two_pi_pos] at h3
    have h4 : |(n : ℝ)| < 1 := by
      by_contra h5
      nlinarith [Real.two_pi_pos]
    exact Int.abs_lt_one_iff.1 (by exact_mod_cast h4)
  rw [h0] at hn
  exact sub_eq_zero.1 (by simpa using hn)

/-- Balls of radius at most `1` inside the half plane are mapped injectively. -/
private theorem Bott_injOn_ball (hE : Bott l E) {w : ℂ} {r : ℝ} (hr : r ≤ 1) (hw : r ≤ w.re) :
    ball w r ⊆ {w | 0 < w.re} ∧ InjOn E (ball w r) := by
  have h1 : ∀ z ∈ ball w r, 0 < z.re ∧ |z.im - w.im| < 1 := fun z hz => by
    rw [mem_ball_iff_norm] at hz
    have h2 := (abs_re_le_norm (z - w)).trans_lt hz
    have h3 := (abs_im_le_norm (z - w)).trans_lt hz
    rw [sub_re, abs_lt] at h2
    rw [sub_im] at h3
    exact ⟨by linarith, by linarith⟩
  refine ⟨fun z hz => (h1 z hz).1, Bott_injOn hE (fun z hz => (h1 z hz).1) fun z hz y hy => ?_⟩
  have h2 := h1 z hz
  have h3 := h1 y hy
  have h4 := abs_sub_le z.im w.im y.im
  rw [abs_sub_comm w.im] at h4
  linarith [Real.pi_gt_three]

/-- The parametrisation is open. -/
private theorem Bott_isOpen_image (hE : Bott l E) {V : Set ℂ} (hV : IsOpen V)
    (hVH : V ⊆ {w | 0 < w.re}) :
    IsOpen (E '' V) := by
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨z, hz, rfl⟩
  obtain ⟨r, hr, hrV⟩ := Metric.isOpen_iff.1 hV z hz
  have hz0 : 0 < z.re := hVH hz
  have hr' : 0 < min r (min 1 z.re) := lt_min hr (lt_min one_pos hz0)
  obtain ⟨h1, h2⟩ := Bott_injOn_ball hE (w := z) (r := min r (min 1 z.re))
    ((min_le_right _ _).trans (min_le_left _ _)) ((min_le_right _ _).trans (min_le_right _ _))
  have h3 := Complex.isOpen_image_of_injOn isOpen_ball (hE.diff.mono h1) h2
  exact mem_of_superset (h3.mem_nhds (mem_image_of_mem E (mem_ball_self hr')))
    (image_mono ((ball_subset_ball (min_le_left _ _)).trans hrV))

/-- The parametrisation is bounded on the strip of real parts at most `1`. -/
private theorem Bott_bound (hE : Bott l E) : ∃ B, 0 ≤ B ∧ ∀ w :
    ℂ, 0 < w.re → w.re ≤ 1 → ‖E w‖ ≤ B := by
  obtain ⟨M, hM⟩ := hE.growth
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 1 (by simp))
  refine ⟨M + Real.exp 1, by positivity, fun w h0 h1 => ?_⟩
  have h2 := norm_add_le (E w - exp w) (exp w)
  rw [sub_add_cancel, norm_exp] at h2
  have h3 := hM w h0
  have h4 := Real.exp_le_exp.2 h1
  linarith

/-- Points mapped close to the filled Julia set have small real part. -/
private theorem Bott_re_small (hl : ‖l‖ = 1) (hE : Bott l E) {c : ℂ} (hc : c ∈ K l) {δ : ℝ}
    (hδ : 0 < δ) :
    ∃ ε > 0, ∀ w : ℂ, 0 < w.re → ‖E w - c‖ < ε → w.re < δ := by
  obtain ⟨M, hM⟩ := hE.growth
  set C : Set ℂ := Icc δ (M + 3) ×ℂ Icc (-Real.pi) Real.pi with hC
  have hCH : ∀ w ∈ C, 0 < w.re := fun w hw => hδ.trans_le hw.1.1
  have hCc : IsCompact (E '' C) := (isCompact_Icc.reProdIm isCompact_Icc).image_of_continuousOn
    (hE.diff.continuousOn.mono hCH)
  have hcC : c ∈ (E '' C)ᶜ := by
    rintro ⟨w, hw, rfl⟩
    exact hE.notMem w (hCH w hw) hc
  obtain ⟨ε, hε, hεC⟩ := Metric.isOpen_iff.1 hCc.isClosed.isOpen_compl c hcC
  refine ⟨min ε 1, lt_min hε one_pos, fun w hw hwc => ?_⟩
  by_contra hδw
  rw [not_lt] at hδw
  have hR : w.re ≤ M + 3 := by
    by_contra h
    rw [not_le] at h
    have h1 := hM w hw
    have h2 := norm_sub_norm_le (exp w) (E w)
    rw [norm_sub_rev, norm_exp] at h2
    have h3 := Real.add_one_le_exp w.re
    have h4 : ‖c‖ ≤ 2 := mem_closedBall_zero_iff.1 (K_subset hl.le hc)
    have h5 := norm_sub_norm_le (E w) c
    have h6 := hwc.trans_le (min_le_right _ _)
    linarith
  set k : ℤ := -round (w.im / (2 * Real.pi)) with hk
  have hpi := Real.two_pi_pos
  have h1 : w + 2 * Real.pi * I * k ∈ C := by
    refine ⟨by simpa using ⟨hδw, hR⟩, ?_⟩
    have h2 : (w + 2 * Real.pi * I * k).im =
        2 * Real.pi * (w.im / (2 * Real.pi) - round (w.im / (2 * Real.pi))) := by
      have h4 : (w + 2 * Real.pi * I * k).im = w.im + 2 * Real.pi * k := by simp
      rw [h4, hk, mul_sub, mul_div_cancel₀ _ hpi.ne']
      push_cast
      ring
    have h3 := abs_le.1 (abs_sub_round (w.im / (2 * Real.pi)))
    rw [mem_preimage, h2, mem_Icc]
    constructor <;> nlinarith
  refine hεC (mem_ball_iff_norm.2 (hwc.trans_le (min_le_left _ _))) ?_
  exact ⟨_, h1, Bott_periodic hE hw k⟩

/-- The Böttcher coordinate. -/
private theorem exists_coord (hE : Bott l E) :
    ∃ Φ : ℂ → ℂ, ContinuousOn Φ (K l)ᶜ ∧ (∀ z, Φ z ≠ 0) ∧
      ∀ z ∉ K l, ∀ w, exp w = Φ z → 0 < w.re ∧ E w = z := by
  have h := hE.surj
  choose! p hp using h
  refine ⟨fun z => exp (p z), ?_, fun z => exp_ne_zero _, fun z hz w hw => ?_⟩
  · rw [_root_.continuousOn_iff']
    intro t ht
    refine ⟨E '' (exp ⁻¹' t ∩ {w | 0 < w.re}), Bott_isOpen_image hE
      ((ht.preimage continuous_exp).inter isOpen_H) inter_subset_right, ?_⟩
    ext z
    constructor
    · rintro ⟨hz, hzK⟩
      exact ⟨⟨p z, ⟨hz, (hp z hzK).1⟩, (hp z hzK).2⟩, hzK⟩
    · rintro ⟨⟨x, ⟨hx, hx0⟩, rfl⟩, hzK⟩
      refine ⟨?_, hzK⟩
      have h1 := (Bott_eq_iff_exp hE (hp _ hzK).1 hx0).1 (hp _ hzK).2
      rw [mem_preimage, h1]
      exact hx
  · have h0 : 0 < w.re := by
      have h1 := congrArg norm hw
      rw [norm_exp, norm_exp, Real.exp_eq_exp] at h1
      rw [h1]; exact (hp z hz).1
    exact ⟨h0, ((Bott_eq_iff_exp hE h0 (hp z hz).1).2 hw).trans (hp z hz).2⟩

/-- A path in the complement of the filled Julia set lifts through the parametrisation. -/
private theorem exists_lift (hE : Bott l E) {c : ℂ} {γ : ℝ → ℂ} (hγ : ContinuousOn γ (Icc 0 1))
    (hγK : ∀ t ∈ Ico (0 : ℝ) 1, γ t ∉ K l) (hγ1 : γ 1 = c) :
    ∃ g : ℝ → ℂ, Continuous g ∧ (∀ s, 0 < (g s).re) ∧ Tendsto (fun s => E (g s)) atTop (𝓝 c) := by
  obtain ⟨Φ, hΦ, hΦ0, hΦE⟩ := exists_coord hE
  set σ : ℝ → ℝ := fun s => 1 - Real.exp (-max s 0) with hσ
  have hσm : ∀ s, σ s ∈ Ico (0 : ℝ) 1 := fun s => by
    have h1 : Real.exp (-max s 0) ≤ 1 := Real.exp_le_one_iff.2 (by simp)
    have h2 := Real.exp_pos (-max s 0)
    exact ⟨by simp only [hσ]; linarith, by simp only [hσ]; linarith⟩
  have hσc : Continuous σ := by fun_prop
  have hσ1 : Tendsto σ atTop (𝓝 1) := by
    have h1 : Tendsto (fun s : ℝ => Real.exp (-max s 0)) atTop (𝓝 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero.comp
        (tendsto_atTop_mono (fun s => le_max_left s 0) tendsto_id)
    simpa using h1.const_sub 1
  have hγσ : Continuous fun s => γ (σ s) :=
    hγ.comp_continuous hσc fun s => Ico_subset_Icc_self (hσm s)
  have hΦσ : Continuous fun s => Φ (γ (σ s)) :=
    hΦ.comp_continuous hγσ fun s => hγK _ (hσm s)
  obtain ⟨g, ⟨-, hg⟩, -⟩ := isCoveringMapOn_exp.existsUnique_continuousMap_lifts
    ⟨_, hΦσ⟩ (a₀ := 0) (exp_log (hΦ0 (γ (σ 0)))) (fun s => hΦ0 _)
  have hgs : ∀ s, exp (g s) = Φ (γ (σ s)) := fun s => congrFun hg s
  refine ⟨g, g.continuous, fun s => (hΦE _ (hγK _ (hσm s)) _ (hgs s)).1, ?_⟩
  have h1 : (fun s => E (g s)) = fun s => γ (σ s) :=
    funext fun s => (hΦE _ (hγK _ (hσm s)) _ (hgs s)).2
  rw [h1, ← hγ1]
  have h2 : Tendsto σ atTop (𝓝[Icc 0 1] 1) :=
    tendsto_nhdsWithin_iff.2 ⟨hσ1, .of_forall fun s => Ico_subset_Icc_self (hσm s)⟩
  exact (hγ 1 (right_mem_Icc.2 zero_le_one)).tendsto.comp h2

end Cr.Ray
end

/-! ### Almost every ray lands -/

section

open Set Metric Filter Topology Complex MeasureTheory
open scoped ENNReal

namespace Cr.Ray

variable {l : ℂ} {E : ℂ → ℂ}

/-- The integral over heights in `(a, b)` of the distance from `E` to `p` tends to `0` at the
imaginary axis. -/
private def Van (E : ℂ → ℂ) (a b : ℝ) (p : ℂ) : Prop :=
  Tendsto (fun x : ℝ => ∫ y in a..b, ‖E (x + y * I) - p‖) (𝓝[>] 0) (𝓝 0)

/-- The parametrisation is continuous on vertical lines. -/
private theorem continuous_vert (hE : Bott l E) {x : ℝ} (hx : 0 < x) :
    Continuous fun y : ℝ => E (x + y * I) :=
  hE.diff.continuousOn.comp_continuous (by fun_prop) fun y => by simpa using hx

/-- The distance to `p` is integrable on vertical segments. -/
private theorem intervalIntegrable_vert (hE : Bott l E) {x : ℝ} (hx : 0 < x) (a b : ℝ) (p : ℂ) :
    IntervalIntegrable (fun y : ℝ => ‖E (x + y * I) - p‖) volume a b :=
  ((continuous_vert hE hx).sub continuous_const).norm.intervalIntegrable _ _

/-- Closeness in mean passes to subintervals. -/
private theorem Van.mono (hE : Bott l E) {a b a' b' : ℝ} {p : ℂ} (h : Van E a b p) (ha : a ≤ a')
    (hab : a' ≤ b') (hb : b' ≤ b) : Van E a' b' p := by
  refine squeeze_zero' (.of_forall fun x => ?_) ?_ h
  · exact intervalIntegral.integral_nonneg hab fun _ _ => norm_nonneg _
  · filter_upwards [self_mem_nhdsWithin] with x hx
    exact intervalIntegral.integral_mono_interval ha hab hb (.of_forall fun _ => norm_nonneg _)
      (intervalIntegrable_vert hE hx _ _ _)

/-- Doubling the interval applies the polynomial to the limit. -/
private theorem Van.double (hE : Bott l E) {a b : ℝ} {p : ℂ} (hab : a ≤ b) (h : Van E a b p) :
    Van E (2 * a) (2 * b) (Q l p) := by
  obtain ⟨B, hB0, hB⟩ := Bott_bound hE
  have h2 : Tendsto (fun x : ℝ => x / 2) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have h3 : Tendsto (fun x : ℝ => x / 2) (𝓝 0) (𝓝 (0 / 2)) := tendsto_id.div_const 2
      rw [zero_div] at h3
      exact h3.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with x hx
      exact mem_Ioi.2 (half_pos (mem_Ioi.1 hx))
  have h3 := (h.comp h2).const_mul (2 * (B + ‖p‖ + ‖l‖))
  rw [mul_zero] at h3
  refine squeeze_zero' (.of_forall fun x => ?_) ?_ h3
  · exact intervalIntegral.integral_nonneg (by linarith) fun _ _ => norm_nonneg _
  · filter_upwards [Ioo_mem_nhdsGT (zero_lt_one (α := ℝ))] with x hx
    have hx2 : 0 < x / 2 := half_pos hx.1
    have h4 := intervalIntegral.integral_comp_mul_left (a := a) (b := b)
      (fun y : ℝ => ‖E (x + y * I) - Q l p‖) (two_ne_zero (α := ℝ))
    rw [smul_eq_mul, eq_inv_mul_iff_mul_eq₀ two_ne_zero] at h4
    rw [← h4, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ zero_le_two
    rw [Function.comp_apply, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on hab ?_
      ((intervalIntegrable_vert hE hx2 _ _ _).const_mul _) fun y _ => ?_
    · refine Continuous.intervalIntegrable ?_ _ _
      exact (((continuous_vert hE hx.1).comp (continuous_const_mul 2)).sub continuous_const).norm
    · have hw : 0 < ((x / 2 : ℝ) + y * I : ℂ).re := by simpa using hx2
      have hw1 : ((x / 2 : ℝ) + y * I : ℂ).re ≤ 1 := by simpa using by linarith [hx.2]
      have h5 : (x + (2 * y : ℝ) * I : ℂ) = 2 * ((x / 2 : ℝ) + y * I) := by push_cast; ring
      rw [h5, ← hE.conj _ hw, Q_sub_Q, norm_mul, mul_comm]
      gcongr
      exact (norm_add_le _ _).trans (add_le_add_left ((norm_add_le _ _).trans
        (add_le_add_left (hB _ hw hw1) _)) _)

/-- Doubling the interval `n` times applies the `n`-th iterate to the limit. -/
private theorem Van.iter (hE : Bott l E) {a b : ℝ} {p : ℂ} (hab : a ≤ b) (h : Van E a b p) (n : ℕ) :
    Van E (2 ^ n * a) (2 ^ n * b) ((Q l)^[n] p) := by
  induction n with
  | zero => simpa using h
  | succ n ih =>
    rw [Function.iterate_succ_apply', pow_succ', mul_assoc, mul_assoc]
    exact ih.double hE (by gcongr)

/-- The mean value over a period does not depend on the real part. -/
private theorem mean_const (hE : Bott l E) {x X : ℝ} (hx : 0 < x) (hX : 0 < X) (A : ℝ) :
    ∫ y in A..A + 2 * Real.pi, exp (-(x + y * I)) * E (x + y * I) =
      ∫ y in A..A + 2 * Real.pi, exp (-(X + y * I)) * E (X + y * I) := by
  have hd : DifferentiableOn ℂ (fun w => exp (-w) * E w) {w | 0 < w.re} :=
    (differentiable_neg.cexp).differentiableOn.mul hE.diff
  have h := integral_boundary_rect_eq_zero_of_differentiableOn (fun w => exp (-w) * E w)
    (x + A * I) (X + (A + 2 * Real.pi : ℝ) * I) (hd.mono fun w hw => by
      have h1 : w.re ∈ uIcc x X := by simpa using hw.1
      exact (lt_min hx hX).trans_le h1.1)
  simp only [add_re, add_im, ofReal_re, ofReal_im, mul_re, mul_im, I_re, I_im, mul_zero, mul_one,
    zero_add, add_zero, sub_self] at h
  have h2 : ∫ t in x..X, exp (-(t + (A + 2 * Real.pi : ℝ) * I)) * E (t + (A + 2 * Real.pi : ℝ) * I)
      = ∫ t in x..X, exp (-(t + A * I)) * E (t + A * I) := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    have ht0 : 0 < (t + A * I : ℂ).re := by simpa using (lt_min hx hX).trans_le ht.1
    have h3 : (t + (A + 2 * Real.pi : ℝ) * I : ℂ) = t + A * I + 2 * Real.pi * I * (1 : ℤ) := by
      push_cast; ring
    rw [h3, Bott_periodic hE ht0, neg_add, exp_add, Int.cast_one, mul_one, exp_neg (2 * _ * I),
      exp_two_pi_mul_I, inv_one, mul_one]
  rw [h2, sub_self, zero_add, sub_eq_zero] at h
  exact (smul_right_injective ℂ I_ne_zero h).symm

/-- The mean value over a period. -/
private theorem mean_eq (hE : Bott l E) {x : ℝ} (hx : 0 < x) (A : ℝ) :
    ∫ y in A..A + 2 * Real.pi, exp (-(x + y * I)) * E (x + y * I) = 2 * Real.pi := by
  obtain ⟨M, hM⟩ := hE.growth
  have hpi := Real.two_pi_pos
  have key : ∀ X : ℝ, 0 < X → ‖(∫ y in A..A + 2 * Real.pi, exp (-(x + y * I)) * E (x + y * I)) -
      2 * Real.pi‖ ≤ Real.exp (-X) * (M * (2 * Real.pi)) := fun X hX => by
    rw [mean_const hE hx hX A]
    have h1 : (2 * Real.pi : ℂ) = ∫ _ in A..A + 2 * Real.pi, (1 : ℂ) := by simp
    have hc : Continuous fun y : ℝ => exp (-(X + y * I)) * E (X + y * I) :=
      (by fun_prop : Continuous fun y : ℝ => exp (-(X + y * I))).mul (continuous_vert hE hX)
    rw [h1, ← intervalIntegral.integral_sub (hc.intervalIntegrable _ _)
      (continuous_const.intervalIntegrable _ _)]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const fun y _ => ?_).trans
      (le_of_eq (show Real.exp (-X) * M * |A + 2 * Real.pi - A| = _ by
        rw [add_sub_cancel_left, abs_of_pos hpi, mul_assoc]))
    have h2 : exp (-(X + y * I)) * E (X + y * I) - 1 =
        exp (-(X + y * I)) * (E (X + y * I) - exp (X + y * I)) := by
      rw [mul_sub, ← exp_add, neg_add_cancel, exp_zero]
    rw [h2, norm_mul, norm_exp]
    have h3 : (-(X + y * I : ℂ)).re = -X := by simp
    rw [h3]
    gcongr
    exact hM _ (by simpa using hX)
  have hlim := Real.tendsto_exp_neg_atTop_nhds_zero.mul_const (M * (2 * Real.pi))
  rw [zero_mul] at hlim
  have h0 := ge_of_tendsto hlim ((eventually_gt_atTop 0).mono key)
  exact sub_eq_zero.1 (norm_le_zero_iff.1 h0)

/-- The parametrisation cannot be close to a constant in mean on a full period. -/
private theorem not_Van (hE : Bott l E) (A : ℝ) (p : ℂ) : ¬ Van E A (A + 2 * Real.pi) p := by
  intro h
  have hpi := Real.two_pi_pos
  have key : ∀ x : ℝ, 0 < x → 2 * Real.pi ≤ ∫ y in A..A + 2 * Real.pi, ‖E (x + y * I) - p‖ :=
    fun x hx => by
    have he : Continuous fun y : ℝ => exp (-(x + y * I)) := by fun_prop
    have h1 : ∫ y in A..A + 2 * Real.pi, exp (-(x + y * I)) * p = 0 := by
      have h2 : ∀ y : ℝ, exp (-(x + y * I)) * p = exp (-x) * p * exp (-I * y) := fun y => by
        rw [neg_add, exp_add]; ring_nf
      simp only [h2]
      rw [intervalIntegral.integral_const_mul, integral_exp_mul_complex (neg_ne_zero.2 I_ne_zero)]
      have h3 : -I * ((A + 2 * Real.pi : ℝ) : ℂ) = -I * A + -(2 * Real.pi * I) := by
        push_cast; ring
      rw [h3, exp_add, exp_neg (2 * _ * I), exp_two_pi_mul_I, inv_one, mul_one, sub_self, zero_div,
        mul_zero]
    have hi1 : IntervalIntegrable (fun y : ℝ => exp (-(x + y * I)) * E (x + y * I)) volume A
        (A + 2 * Real.pi) := (he.mul (continuous_vert hE hx)).intervalIntegrable _ _
    have hi2 : IntervalIntegrable (fun y : ℝ => exp (-(x + y * I)) * p) volume A
        (A + 2 * Real.pi) := (he.mul continuous_const).intervalIntegrable _ _
    have h4 : (2 * Real.pi : ℂ) =
        ∫ y in A..A + 2 * Real.pi, exp (-(x + y * I)) * (E (x + y * I) - p) := by
      rw [← mean_eq hE hx A, ← sub_zero (∫ y in A..A + 2 * Real.pi, _), ← h1,
        ← intervalIntegral.integral_sub hi1 hi2]
      simp only [mul_sub]
    have h5 : ‖(2 * Real.pi : ℂ)‖ = 2 * Real.pi := by
      rw [show (2 * Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl, norm_real,
        Real.norm_of_nonneg hpi.le]
    refine (h5.symm.trans (congrArg norm h4)).le.trans ?_
    refine (intervalIntegral.norm_integral_le_integral_norm (by linarith)).trans ?_
    refine intervalIntegral.integral_mono_on (by linarith)
      ((he.mul ((continuous_vert hE hx).sub continuous_const)).norm.intervalIntegrable _ _)
      (intervalIntegrable_vert hE hx _ _ _) fun y _ => ?_
    rw [norm_mul, norm_exp]
    refine mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.2 ?_)
    simpa using hx.le
  have h1 := ge_of_tendsto h (eventually_mem_nhdsWithin.mono fun x hx => key x hx)
  linarith

/-- A box in the half plane on which the parametrisation has finite Dirichlet integral. -/
private theorem box_l1 (hE : Bott l E) {a b : ℝ} (hb : b ≤ a + 1) :
    ∫⁻ z in Ioo 0 1 ×ℂ Ioo a b, ‖deriv E z‖ₑ ≠ ⊤ := by
  obtain ⟨B, -, hB⟩ := Bott_bound hE
  have hH : Ioo (0 : ℝ) 1 ×ℂ Ioo a b ⊆ {w | 0 < w.re} := fun w hw => hw.1.1
  have hU : IsOpen (Ioo (0 : ℝ) 1 ×ℂ Ioo a b) := isOpen_Ioo.reProdIm isOpen_Ioo
  have h1 := area_ne_top hU (hE.diff.mono hH) (Bott_injOn hE (fun w hw => hH hw)
    fun z hz w hw => by
      have h2 := hz.2
      have h3 := hw.2
      rw [mem_preimage, mem_Ioo] at h2 h3
      rw [abs_lt]
      constructor <;> linarith [Real.pi_gt_three]) fun z hz => hB z hz.1.1 hz.1.2.le
  refine ne_top_of_le_ne_top ?_ (lintegral_le_add _ (measurable_deriv E).eNorm _ one_ne_zero
    ENNReal.one_ne_top)
  have h2 : volume (Ioo (0 : ℝ) 1 ×ℂ Ioo a b) ≠ ⊤ :=
    ((isBounded_Ioo _ _).reProdIm (isBounded_Ioo _ _)).measure_lt_top.ne
  simpa using ⟨h2, h1⟩

end Cr.Ray
end

/-! ### Convergence of the lifted path -/

section

open Set Metric Filter Topology Complex MeasureTheory
open scoped ENNReal

namespace Cr.Ray

variable {l : ℂ} {E : ℂ → ℂ}

/-- The area of a thin rectangle. -/
private theorem volume_reProdIm_Ioc (x a b : ℝ) :
    volume (Ioc 0 x ×ℂ Ioo a b) = ENNReal.ofReal (b - a) * ENNReal.ofReal x := by
  have h := tonelli (fun _ => 1) measurable_const (measurableSet_Ioc (a := (0 : ℝ)) (b := x))
    (measurableSet_Ioo (a := a) (b := b))
  simpa only [setLIntegral_const, one_mul, Real.volume_Ioo, Real.volume_Ioc, sub_zero] using h

/-- Horizontal displacement towards a point where the parametrisation is close to `c`. -/
private theorem horiz_le (hE : Bott l E) {y x : ℝ} (hx : 0 < x) {c : ℂ}
    (h : ∀ δ > 0, ∃ t : ℝ, 0 < t ∧ t < δ ∧ ‖E (t + y * I) - c‖ < δ) :
    ‖E (x + y * I) - c‖ₑ ≤ ∫⁻ t in Ioc 0 x, ‖deriv E (t + y * I)‖ₑ := by
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  obtain ⟨t, ht0, htx, htc⟩ := h (min x ε) (lt_min hx (by exact_mod_cast hε))
  have h1 := enorm_sub_le (F := E) (z := y * I) (v := 1) isOpen_H hE.diff norm_one
    (htx.trans_le (min_le_left _ _)).le fun s hs => by simpa using ht0.trans_le hs.1
  have h2 : ∀ s : ℝ, (y * I + s * 1 : ℂ) = s + y * I := fun s => by ring
  simp only [h2] at h1
  have h3 : ‖E (t + y * I) - c‖ₑ ≤ ε := by
    rw [← ofReal_norm, ← ENNReal.ofReal_coe_nnreal]
    exact ENNReal.ofReal_le_ofReal (htc.le.trans (min_le_right _ _))
  calc ‖E (x + y * I) - c‖ₑ = ‖(E (x + y * I) - E (t + y * I)) + (E (t + y * I) - c)‖ₑ := by
        rw [sub_add_sub_cancel]
    _ ≤ _ := eNorm_add_le _ _
    _ ≤ _ := add_le_add (h1.trans (lintegral_mono_set
        (Icc_subset_Ioc_iff (htx.trans_le (min_le_left _ _)).le |>.2 ⟨ht0, le_rfl⟩))) h3

/-- Closeness in mean, from closeness at some point of each height. -/
private theorem van_start (hE : Bott l E) {a b : ℝ} (hab : a ≤ b) (hb : b ≤ a + 1) {c : ℂ}
    (h : ∀ y ∈ Ioo a b, ∀ δ > 0, ∃ t : ℝ, 0 < t ∧ t < δ ∧ ‖E (t + y * I) - c‖ < δ) :
    Van E a b c := by
  set U : Set ℂ := Ioo 0 1 ×ℂ Ioo a b with hU
  have h1 : Tendsto (fun x : ℝ => ∫⁻ z in Ioc 0 x ×ℂ Ioo a b, ‖deriv E z‖ₑ ∂(volume.restrict U))
      (𝓝[>] 0) (𝓝 0) := by
    refine tendsto_setLIntegral_zero (box_l1 hE hb) ?_
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le (h := fun x =>
      ENNReal.ofReal (b - a) * ENNReal.ofReal x) tendsto_const_nhds ?_ (fun _ => zero_le)
      fun x => ?_
    · have h2 := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal (b - a))
        (ENNReal.continuous_ofReal.tendsto 0) (.inr ENNReal.ofReal_ne_top)
      rw [ENNReal.ofReal_zero, mul_zero] at h2
      exact h2.mono_left nhdsWithin_le_nhds
    · exact (Measure.restrict_apply_le _ _).trans (volume_reProdIm_Ioc x a b).le
  have h2 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h1
  rw [ENNReal.toReal_zero] at h2
  refine squeeze_zero' (.of_forall fun x => intervalIntegral.integral_nonneg hab
    fun _ _ => norm_nonneg _) ?_ h2
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one (α := ℝ))] with x hx
  have hm : MeasurableSet (Ioc 0 x ×ℂ Ioo a b) :=
    (measurable_re measurableSet_Ioc).inter (measurable_im measurableSet_Ioo)
  have hsub : Ioc 0 x ×ℂ Ioo a b ⊆ U := fun z hz => ⟨⟨hz.1.1, hz.1.2.trans_lt hx.2⟩, hz.2⟩
  have hms : AEStronglyMeasurable (fun y : ℝ => E (x + y * I) - c) (volume.restrict (Ioo a b)) :=
    ((continuous_vert hE hx.1).sub continuous_const).aestronglyMeasurable
  rw [intervalIntegral.integral_of_le hab, integral_Ioc_eq_integral_Ioo,
    integral_norm_eq_lintegral_eNorm hms, Function.comp_apply]
  refine ENNReal.toReal_mono ?_ ?_
  · exact ne_top_of_le_ne_top (box_l1 hE hb) (setLIntegral_le_lintegral _ _)
  · rw [Measure.restrict_restrict_of_subset hsub,
      tonelli' _ (measurable_deriv E).eNorm measurableSet_Ioc measurableSet_Ioo]
    exact setLIntegral_mono' measurableSet_Ioo fun y hy => horiz_le hE hx.1 (h y hy)

/-- The lift of a path ending at a point of the filled Julia set has a limit. -/
private theorem exists_lift_limit (hl : ‖l‖ = 1) (hE : Bott l E) {c : ℂ} (hc : c ∈ K l) {g : ℝ → ℂ}
    (hg : Continuous g) (hg0 : ∀ s, 0 < (g s).re) (hgc : Tendsto (fun s => E (g s)) atTop (𝓝 c)) :
    ∃ θ : ℝ, Tendsto g atTop (𝓝 (θ * I)) := by
  have hsmall : ∀ δ > 0, ∀ᶠ s in atTop, ‖E (g s) - c‖ < δ := fun δ hδ => by
    simpa only [dist_eq_norm] using (Metric.tendsto_nhds.1 hgc δ hδ)
  have hre : ∀ δ > 0, ∀ᶠ s in atTop, (g s).re < δ := fun δ hδ => by
    obtain ⟨ε, hε, h⟩ := Bott_re_small hl hE hc hδ
    exact (hsmall ε hε).mono fun s hs => h _ (hg0 s) hs
  have hre0 : Tendsto (fun s => (g s).re) atTop (𝓝 0) := by
    refine Metric.tendsto_nhds.2 fun δ hδ => (hre δ hδ).mono fun s hs => ?_
    rwa [Real.dist_eq, sub_zero, abs_of_pos (hg0 s)]
  have him : ∃ θ, Tendsto (fun s => (g s).im) atTop (𝓝 θ) := by
    by_contra hn
    obtain ⟨a, b, hab, h⟩ := crossing (continuous_im.comp hg) hn
    have h1 : ∀ y ∈ Ioo a b, ∀ δ > 0, ∃ t : ℝ, 0 < t ∧ t < δ ∧ ‖E (t + y * I) - c‖ < δ := by
      intro y hy δ hδ
      obtain ⟨N, hN⟩ := eventually_atTop.1 ((hsmall δ hδ).and (hre δ hδ))
      obtain ⟨s, hs, k, hk⟩ := h y hy N
      refine ⟨(g s).re, hg0 s, (hN s hs).2, ?_⟩
      have h2 : g s = ((g s).re + y * I) + 2 * Real.pi * I * k := by
        apply Complex.ext
        · simp
        · simpa using hk
      have h3 := (hN s hs).1
      rwa [h2, Bott_periodic hE (by simpa using hg0 s)] at h3
    have hab' : a < min b (a + 1) := lt_min hab (by linarith)
    have h2 := van_start hE hab'.le (min_le_right _ _) fun y hy =>
      h1 y ⟨hy.1, hy.2.trans_le (min_le_left _ _)⟩
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (2 * Real.pi / (min b (a + 1) - a))
      (one_lt_two (α := ℝ))
    rw [div_lt_iff₀ (sub_pos.2 hab')] at hn
    refine not_Van hE (2 ^ n * a) _ ((h2.iter hE hab'.le n).mono hE le_rfl ?_ ?_)
    · linarith [Real.two_pi_pos]
    · linarith
  obtain ⟨θ, hθ⟩ := him
  refine ⟨θ, ?_⟩
  have h1 := (continuous_ofReal.tendsto 0).comp hre0
  have h2 := ((continuous_ofReal.tendsto θ).comp hθ).mul_const I
  have h3 := h1.add h2
  rw [ofReal_zero, zero_add] at h3
  exact h3.congr fun s => re_add_im (g s)

end Cr.Ray
end

/-! ### A ray lands at an accessible point -/

section

open Set Metric Filter Topology Complex MeasureTheory
open scoped ENNReal

namespace Cr.Ray

variable {l : ℂ} {E : ℂ → ℂ}

/-- The open interval of arguments of points of the right half plane. -/
private noncomputable def Arg : Set ℝ := Ioo (-(Real.pi / 2)) (Real.pi / 2)

/-- The parametrisation in logarithmic coordinates around `θ * I`. -/
private noncomputable def logE (E : ℂ → ℂ) (θ : ℝ) (ζ : ℂ) : ℂ := E (exp ζ + θ * I)

/-- The half strip of logarithms of points of the right half of the unit disc. -/
private noncomputable def Strip : Set ℂ := Iio 0 ×ℂ Arg

/-- The half strip is open. -/
private theorem isOpen_Strip : IsOpen Strip := isOpen_Iio.reProdIm isOpen_Ioo

/-- The exponential maps the half strip into the right half of the unit disc. -/
private theorem exp_strip {ζ : ℂ} (hζ : ζ ∈ Strip) :
    0 < (exp ζ).re ∧ (exp ζ).re ≤ 1 ∧ |(exp ζ).im| < 1 := by
  have h1 : ‖exp ζ‖ < 1 := by rw [norm_exp]; exact Real.exp_lt_one_iff.2 hζ.1
  refine ⟨?_, (re_le_norm _).trans h1.le, (abs_im_le_norm _).trans_lt h1⟩
  rw [exp_re]
  exact mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo hζ.2)

/-- The parametrisation in logarithmic coordinates is holomorphic on the half strip. -/
private theorem logE_diff (hE : Bott l E) (θ : ℝ) : DifferentiableOn ℂ (logE E θ) Strip :=
  hE.diff.comp (differentiable_exp.add_const _).differentiableOn fun ζ hζ => by
    simpa using (exp_strip hζ).1

/-- The parametrisation in logarithmic coordinates is injective on the half strip. -/
private theorem logE_injOn (hE : Bott l E) (θ : ℝ) : InjOn (logE E θ) Strip := by
  intro ζ hζ ξ hξ h
  have h1 := Bott_injOn hE (U := {w | 0 < w.re ∧ |w.im - θ| < 1}) (fun w hw => hw.1)
    (fun z hz w hw => by
      have h2 := abs_lt.1 hz.2
      have h3 := abs_lt.1 hw.2
      rw [abs_lt]
      constructor <;> linarith [Real.pi_gt_three])
    (show exp ζ + θ * I ∈ _ by
      have h2 := exp_strip hζ
      exact ⟨by simpa using h2.1, by simpa using h2.2.2⟩)
    (show exp ξ + θ * I ∈ _ by
      have h2 := exp_strip hξ
      exact ⟨by simpa using h2.1, by simpa using h2.2.2⟩) h
  have h2 : -(Real.pi / 2) < ζ.im ∧ ζ.im < Real.pi / 2 := hζ.2
  have h3 : -(Real.pi / 2) < ξ.im ∧ ξ.im < Real.pi / 2 := hξ.2
  have hpi := Real.pi_pos
  exact exp_inj_of_neg_pi_lt_of_le_pi (by linarith) (by linarith) (by linarith) (by linarith)
    (add_right_cancel h1)

/-- The parametrisation in logarithmic coordinates has finite Dirichlet integral. -/
private theorem logE_area (hE : Bott l E) (θ : ℝ) :
    ∫⁻ ζ in Strip, ‖deriv (logE E θ) ζ‖ₑ ^ 2 ≠ ⊤ := by
  obtain ⟨B, -, hB⟩ := Bott_bound hE
  refine area_ne_top isOpen_Strip (logE_diff hE θ) (logE_injOn hE θ) (B := B) fun ζ hζ => ?_
  have h := exp_strip hζ
  exact hB _ (by simpa using h.1) (by simpa using h.2.1)

/-- Successive boxes of the half strip. -/
private noncomputable def Box (n : ℕ) : Set ℂ := Ioo (-((n : ℝ) + 1)) (-n) ×ℂ Arg

/-- The boxes lie in the half strip. -/
private theorem Box_subset (n : ℕ) : Box n ⊆ Strip := fun _ hζ =>
  ⟨lt_of_lt_of_le hζ.1.2 (neg_nonpos.2 (Nat.cast_nonneg n)), hζ.2⟩

/-- The boxes are measurable. -/
private theorem measurableSet_Box (n : ℕ) : MeasurableSet (Box n) :=
  (isOpen_Ioo.reProdIm isOpen_Ioo).measurableSet

/-- The boxes are pairwise disjoint. -/
private theorem Box_disjoint : Pairwise fun m n : ℕ => Disjoint (Box m) (Box n) := by
  intro m n hmn
  refine Set.disjoint_left.2 fun ζ hm hn => hmn ?_
  have h1 : -((m : ℝ) + 1) < ζ.re ∧ ζ.re < -m := hm.1
  have h2 : -((n : ℝ) + 1) < ζ.re ∧ ζ.re < -n := hn.1
  have h3 : (m : ℝ) < n + 1 := by linarith
  have h4 : (n : ℝ) < m + 1 := by linarith
  norm_cast at h3 h4
  omega

/-- Each box has area `π`. -/
private theorem volume_Box (n : ℕ) : volume (Box n) = ENNReal.ofReal Real.pi := by
  have h := tonelli (fun _ => 1) measurable_const
    (measurableSet_Ioo (a := -((n : ℝ) + 1)) (b := -n))
    (measurableSet_Ioo (a := -(Real.pi / 2)) (b := Real.pi / 2))
  simp only [setLIntegral_const, one_mul, Real.volume_Ioo] at h
  rw [show -(n : ℝ) - -((n : ℝ) + 1) = 1 by ring, ENNReal.ofReal_one, mul_one,
    show Real.pi / 2 - -(Real.pi / 2) = Real.pi by ring] at h
  exact h

/-- The Dirichlet integrals over the boxes tend to `0`. -/
private theorem box_sq_tendsto (hE : Bott l E) (θ : ℝ) :
    Tendsto (fun n => ∫⁻ ζ in Box n, ‖deriv (logE E θ) ζ‖ₑ ^ 2) atTop (𝓝 0) := by
  refine ENNReal.tendsto_atTop_zero_of_tsum_ne_top ?_
  rw [← lintegral_iUnion measurableSet_Box Box_disjoint]
  exact ne_top_of_le_ne_top (logE_area hE θ) (lintegral_mono_set (iUnion_subset Box_subset))

/-- The integrals of the norm of the derivative over the boxes tend to `0`. -/
private theorem box_tendsto (hE : Bott l E) (θ : ℝ) :
    Tendsto (fun n => ∫⁻ ζ in Box n, ‖deriv (logE E θ) ζ‖ₑ) atTop (𝓝 0) := by
  have hp0 : ENNReal.ofReal Real.pi ≠ 0 := (ENNReal.ofReal_pos.2 Real.pi_pos).ne'
  have hpt : ENNReal.ofReal Real.pi ≠ ⊤ := ENNReal.ofReal_ne_top
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  set η := min ε 1 with hη
  have hη0 : η / 2 ≠ 0 := (ENNReal.half_pos (lt_min hε one_pos).ne').ne'
  have hηt : η / 2 ≠ ⊤ := (ENNReal.div_lt_top (min_lt_of_right_lt ENNReal.one_lt_top).ne
    two_ne_zero).ne
  set δ := η / 2 / ENNReal.ofReal Real.pi with hδ
  have hδ0 : δ ≠ 0 := ENNReal.div_ne_zero.2 ⟨hη0, hpt⟩
  have hδt : δ ≠ ⊤ := (ENNReal.div_lt_top hηt hp0).ne
  have h1 := ENNReal.Tendsto.const_mul (a := δ⁻¹) (box_sq_tendsto hE θ)
    (.inr (ENNReal.inv_ne_top.2 hδ0))
  rw [mul_zero] at h1
  filter_upwards [ENNReal.tendsto_nhds_zero.1 h1 (η / 2) (pos_iff_ne_zero.2 hη0)] with n hn
  refine (lintegral_le_add _ (measurable_deriv _).eNorm _ hδ0 hδt).trans ?_
  rw [volume_Box, hδ, ENNReal.div_mul_cancel hp0 hpt]
  exact (add_le_add_right hn _).trans ((ENNReal.add_halves η).le.trans (min_le_left _ _))

/-- Some vertical segment in the box has a short image. -/
private theorem exists_short (E : ℂ → ℂ) (θ : ℝ) (n : ℕ) : ∃ t ∈ Ioo (-((n : ℝ) + 1)) (-n),
    ∫⁻ φ in Arg, ‖deriv (logE E θ) (t + φ * I)‖ₑ ≤ ∫⁻ ζ in Box n, ‖deriv (logE E θ) ζ‖ₑ := by
  have hv : volume (Ioo (-((n : ℝ) + 1)) (-n)) = 1 := by
    rw [Real.volume_Ioo, show -(n : ℝ) - -((n : ℝ) + 1) = 1 by ring, ENNReal.ofReal_one]
  have hm : Measurable fun p : ℝ × ℝ => ‖deriv (logE E θ) (p.1 + p.2 * I)‖ₑ :=
    (measurable_deriv (logE E θ)).eNorm.comp (by fun_prop)
  obtain ⟨t, ht, h⟩ := exists_le_setLAverage (μ := volume) (s := Ioo (-((n : ℝ) + 1)) (-n))
    (f := fun t : ℝ => ∫⁻ φ in Arg, ‖deriv (logE E θ) (t + φ * I)‖ₑ)
    (by rw [hv]; exact one_ne_zero) (by rw [hv]; exact ENNReal.one_ne_top)
    hm.lintegral_prod_right'.aemeasurable
  refine ⟨t, ht, h.trans (le_of_eq ?_)⟩
  rw [setLAverage_eq, hv, div_one]
  exact (tonelli _ (measurable_deriv (logE E θ)).eNorm measurableSet_Ioo measurableSet_Ioo).symm

/-- Displacement along a vertical segment of the half strip. -/
private theorem vert_le (hE : Bott l E) (θ : ℝ) {t φ : ℝ} (ht : t < 0) (hφ : φ ∈ Arg) :
    ‖logE E θ (t + φ * I) - logE E θ t‖ₑ ≤
      ∫⁻ s in Arg, ‖deriv (logE E θ) (t + s * I)‖ₑ := by
  have h0 : (0 : ℝ) ∈ Arg := ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hm : ∀ s ∈ Arg, (t + s * I : ℂ) ∈ Strip := fun s hs =>
    ⟨by simpa using ht, by simpa using hs⟩
  rcases le_total 0 φ with h | h
  · have hs : Icc 0 φ ⊆ Arg := ordConnected_Ioo.out h0 hφ
    have h1 := enorm_sub_le (z := t) isOpen_Strip (logE_diff hE θ) norm_I h
      fun s hs' => hm s (hs hs')
    rw [ofReal_zero, zero_mul, add_zero] at h1
    exact h1.trans (lintegral_mono_set hs)
  · have hs : Icc φ 0 ⊆ Arg := ordConnected_Ioo.out hφ h0
    have h1 := enorm_sub_le (z := t) isOpen_Strip (logE_diff hE θ) norm_I h
      fun s hs' => hm s (hs hs')
    rw [ofReal_zero, zero_mul, add_zero, ← eNorm_neg, neg_sub] at h1
    exact h1.trans (lintegral_mono_set hs)

/-- Along a sequence of radii the ray through the limit of the lift converges. -/
private theorem exists_radii (hE : Bott l E) {c : ℂ} {g : ℝ → ℂ} (hg : Continuous g)
    (hg0 : ∀ s, 0 < (g s).re) (hgc : Tendsto (fun s => E (g s)) atTop (𝓝 c)) {θ : ℝ}
    (hθ : Tendsto g atTop (𝓝 (θ * I))) : ∃ t : ℕ → ℝ, (∀ n : ℕ, t n ∈ Ioo (-((n : ℝ) + 1)) (-n)) ∧
      Tendsto (fun n => E (Real.exp (t n) + θ * I)) atTop (𝓝 c) := by
  choose t ht htl using exists_short E θ
  refine ⟨t, ht, Metric.tendsto_nhds.2 fun η hη => ?_⟩
  have hη2 : (0 : ℝ≥0∞) < ENNReal.ofReal (η / 2) := ENNReal.ofReal_pos.2 (half_pos hη)
  obtain ⟨N, hN⟩ := eventually_atTop.1 (Metric.tendsto_nhds.1 hgc (η / 2) (half_pos hη))
  have hρc : Continuous fun s => ‖g s - θ * I‖ := (hg.sub continuous_const).norm
  have hρ0 : Tendsto (fun s => ‖g s - θ * I‖) atTop (𝓝 0) := tendsto_iff_norm_sub_tendsto_zero.1 hθ
  have hre : ∀ s, 0 < (g s - θ * I).re := fun s => by simpa using hg0 s
  have hρN : 0 < ‖g N - θ * I‖ := (hre N).trans_le (re_le_norm _)
  have htb : Tendsto (fun n : ℕ => Real.exp (t n)) atTop (𝓝 0) := by
    refine Real.tendsto_exp_atBot.comp (tendsto_atBot_mono (fun n => (ht n).2.le) ?_)
    exact tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop
  filter_upwards [ENNReal.tendsto_nhds_zero.1 (box_tendsto hE θ) _ hη2,
    htb.eventually (gt_mem_nhds hρN)] with n hn1 hn2
  obtain ⟨s₁, hs₁, hs₁N⟩ := ((hρ0.eventually (gt_mem_nhds (Real.exp_pos (t n)))).and
    (eventually_ge_atTop N)).exists
  obtain ⟨s, hs, hst⟩ : ∃ s ∈ Ici N, ‖g s - θ * I‖ = Real.exp (t n) :=
    isPreconnected_Ici.intermediate_value₂ (s := Ici N) hs₁N self_mem_Ici hρc.continuousOn
      continuousOn_const hs₁.le hn2.le
  have hne : g s - θ * I ≠ 0 := fun h => by have := hre s; rw [h, zero_re] at this; exact this.false
  have ht0 : t n < 0 := lt_of_lt_of_le (ht n).2 (by simp)
  have hφ : arg (g s - θ * I) ∈ Arg := abs_lt.1 (abs_arg_lt_pi_div_two_iff.2 (.inl (hre s)))
  have h1 := (vert_le hE θ ht0 hφ).trans ((htl n).trans hn1)
  have h2 : (t n + arg (g s - θ * I) * I : ℂ) = log (g s - θ * I) := by
    rw [log, hst, Real.log_exp]
  have h3 : logE E θ (t n) = E (Real.exp (t n) + θ * I) := by rw [logE, ofReal_exp]
  rw [h2, h3, logE, exp_log hne, sub_add_cancel, ← ofReal_norm,
    ENNReal.ofReal_le_ofReal_iff (half_pos hη).le] at h1
  have h4 := hN s hs
  rw [dist_comm, dist_eq_norm] at h4
  rw [dist_comm]
  calc dist c (E (Real.exp (t n) + θ * I))
      ≤ dist c (E (g s)) + dist (E (g s)) (E (Real.exp (t n) + θ * I)) := dist_triangle _ _ _
    _ < η / 2 + η / 2 := by rw [dist_eq_norm, dist_eq_norm]; exact add_lt_add_of_lt_of_le h4 h1
    _ = η := add_halves η

/-- Koebe growth between comparable points of a ray. -/
private theorem ray_compare (hl : ‖l‖ = 1) (hE : Bott l E) {c : ℂ} (hc : c ∈ K l) (θ : ℝ)
    {ρ x r : ℝ}
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hx : ρ ≤ x) (hr : ρ ≤ r) (hxr : |x - r| ≤ 2 * ρ) :
    ‖E (x + θ * I) - c‖ ≤ Real.exp 8 * ‖E (r + θ * I) - c‖ := by
  have hseg : ∀ w ∈ segment ℝ (r + θ * I : ℂ) (x + θ * I), ρ ≤ w.re := fun w hw => by
    have h1 : Convex ℝ {w : ℂ | ρ ≤ w.re} := convex_halfSpace_re_ge ρ
    exact h1.segment_subset (by simpa using hr) (by simpa using hx) hw
  have h1 := Cr.Grow.growth ⟨c, hc⟩ (isClosed_K hl.le) (F := E) (w₀ := r + θ * I)
    (w₁ := x + θ * I) hρ fun w hw => by
      obtain ⟨h2, h3⟩ := Bott_injOn_ball hE hρ1 (hseg w hw)
      exact ⟨hE.diff.mono h2, h3, fun z hz => hE.notMem z (h2 hz)⟩
  have h2 : ‖(x + θ * I : ℂ) - (r + θ * I)‖ = |x - r| := by
    rw [add_sub_add_right_eq_sub, ← ofReal_sub, norm_real, Real.norm_eq_abs]
  have h3 : Real.exp (4 * ‖(x + θ * I : ℂ) - (r + θ * I)‖ / ρ) ≤ Real.exp 8 := by
    refine Real.exp_le_exp.2 ?_
    rw [h2, div_le_iff₀ hρ]
    linarith
  have h4 : infDist (E (r + θ * I)) (K l) ≤ ‖E (r + θ * I) - c‖ := by
    rw [← dist_eq_norm]; exact infDist_le_dist_of_mem hc
  have h5 : 0 ≤ Real.exp 8 - 1 := sub_nonneg.2 (Real.one_le_exp (by norm_num))
  have h6 := h1.trans (mul_le_mul (sub_le_sub_right h3 1) h4 infDist_nonneg h5)
  have h7 := norm_sub_le_norm_sub_add_norm_sub (E (x + θ * I)) (E (r + θ * I)) c
  linarith

/-- A point of the filled Julia set accessible from its complement is the landing point of a
ray. -/
private theorem ray_lands {l : ℂ} (hl : ‖l‖ = 1) {E : ℂ → ℂ} (hE : Bott l E) {c : ℂ} (hc : c ∈ K l)
    {γ : ℝ → ℂ} (hγ : ContinuousOn γ (Icc 0 1)) (hγK : ∀ t ∈ Ico (0 : ℝ) 1, γ t ∉ K l)
    (hγ1 : γ 1 = c) :
    ∃ θ : ℝ, Tendsto (fun x : ℝ => E (x + θ * I)) (𝓝[>] 0) (𝓝 c) := by
  obtain ⟨g, hg, hg0, hgc⟩ := exists_lift hE hγ hγK hγ1
  obtain ⟨θ, hθ⟩ := exists_lift_limit hl hE hc hg hg0 hgc
  obtain ⟨t, ht, htc⟩ := exists_radii hE hg hg0 hgc hθ
  refine ⟨θ, tendsto_iff_norm_sub_tendsto_zero.2 ?_⟩
  have hn : Tendsto (fun x : ℝ => ⌊-Real.log x⌋₊) (𝓝[>] 0) atTop :=
    tendsto_nat_floor_atTop.comp (tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero)
  have h1 := ((tendsto_iff_norm_sub_tendsto_zero.1 htc).comp hn).const_mul (Real.exp 8)
  rw [mul_zero] at h1
  refine squeeze_zero' (.of_forall fun x => norm_nonneg _) ?_ h1
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one (α := ℝ))] with x hx
  have hlog : 0 ≤ -Real.log x := neg_nonneg.2 (Real.log_nonpos hx.1.le hx.2.le)
  rw [Function.comp_apply]
  set n := ⌊-Real.log x⌋₊ with hn
  have h2 := Nat.floor_le hlog
  have h3 := Nat.lt_floor_add_one (-Real.log x)
  rw [← hn] at h2 h3
  have h4 : Real.exp (-((n : ℝ) + 1)) ≤ x := by
    rw [← Real.exp_log hx.1]; exact Real.exp_le_exp.2 (by linarith)
  have h5 : x ≤ Real.exp (-n) := by
    rw [← Real.exp_log hx.1]; exact Real.exp_le_exp.2 (by linarith)
  have h6 : Real.exp (-((n : ℝ) + 1)) ≤ Real.exp (t n) := Real.exp_le_exp.2 (ht n).1.le
  have h7 : Real.exp (t n) ≤ Real.exp (-n) := Real.exp_le_exp.2 (ht n).2.le
  have h8 : Real.exp (-n) ≤ 3 * Real.exp (-((n : ℝ) + 1)) := by
    have h9 : Real.exp (-(n : ℝ)) = Real.exp 1 * Real.exp (-((n : ℝ) + 1)) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [h9]
    exact mul_le_mul_of_nonneg_right (Real.exp_one_lt_d9.le.trans (by norm_num))
      (Real.exp_pos _).le
  exact ray_compare hl hE hc θ (Real.exp_pos _) (Real.exp_le_one_iff.2 (by linarith)) h4 h6
    (abs_le.2 ⟨by linarith, by linarith⟩)

end Cr.Ray
end

/-! ### Linearizing coordinate at a repelling fixed point: construction -/

section

open Set Metric Filter Topology Complex

namespace Cr.Land

/-- A contraction `g` of a disc around `z` that agrees with `y ↦ z + ν (y - z)` to second order. -/
private structure Contr (g : ℂ → ℂ) (z ν : ℂ) (r θ C : ℝ) : Prop where
  diff : DifferentiableOn ℂ g (ball z r)
  pos : 0 < r
  nonneg : 0 ≤ C
  le_one : θ < 1
  theta_nonneg : 0 ≤ θ
  norm_le : ∀ y ∈ ball z r, ‖g y - z‖ ≤ θ * ‖y - z‖
  quad : ∀ y ∈ ball z r, ‖g y - z - ν * (y - z)‖ ≤ C * ‖y - z‖ ^ 2

variable {g : ℂ → ℂ} {z ν μ : ℂ} {r θ C : ℝ}

/-- A contraction maps its disc to itself. -/
private theorem Contr.mapsTo (h : Contr g z ν r θ C) : MapsTo g (ball z r) (ball z r) :=
    fun y hy => by
  rw [mem_ball_iff_norm] at hy ⊢
  exact lt_of_le_of_lt ((h.norm_le y (mem_ball_iff_norm.2 hy)).trans
    (mul_le_of_le_one_left (norm_nonneg _) h.le_one.le)) hy

/-- Iterates of a contraction shrink distances to the centre geometrically. -/
private theorem Contr.iter (h : Contr g z ν r θ C) {y : ℂ} (hy : y ∈ ball z r) (N : ℕ) :
    g^[N] y ∈ ball z r ∧ ‖g^[N] y - z‖ ≤ θ ^ N * ‖y - z‖ := by
  induction N with
  | zero => simpa using hy
  | succ N ih =>
    rw [Function.iterate_succ_apply']
    refine ⟨h.mapsTo ih.1, (h.norm_le _ ih.1).trans ?_⟩
    rw [pow_succ', mul_assoc]
    exact mul_le_mul_of_nonneg_left ih.2 h.theta_nonneg

/-- Iterates of a contraction are holomorphic on its disc. -/
private theorem Contr.diff_iter (h : Contr g z ν r θ C) (N : ℕ) :
    DifferentiableOn ℂ g^[N] (ball z r) := by
  induction N with
  | zero => exact differentiableOn_id
  | succ N ih =>
    rw [Function.iterate_succ']
    exact h.diff.comp ih fun y hy => (h.iter hy N).1

/-- The increments of the approximations `μ ^ N (g^[N] y - z)`. -/
private noncomputable def inc (g : ℂ → ℂ) (z μ : ℂ) (N : ℕ) (y : ℂ) : ℂ :=
  μ ^ (N + 1) * (g^[N + 1] y - z) - μ ^ N * (g^[N] y - z)

/-- The increments are bounded by a geometric series. -/
private theorem Contr.inc_le (h : Contr g z μ⁻¹ r θ C) (hμ : μ ≠ 0) {y : ℂ} (hy : y ∈ ball z r)
    (N : ℕ) :
    ‖inc g z μ N y‖ ≤ C * ‖μ‖ * ‖y - z‖ ^ 2 * (θ ^ 2 * ‖μ‖) ^ N := by
  have h1 := h.iter hy N
  have h2 := h.quad _ h1.1
  have h3 : inc g z μ N y = μ ^ (N + 1) * (g (g^[N] y) - z - μ⁻¹ * (g^[N] y - z)) := by
    unfold inc
    rw [Function.iterate_succ_apply', pow_succ]
    field_simp
  rw [h3, norm_mul, norm_pow]
  calc ‖μ‖ ^ (N + 1) * ‖g (g^[N] y) - z - μ⁻¹ * (g^[N] y - z)‖
      ≤ ‖μ‖ ^ (N + 1) * (C * (θ ^ N * ‖y - z‖) ^ 2) := by
        gcongr
        exact h2.trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (norm_nonneg _) h1.2 2) h.nonneg)
    _ = _ := by ring

/-- The linearizing coordinate of a contraction. -/
private noncomputable def lam (g : ℂ → ℂ) (z μ : ℂ) (y : ℂ) : ℂ := y - z + ∑' N, inc g z μ N y

/-- The geometric series bounding the increments converges. -/
private theorem summ (hρ : θ ^ 2 * ‖μ‖ < 1) (B : ℝ) :
    Summable fun N : ℕ => B * (θ ^ 2 * ‖μ‖) ^ N :=
  (summable_geometric_of_lt_one (by positivity) hρ).mul_left B

/-- The linearizing coordinate is holomorphic. -/
private theorem Contr.diff_lam (h : Contr g z μ⁻¹ r θ C) (hμ : μ ≠ 0) (hρ : θ ^ 2 * ‖μ‖ < 1) :
    DifferentiableOn ℂ (lam g z μ) (ball z r) := by
  refine (differentiableOn_id.sub_const z).add ?_
  refine differentiableOn_tsum_of_summable_norm (summ hρ (C * ‖μ‖ * r ^ 2)) (fun N => ?_)
    isOpen_ball fun N y hy => (h.inc_le hμ hy N).trans ?_
  · exact (((h.diff_iter (N + 1)).sub_const z).const_mul _).sub
      (((h.diff_iter N).sub_const z).const_mul _)
  · have h1 := h.nonneg
    have h2 : ‖y - z‖ ≤ r := (mem_ball_iff_norm.1 hy).le
    gcongr

/-- The approximations converge to the linearizing coordinate. -/
private theorem Contr.tendsto_lam (h : Contr g z μ⁻¹ r θ C) (hμ : μ ≠ 0) (hρ : θ ^ 2 * ‖μ‖ < 1)
    {y : ℂ}
    (hy : y ∈ ball z r) :
    Tendsto (fun N : ℕ => μ ^ N * (g^[N] y - z)) atTop (𝓝 (lam g z μ y)) := by
  have h1 : Summable fun N => inc g z μ N y := (summ hρ _).of_norm_bounded (h.inc_le hμ hy)
  have h2 := h1.hasSum.tendsto_sum_nat.const_add (y - z)
  refine h2.congr fun N => ?_
  have h3 := Finset.sum_range_sub (fun N : ℕ => μ ^ N * (g^[N] y - z)) N
  unfold inc
  rw [h3]
  simp

/-- The linearizing coordinate conjugates the contraction to multiplication by `μ⁻¹`. -/
private theorem Contr.lam_g (h : Contr g z μ⁻¹ r θ C) (hμ : μ ≠ 0) (hρ : θ ^ 2 * ‖μ‖ < 1) {y : ℂ}
    (hy : y ∈ ball z r) : lam g z μ y = μ * lam g z μ (g y) := by
  have h1 := (h.tendsto_lam hμ hρ (h.mapsTo hy)).const_mul μ
  have h2 := (h.tendsto_lam hμ hρ hy).comp (tendsto_add_atTop_nat 1)
  refine tendsto_nhds_unique h2 (h1.congr fun N => ?_)
  simp only [Function.comp, Function.iterate_succ_apply, pow_succ]
  ring

/-- The linearizing coordinate is tangent to the identity. -/
private theorem Contr.lam_sub (h : Contr g z μ⁻¹ r θ C) (hμ : μ ≠ 0) (hρ : θ ^ 2 * ‖μ‖ < 1) {y : ℂ}
    (hy : y ∈ ball z r) :
    ‖lam g z μ y - (y - z)‖ ≤ C * ‖μ‖ * (1 - θ ^ 2 * ‖μ‖)⁻¹ * ‖y - z‖ ^ 2 := by
  have h1 : lam g z μ y - (y - z) = ∑' N, inc g z μ N y := by unfold lam; ring
  rw [h1]
  refine (tsum_of_norm_bounded ((hasSum_geometric_of_lt_one (by positivity) hρ).mul_left _)
    (h.inc_le hμ hy)).trans_eq ?_
  ring

end Cr.Land
end

/-! ### Linearizing coordinate at a repelling fixed point: properties -/

section

open Set Metric Filter Topology Complex

namespace Cr.Land

/-- A linearizing coordinate `Λ` of `P` at the fixed point `z`, on `ball z δ`. -/
private structure Koe (P : ℂ → ℂ) (z μ : ℂ) (δ : ℝ) (Λ : ℂ → ℂ) : Prop where
  pos : 0 < δ
  diff : DifferentiableOn ℂ Λ (ball z δ)
  inj : InjOn Λ (ball z δ)
  conj : ∀ y ∈ ball z δ, P y ∈ ball z δ → Λ (P y) = μ * Λ y
  lower : ∀ y ∈ ball z δ, ‖y - z‖ / 2 ≤ ‖Λ y‖
  back : ∃ θ : ℝ, 0 ≤ θ ∧ θ < 1 ∧
    ∀ y ∈ ball z δ, ∃ y' ∈ ball z δ, P y' = y ∧ ‖y' - z‖ ≤ θ * ‖y - z‖

/-- A function analytic at `z` agrees with its tangent map to second order. -/
private theorem quad_bound {g : ℂ → ℂ} {z ν : ℂ} (hg : AnalyticAt ℂ g z) (hν : HasDerivAt g ν z) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ y in 𝓝 z, ‖g y - g z - ν * (y - z)‖ ≤ C * ‖y - z‖ ^ 2 := by
  obtain ⟨s, hs, hd⟩ := hg.eventually_analyticAt.exists_mem
  have h0 : DifferentiableOn ℂ g s := fun y hy => (hd y hy).differentiableAt.differentiableWithinAt
  have h1 := (Complex.differentiableOn_dslope hs).2 ((Complex.differentiableOn_dslope hs).2 h0)
  have h2 := (h1.differentiableAt hs).continuousAt.norm
  refine ⟨‖dslope (dslope g z) z z‖ + 1, by positivity, ?_⟩
  filter_upwards [h2.eventually (gt_mem_nhds (lt_add_one _))] with y hy
  have h3 := sub_smul_dslope (dslope g z) z y
  have h4 := sub_smul_dslope g z y
  rw [dslope_same, hν.deriv] at h3
  rw [smul_eq_mul] at h3 h4
  have h5 : g y - g z - ν * (y - z) = (y - z) ^ 2 * dslope (dslope g z) z y := by
    rw [← h4]; linear_combination (-(y - z)) * h3
  rw [h5, norm_mul, norm_pow, mul_comm]
  exact mul_le_mul_of_nonneg_right hy.le (by positivity)

/-- A function with derivative of norm less than `θ` at a fixed point contracts by `θ`. -/
private theorem contr_bound {g : ℂ → ℂ} {z ν : ℂ} (hν : HasDerivAt g ν z) {θ : ℝ} (hθ : ‖ν‖ < θ) :
    ∀ᶠ y in 𝓝 z, ‖g y - g z‖ ≤ θ * ‖y - z‖ := by
  have h1 := (continuousAt_dslope_same.2 hν.differentiableAt).norm
  rw [ContinuousAt, dslope_same, hν.deriv] at h1
  filter_upwards [h1.eventually (gt_mem_nhds hθ)] with y hy
  rw [← sub_smul_dslope g z y, norm_smul, mul_comm]
  exact mul_le_mul_of_nonneg_right hy.le (norm_nonneg _)

/-- The local inverse of an entire function at a repelling fixed point. -/
private theorem exists_contr {P : ℂ → ℂ} (hP : Differentiable ℂ P) {z μ : ℂ} (hz : P z = z)
    (hμ : HasDerivAt P μ z) (h1 : 1 < ‖μ‖) :
    ∃ (g : ℂ → ℂ) (r θ C : ℝ), Contr g z μ⁻¹ r θ C ∧ θ ^ 2 * ‖μ‖ < 1 ∧
      (∀ y ∈ ball z r, P (g y) = y) ∧ ∀ y ∈ ball z r, g (P y) = y := by
  have hμ0 : μ ≠ 0 := fun h => by simp [h] at h1; linarith
  have ha : AnalyticAt ℂ P z := hP.analyticAt z
  have hd : deriv P z ≠ 0 := by rwa [hμ.deriv]
  obtain ⟨g, hg⟩ : ∃ g, g = ha.hasStrictDerivAt.localInverse _ _ _ hd := ⟨_, rfl⟩
  have hga : AnalyticAt ℂ g z := by
    have := ha.analyticAt_localInverse hd
    rwa [hz, ← hg] at this
  have hgd : HasDerivAt g μ⁻¹ z := by
    have := (ha.hasStrictDerivAt.to_localInverse hd).hasDerivAt
    rwa [hz, ← hg, hμ.deriv] at this
  have hl : ∀ᶠ y in 𝓝 z, g (P y) = y := hg ▸ ha.hasStrictDerivAt.eventually_left_inverse hd
  have hr : ∀ᶠ y in 𝓝 z, P (g y) = y := by
    have := ha.hasStrictDerivAt.eventually_right_inverse hd
    rwa [hz, ← hg] at this
  have hgz : g z = z := by have := hl.self_of_nhds; rwa [hz] at this
  have h0 : 0 < ‖μ‖ := by linarith
  obtain ⟨θ, hθ1, hθ2⟩ : ∃ θ, ‖μ‖⁻¹ < θ ∧ θ < (√‖μ‖)⁻¹ := by
    refine exists_between ((inv_lt_inv₀ h0 (by positivity)).2 ?_)
    rw [Real.sqrt_lt' h0]; nlinarith
  have hθ0 : 0 < θ := lt_trans (by positivity) hθ1
  have hθ3 : θ ^ 2 * ‖μ‖ < 1 := by
    have h5 : θ * √‖μ‖ < 1 := by rwa [← lt_inv_mul_iff₀' (by positivity), mul_one]
    have h6 : θ ^ 2 * ‖μ‖ = (θ * √‖μ‖) ^ 2 := by rw [mul_pow, Real.sq_sqrt h0.le]
    rw [h6]; exact pow_lt_one₀ (by positivity) h5 two_ne_zero
  obtain ⟨C, hC, hq⟩ := quad_bound hga hgd
  have hc := contr_bound hgd (θ := θ) (by rwa [norm_inv])
  rw [hgz] at hc hq
  obtain ⟨r, hr0, hall⟩ := Metric.eventually_nhds_iff_ball.1
    (hga.eventually_analyticAt.and (hl.and (hr.and (hc.and hq))))
  refine ⟨g, r, θ, C, ⟨fun y hy => (hall y hy).1.differentiableAt.differentiableWithinAt, hr0, hC,
    ?_, hθ0.le, fun y hy => (hall y hy).2.2.2.1, fun y hy => (hall y hy).2.2.2.2⟩, hθ3,
    fun y hy => (hall y hy).2.2.1, fun y hy => (hall y hy).2.1⟩
  nlinarith

/-- A repelling fixed point of an entire function has a linearizing coordinate. -/
private theorem exists_koe {P : ℂ → ℂ} (hP : Differentiable ℂ P) {z μ : ℂ} (hz : P z = z)
    (hμ : HasDerivAt P μ z) (h1 : 1 < ‖μ‖) : ∃ δ Λ, Koe P z μ δ Λ := by
  have hμ0 : μ ≠ 0 := fun h => by simp [h] at h1; linarith
  obtain ⟨g, r, θ, C, h, hρ, hr, hl⟩ := exists_contr hP hz hμ h1
  obtain ⟨B, hB⟩ : ∃ B, B = C * ‖μ‖ * (1 - θ ^ 2 * ‖μ‖)⁻¹ := ⟨_, rfl⟩
  have hB0 : 0 ≤ B := by
    have := h.nonneg
    have : 0 < 1 - θ ^ 2 * ‖μ‖ := by linarith
    rw [hB]; positivity
  have hs : ∀ y ∈ ball z r, ‖lam g z μ y - (y - z)‖ ≤ B * ‖y - z‖ ^ 2 := fun y hy =>
    hB ▸ h.lam_sub hμ0 hρ hy
  have hzr : z ∈ ball z r := mem_ball_self h.pos
  have hz0 : lam g z μ z = 0 := by have := hs z hzr; simpa using this
  have hda : HasDerivAt (lam g z μ) 1 z := by
    rw [hasDerivAt_iff_isLittleO]
    refine Asymptotics.IsBigO.trans_isLittleO (g := fun y => (y - z) ^ 2) ?_ ?_
    · refine Asymptotics.IsBigO.of_bound B ?_
      filter_upwards [isOpen_ball.mem_nhds hzr] with y hy
      simpa [hz0] using hs y hy
    · have h3 : Tendsto (fun y => y - z) (𝓝 z) (𝓝 0) := by
        simpa using (continuous_id.sub continuous_const).tendsto (f := fun y : ℂ => y - z) z
      have h4 := (Asymptotics.isLittleO_pow_id (𝕜 := ℂ) one_lt_two).comp_tendsto h3
      exact h4
  have hst := ((h.diff_lam hμ0 hρ).analyticAt (isOpen_ball.mem_nhds hzr)).hasStrictDerivAt
  have hinj := hst.eventually_left_inverse (by rw [hda.deriv]; exact one_ne_zero)
  obtain ⟨s, hs0, hsj⟩ := Metric.eventually_nhds_iff_ball.1 hinj
  obtain ⟨δ, hδ0, hδ⟩ : ∃ δ, 0 < δ ∧ δ ≤ r ∧ δ ≤ s ∧ δ * (B + 1) ≤ 1 / 2 :=
    ⟨min r (min s (1 / 2 / (B + 1))), by have := h.pos; positivity, min_le_left _ _,
      (min_le_right _ _).trans (min_le_left _ _), by
      rw [← le_div_iff₀ (by positivity)]
      exact (min_le_right _ _).trans (min_le_right _ _)⟩
  have hbr : ball z δ ⊆ ball z r := ball_subset_ball hδ.1
  refine ⟨δ, lam g z μ, hδ0, (h.diff_lam hμ0 hρ).mono hbr, fun a ha b hb hab => ?_,
    fun y hy hy' => ?_, fun y hy => ?_, θ, h.theta_nonneg, h.le_one, fun y hy => ?_⟩
  · rw [← hsj a (ball_subset_ball hδ.2.1 ha), hab, hsj b (ball_subset_ball hδ.2.1 hb)]
  · rw [h.lam_g hμ0 hρ (hbr hy'), hl y (hbr hy)]
  · have h3 := hs y (hbr hy)
    have h4 : ‖y - z‖ < δ := mem_ball_iff_norm.1 hy
    have h5 := norm_sub_norm_le (y - z) (y - z - lam g z μ y)
    rw [norm_sub_rev (y - z) (lam g z μ y), sub_sub_cancel] at h5
    have h6 : B * ‖y - z‖ ^ 2 ≤ ‖y - z‖ / 2 := by
      nlinarith [norm_nonneg (y - z), mul_nonneg hB0 (norm_nonneg (y - z)),
        mul_le_mul_of_nonneg_left h4.le (mul_nonneg hB0 (norm_nonneg (y - z)))]
    linarith
  · have h3 := h.norm_le y (hbr hy)
    refine ⟨g y, mem_ball_iff_norm.2 (lt_of_le_of_lt h3 ?_), hr y (hbr hy), h3⟩
    exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) h.le_one.le)
      (mem_ball_iff_norm.1 hy)

end Cr.Land
end

/-! ### Rescaled Böttcher maps at a repelling point -/

section

open Set Metric Filter Topology Complex

namespace Cr.Land

variable {l : ℂ} {E : ℂ → ℂ} {z : ℂ} {m L : ℕ} {n : ℕ → ℤ}

/-- The `N`-th point `(w + 2 π i n_N) / L ^ N` above `w`. -/
private noncomputable def pt (L : ℕ) (n : ℕ → ℤ) (N : ℕ) (w : ℂ) : ℂ :=
  (w + 2 * Real.pi * I * n N) / (L : ℂ) ^ N

/-- The real part of `pt`. -/
private theorem pt_re (L : ℕ) (n : ℕ → ℤ) (N : ℕ) (w : ℂ) : (pt L n N w).re = w.re / (L : ℝ) ^ N :=
    by
  have h1 : (L : ℂ) ^ N = ((L ^ N : ℝ) : ℂ) := by push_cast; rfl
  have h2 : (2 * Real.pi * I * n N : ℂ) = ((2 * Real.pi * n N : ℝ) : ℂ) * I := by
    push_cast; ring
  unfold pt
  rw [h1, div_ofReal_re, h2, add_re, re_ofReal_mul, I_re, mul_zero, add_zero]

/-- The points `pt` stay in the right half plane. -/
private theorem pt_pos (hL : 0 < L) (N : ℕ) {w : ℂ} (hw : 0 < w.re) : 0 < (pt L n N w).re := by
  rw [pt_re]; exact div_pos hw (pow_pos (Nat.cast_pos.2 hL) N)

/-- Differences of points `pt`. -/
private theorem pt_sub (L : ℕ) (n : ℕ → ℤ) (N : ℕ) (w w' : ℂ) :
    pt L n N w - pt L n N w' = (w - w') / (L : ℂ) ^ N := by
  unfold pt; rw [← sub_div]; congr 1; ring

/-- `pt` is differentiable. -/
private theorem differentiable_pt (L : ℕ) (n : ℕ → ℤ) (N : ℕ) : Differentiable ℂ (pt L n N) :=
  (differentiable_id.add_const _).div_const _

/-- The image of `pt` under the parametrisation. -/
private noncomputable def A (E : ℂ → ℂ) (L : ℕ) (n : ℕ → ℤ) (N : ℕ) (w : ℂ) : ℂ := E (pt L n N w)

/-- The iterate `Q l ^[m]` acts as multiplication by `2 ^ m`. -/
private theorem conj_iter (hE : Bott l E) (m : ℕ) {w : ℂ} (hw : 0 < w.re) :
    (Q l)^[m] (E w) = E ((2 ^ m : ℕ) * w) := by
  induction m generalizing w with
  | zero => simp
  | succ m ih =>
    have h1 : 0 < (2 * w).re := by simpa using hw
    rw [Function.iterate_succ_apply, hE.conj w hw, ih h1]
    congr 1; push_cast; ring

/-- `Q l ^[m]` maps the `N+1`-st point to the `N`-th one. -/
private theorem A_step (hE : Bott l E) (hL : L = 2 ^ m) (hd : ∀ N, (L : ℤ) ^ N ∣ n (N + 1) - n N)
    (N : ℕ)
    {w : ℂ} (hw : 0 < w.re) : (Q l)^[m] (A E L n (N + 1) w) = A E L n N w := by
  have hL0 : 0 < L := hL ▸ by positivity
  have hLc : (L : ℂ) ≠ 0 := by exact_mod_cast hL0.ne'
  unfold A
  rw [conj_iter hE m (pt_pos hL0 _ hw), ← hL]
  have h1 := pt_pos (n := n) hL0 (N + 1) hw
  have h2 : 0 < ((L : ℂ) * pt L n (N + 1) w).re := by
    rw [show (L : ℂ) = ((L : ℝ) : ℂ) by push_cast; rfl, re_ofReal_mul]; positivity
  refine (hE.eq_iff _ _ h2 (pt_pos hL0 N hw)).2 ?_
  obtain ⟨p, hp⟩ := hd N
  refine ⟨p, ?_⟩
  have h3 : (n (N + 1) : ℂ) = n N + (L : ℂ) ^ N * p := by
    have : n (N + 1) = n N + (L : ℤ) ^ N * p := by linarith
    rw [this]; push_cast; ring
  unfold pt
  rw [h3]
  field_simp
  ring

/-- Two values of `A` agree exactly when the arguments differ by a period. -/
private theorem A_eq_iff (hE : Bott l E) (hL : 0 < L) (N : ℕ) {w w' : ℂ} (hw : 0 < w.re)
    (hw' : 0 < w'.re) :
    A E L n N w = A E L n N w' ↔ ∃ p : ℤ, w - w' = 2 * Real.pi * I * p * (L : ℂ) ^ N := by
  have hLc : (L : ℂ) ^ N ≠ 0 := by exact_mod_cast (pow_pos hL N).ne'
  unfold A
  rw [hE.eq_iff _ _ (pt_pos hL N hw) (pt_pos hL N hw')]
  refine exists_congr fun p => ?_
  rw [pt_sub, div_eq_iff hLc]

/-- `A` is holomorphic on the right half plane. -/
private theorem A_diff (hE : Bott l E) (hL : 0 < L) (N : ℕ) :
    DifferentiableOn ℂ (A E L n N) {w | 0 < w.re} :=
  hE.diff.comp (differentiable_pt L n N).differentiableOn fun _ hw => pt_pos hL N hw

/-- A disc of radius at most the real part of its centre lies in the right half plane. -/
private theorem ball_subset_re {w : ℂ} {ρ : ℝ} (h : ρ ≤ w.re) : ball w ρ ⊆ {w | 0 < w.re} := by
  intro v hv
  have h1 := (abs_re_le_norm (w - v)).trans_lt (mem_ball_iff_norm'.1 hv)
  have h2 := (abs_lt.1 h1).2
  rw [sub_re] at h2
  change 0 < v.re
  linarith

/-- Points of a segment have real part at least the common lower bound of the ends. -/
private theorem le_re_of_mem_segment {a : ℝ} {w w' v : ℂ} (h : a ≤ w.re) (h' : a ≤ w'.re)
    (hv : v ∈ segment ℝ w w') : a ≤ v.re :=
  (convex_halfSpace_re_ge a).segment_subset h h' hv

/-- `A` is injective on discs of radius at most `L ^ N`. -/
private theorem A_injOn (hE : Bott l E) (hL : 0 < L) (N : ℕ) {w : ℂ} {ρ : ℝ} (h : ρ ≤ w.re)
    (hρ : ρ ≤ (L : ℝ) ^ N) : InjOn (A E L n N) (ball w ρ) := by
  intro v hv v' hv' hvv
  obtain ⟨p, hp⟩ := (A_eq_iff hE hL N (ball_subset_re h hv) (ball_subset_re h hv')).1 hvv
  have hL1 : (0 : ℝ) < (L : ℝ) ^ N := by positivity
  have h1 : ‖v - v'‖ < 2 * (L : ℝ) ^ N := by
    have := dist_triangle_right v v' w
    rw [dist_eq_norm] at this
    have h2 := mem_ball.1 hv
    have h3 := mem_ball.1 hv'
    linarith
  have h2 : ‖v - v'‖ = 2 * Real.pi * |(p : ℝ)| * (L : ℝ) ^ N := by
    rw [hp]; simp [abs_of_pos Real.pi_pos]
  have hp0 : p = 0 := by
    by_contra hne
    have h3 : (1 : ℝ) ≤ |(p : ℝ)| := by exact_mod_cast Int.one_le_abs hne
    have h4 : 1 < Real.pi := by linarith [Real.pi_gt_three]
    have h5 : 1 ≤ Real.pi * |(p : ℝ)| := by nlinarith
    rw [h2] at h1
    nlinarith
  rw [hp0] at hp
  exact sub_eq_zero.1 (by simpa using hp)

/-- Growth of `A` between two points of the right half plane. -/
private theorem A_growth (hl : ‖l‖ = 1) (hE : Bott l E) (hL : 0 < L) (N : ℕ) {w w' : ℂ} {ρ : ℝ}
    (hρ : 0 < ρ) (hw : ρ ≤ w.re) (hw' : ρ ≤ w'.re) (hρN : ρ ≤ (L : ℝ) ^ N) :
    ‖A E L n N w' - A E L n N w‖ ≤
      (Real.exp (4 * ‖w' - w‖ / ρ) - 1) * infDist (A E L n N w) (K l) := by
  refine Cr.Grow.growth ⟨0, zero_mem_K l⟩ (isClosed_K hl.le) hρ fun v hv => ?_
  have h1 := le_re_of_mem_segment hw hw' hv
  exact ⟨(A_diff hE hL N).mono (ball_subset_re h1), A_injOn hE hL N h1 hρN, fun u hu =>
    hE.notMem _ (pt_pos hL N (ball_subset_re h1 hu))⟩

/-- A coherent sequence of integers whose points converge to `z`, locally uniformly. -/
private structure Tail (E : ℂ → ℂ) (L : ℕ) (z : ℂ) (n : ℕ → ℤ) : Prop where
  dvd : ∀ N, (L : ℤ) ^ N ∣ n (N + 1) - n N
  conv : ∀ a R ε : ℝ, 0 < a → 0 < ε → ∃ N₀, ∀ N ≥ N₀, ∀ w : ℂ, a ≤ w.re → ‖w‖ ≤ R →
    ‖A E L n N w - z‖ < ε

/-- Convergence at one point gives locally uniform convergence. -/
private theorem tail_of_tendsto (hl : ‖l‖ = 1) (hE : Bott l E) (hL : 1 < L) (hz : z ∈ K l)
    (hd : ∀ N, (L : ℤ) ^ N ∣ n (N + 1) - n N) {w₀ : ℂ} (hw₀ : 0 < w₀.re)
    (h : Tendsto (fun N => A E L n N w₀) atTop (𝓝 z)) : Tail E L z n := by
  refine ⟨hd, fun a R ε ha hε => ?_⟩
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = min a w₀.re := ⟨_, rfl⟩
  have hρ0 : 0 < ρ := hρ ▸ lt_min ha hw₀
  obtain ⟨C, hC⟩ : ∃ C, C = Real.exp (4 * (R + ‖w₀‖) / ρ) := ⟨_, rfl⟩
  have hC0 : 0 < C := hC ▸ Real.exp_pos _
  have h1 : ∀ᶠ N in atTop, ‖A E L n N w₀ - z‖ < ε / C := by
    simpa [dist_eq_norm] using h.eventually (ball_mem_nhds z (div_pos hε hC0))
  have h2 : ∀ᶠ N : ℕ in atTop, ρ ≤ (L : ℝ) ^ N :=
    (tendsto_pow_atTop_atTop_of_one_lt (by exact_mod_cast hL)).eventually_ge_atTop ρ
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 (h1.and h2)
  refine ⟨N₀, fun N hN w hw hwR => ?_⟩
  obtain ⟨h3, h4⟩ := hN₀ N hN
  have h5 := A_growth (n := n) hl hE (by omega) N hρ0 (hρ ▸ min_le_right _ _)
    ((hρ ▸ min_le_left _ _ : ρ ≤ a).trans hw) h4
  have h6 : infDist (A E L n N w₀) (K l) ≤ ‖A E L n N w₀ - z‖ := by
    rw [← dist_eq_norm]; exact infDist_le_dist_of_mem hz
  have h7 : Real.exp (4 * ‖w - w₀‖ / ρ) ≤ C := by
    rw [hC]
    gcongr
    exact (norm_sub_le _ _).trans (by linarith)
  have h8 : 1 ≤ Real.exp (4 * ‖w - w₀‖ / ρ) := Real.one_le_exp (by positivity)
  calc ‖A E L n N w - z‖ ≤ ‖A E L n N w - A E L n N w₀‖ + ‖A E L n N w₀ - z‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ (Real.exp (4 * ‖w - w₀‖ / ρ) - 1) * ‖A E L n N w₀ - z‖ + ‖A E L n N w₀ - z‖ := by
        gcongr
        exact h5.trans (mul_le_mul_of_nonneg_left h6 (by linarith))
    _ = Real.exp (4 * ‖w - w₀‖ / ρ) * ‖A E L n N w₀ - z‖ := by ring
    _ ≤ C * ‖A E L n N w₀ - z‖ := by gcongr
    _ < C * (ε / C) := by gcongr
    _ = ε := by field_simp

end Cr.Land
end

/-! ### Rescaled Böttcher maps: convergence -/

section

open Set Metric Filter Topology Complex

namespace Cr.Land

variable {l : ℂ} {E : ℂ → ℂ} {z μ : ℂ} {m L : ℕ} {δ : ℝ} {Λ : ℂ → ℂ}

/-- A periodic point has bounded orbit. -/
private theorem mem_K_of_periodic (hm : 0 < m) (hz : (Q l)^[m] z = z) : z ∈ K l := by
  refine ⟨∑ j ∈ Finset.range m, ‖(Q l)^[j] z‖, fun k => ?_⟩
  have h1 : (Q l)^[k % m] z = (Q l)^[k] z := Function.IsPeriodicPt.iterate_mod_apply hz k
  rw [← h1]
  exact Finset.single_le_sum (f := fun j => ‖(Q l)^[j] z‖) (fun _ _ => norm_nonneg _)
    (Finset.mem_range.2 (Nat.mod_lt k hm))

/-- A repelling periodic point is not interior to the filled Julia set. -/
private theorem exists_notMem_K (hl : ‖l‖ = 1) (hz : (Q l)^[m] z = z)
    (hμ : HasDerivAt (Q l)^[m] μ z) (h1 : 1 < ‖μ‖) (hδ : 0 < δ) : ∃ x ∈ ball z δ, x ∉ K l := by
  by_contra! hcon
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt (2 / (δ / 2)) h1
  have h2 : HasDerivAt ((Q l)^[m])^[N] (μ ^ N) z := HasDerivAt.iterate z hμ hz N
  have h3 : Differentiable ℂ ((Q l)^[m])^[N] := (differentiable_iter l m).iterate N
  have h4 : ‖deriv ((Q l)^[m])^[N] z‖ ≤ 2 / (δ / 2) := by
    refine Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (half_pos hδ) h3.diffContOnCl
      fun x hx => ?_
    rw [← Function.iterate_mul]
    refine (mem_K_iff hl.le).1 (hcon x ?_) _
    rw [mem_ball, mem_sphere.1 hx]; linarith
  rw [h2.deriv, norm_pow] at h4
  linarith

/-- A backward orbit converging to `z` inside the complement of the filled Julia set. -/
private theorem exists_back (hl : ‖l‖ = 1) (hz : (Q l)^[m] z = z) (hμ : HasDerivAt (Q l)^[m] μ z)
    (h1 : 1 < ‖μ‖) (hk : Koe (Q l)^[m] z μ δ Λ) : ∃ y : ℕ → ℂ, (∀ N, y N ∉ K l) ∧
      (∀ N, (Q l)^[m] (y (N + 1)) = y N) ∧ Tendsto y atTop (𝓝 z) := by
  obtain ⟨x, hx, hxK⟩ := exists_notMem_K hl hz hμ h1 hk.pos
  obtain ⟨θ, hθ0, hθ1, hb⟩ := hk.back
  choose! g hg using hb
  have h2 : ∀ N, g^[N] x ∈ ball z δ ∧ ‖g^[N] x - z‖ ≤ θ ^ N * ‖x - z‖ := fun N => by
    induction N with
    | zero => simpa using hx
    | succ N ih =>
      rw [Function.iterate_succ_apply']
      refine ⟨(hg _ ih.1).1, (hg _ ih.1).2.2.trans ?_⟩
      rw [pow_succ', mul_assoc]
      exact mul_le_mul_of_nonneg_left ih.2 hθ0
  have h3 : ∀ N, (Q l)^[m] (g^[N + 1] x) = g^[N] x := fun N => by
    rw [Function.iterate_succ_apply']; exact (hg _ (h2 N).1).2.1
  refine ⟨fun N => g^[N] x, fun N => ?_, h3, ?_⟩
  · induction N with
    | zero => exact hxK
    | succ N ih =>
      change g^[N + 1] x ∉ K l
      rwa [← iter_mem_K_iff m, h3 N]
  · rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun N => (h2 N).2) ?_
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hθ0 hθ1).mul_const ‖x - z‖

/-- Two integer multiples of `2 π i` agree only when the integers agree. -/
private theorem int_of_two_pi {a b : ℤ}
    (h : 2 * Real.pi * I * (a : ℂ) = 2 * Real.pi * I * (b : ℂ)) :
    a = b := by exact_mod_cast mul_left_cancel₀ two_pi_I_ne_zero h

/-- The integers of a backward orbit. -/
private theorem exists_ints (hE : Bott l E) (hL : L = 2 ^ m) {y : ℕ → ℂ} (hyK : ∀ N, y N ∉ K l)
    (hy : ∀ N, (Q l)^[m] (y (N + 1)) = y N) : ∃ (w₀ : ℂ) (n : ℕ → ℤ), 0 < w₀.re ∧
      (∀ N, (L : ℤ) ^ N ∣ n (N + 1) - n N) ∧ ∀ N, A E L n N w₀ = y N := by
  choose w hw hwE using fun N => hE.surj (y N) (hyK N)
  have hL0 : 0 < L := hL ▸ by positivity
  have hLc : (L : ℂ) ≠ 0 := by exact_mod_cast hL0.ne'
  have h1 : ∀ N, 0 < ((L : ℂ) ^ N * w N).re := fun N => by
    rw [show (L : ℂ) ^ N = ((L ^ N : ℝ) : ℂ) by push_cast; rfl, re_ofReal_mul]
    exact mul_pos (pow_pos (Nat.cast_pos.2 hL0) N) (hw N)
  have h2 : ∀ N, ∃ p : ℤ, L * w (N + 1) - w N = 2 * Real.pi * I * p := fun N => by
    have h3 : 0 < ((L : ℂ) * w (N + 1)).re := by
      rw [show (L : ℂ) = ((L : ℝ) : ℂ) by push_cast; rfl, re_ofReal_mul]
      exact mul_pos (Nat.cast_pos.2 hL0) (hw _)
    refine (hE.eq_iff _ _ h3 (hw N)).1 ?_
    rw [hwE N, ← hy N, ← hwE (N + 1), conj_iter hE m (hw _), hL]
  choose p hp using h2
  have h4 : ∀ N, (L : ℂ) ^ N * w N - w 0 =
      2 * Real.pi * I * ((∑ j ∈ Finset.range N, (L : ℤ) ^ j * p j : ℤ) : ℂ) := fun N => by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ]
      push_cast at ih ⊢
      linear_combination ih + (L : ℂ) ^ N * hp N
  refine ⟨w 0, fun N => ∑ j ∈ Finset.range N, (L : ℤ) ^ j * p j, hw 0, fun N => ?_, fun N => ?_⟩
  · beta_reduce
    rw [Finset.sum_range_succ, add_sub_cancel_left]; exact dvd_mul_right _ _
  · unfold A pt
    rw [← h4 N, add_sub_cancel, mul_div_cancel_left₀ _ (pow_ne_zero N hLc), hwE]

/-- There is a convergent tail at every repelling periodic point. -/
private theorem exists_tail (hl : ‖l‖ = 1) (hE : Bott l E) (hm : 0 < m) (hL : L = 2 ^ m)
    (hz : (Q l)^[m] z = z) (hμ : HasDerivAt (Q l)^[m] μ z) (h1 : 1 < ‖μ‖)
    (hk : Koe (Q l)^[m] z μ δ Λ) : ∃ n, Tail E L z n := by
  obtain ⟨y, hyK, hy, hyz⟩ := exists_back hl hz hμ h1 hk
  obtain ⟨w₀, n, hw₀, hd, hA⟩ := exists_ints hE hL hyK hy
  refine ⟨n, tail_of_tendsto hl hE (hL ▸ Nat.one_lt_two_pow hm.ne') (mem_K_of_periodic hm hz) hd
    hw₀ (hyz.congr fun N => (hA N).symm)⟩

end Cr.Land
end

/-! ### The limit map and its growth -/

section

open Set Metric Filter Topology Complex

namespace Cr.Land

variable {l : ℂ} {E : ℂ → ℂ} {z μ : ℂ} {m L : ℕ} {δ : ℝ} {Λ : ℂ → ℂ} {n : ℕ → ℤ}

/-- The limit of `μ ^ N Λ (A_N w)`. -/
private noncomputable def H (E : ℂ → ℂ) (L : ℕ) (n : ℕ → ℤ) (μ : ℂ) (Λ : ℂ → ℂ) (w : ℂ) : ℂ :=
  limUnder atTop fun N => μ ^ N * Λ (A E L n N w)

/-- The limit is attained as soon as the tail stays in the disc. -/
private theorem H_eq (hE : Bott l E) (hL : L = 2 ^ m) (hk : Koe (Q l)^[m] z μ δ Λ)
    (ht : Tail E L z n)
    {w : ℂ} (hw : 0 < w.re) {N : ℕ} (hN : ∀ N' ≥ N, A E L n N' w ∈ ball z δ) :
    H E L n μ Λ w = μ ^ N * Λ (A E L n N w) := by
  refine Tendsto.limUnder_eq ((tendsto_const_nhds (x := μ ^ N * Λ (A E L n N w))).congr' ?_)
  filter_upwards [eventually_ge_atTop N] with N' hN'
  induction N', hN' using Nat.le_induction with
  | base => rfl
  | succ N' hN' ih =>
    have h1 := A_step hE hL ht.dvd N' hw
    have h2 := hk.conj _ (hN (N' + 1) (by omega)) (h1 ▸ hN N' hN')
    rw [h1] at h2
    rw [ih, h2, pow_succ, mul_assoc]

/-- Uniform version of `H_eq`. -/
private theorem H_spec (hE : Bott l E) (hL : L = 2 ^ m) (hk : Koe (Q l)^[m] z μ δ Λ)
    (ht : Tail E L z n)
    {a : ℝ} (ha : 0 < a) (R : ℝ) : ∃ N₀, ∀ N ≥ N₀, ∀ w : ℂ, a ≤ w.re → ‖w‖ ≤ R →
      A E L n N w ∈ ball z δ ∧ H E L n μ Λ w = μ ^ N * Λ (A E L n N w) := by
  obtain ⟨N₀, h⟩ := ht.conv a R δ ha hk.pos
  refine ⟨N₀, fun N hN w hw hwR => ⟨mem_ball_iff_norm.2 (h N hN w hw hwR), ?_⟩⟩
  exact H_eq hE hL hk ht (ha.trans_le hw) fun N' hN' =>
    mem_ball_iff_norm.2 (h N' (hN.trans hN') w hw hwR)

/-- `H` is holomorphic on the right half plane. -/
private theorem H_diff (hE : Bott l E) (hL : L = 2 ^ m) (hk : Koe (Q l)^[m] z μ δ Λ)
    (ht : Tail E L z n) : DifferentiableOn ℂ (H E L n μ Λ) {w | 0 < w.re} := by
  intro w hw
  have hw' : 0 < w.re := hw
  have hL0 : 0 < L := hL ▸ by positivity
  obtain ⟨N, hN⟩ := H_spec hE hL hk ht (half_pos hw') (‖w‖ + 1)
  have hN := hN N le_rfl
  have h1 : ∀ᶠ v in 𝓝 w, w.re / 2 ≤ v.re ∧ ‖v‖ ≤ ‖w‖ + 1 :=
    (continuous_re.continuousAt.eventually_const_le (by simpa using hw')).and
      (continuous_norm.continuousAt.eventually_le_const (lt_add_one _))
  have h2 := hN w (by linarith) (by linarith)
  have h3 : DifferentiableAt ℂ (A E L n N) w :=
    (A_diff hE hL0 N).differentiableAt ((isOpen_lt continuous_const continuous_re).mem_nhds hw)
  have h4 : DifferentiableAt ℂ Λ (A E L n N w) := hk.diff.differentiableAt
    (isOpen_ball.mem_nhds h2.1)
  refine DifferentiableAt.differentiableWithinAt
    (((h4.comp w h3).const_mul (μ ^ N)).congr_of_eventuallyEq ?_)
  filter_upwards [h1] with v hv using (hN v hv.1 hv.2).2

/-- `H` is injective on the right half plane. -/
private theorem H_injOn (hE : Bott l E) (hL : L = 2 ^ m) (hm : 0 < m) (hμ : μ ≠ 0)
    (hk : Koe (Q l)^[m] z μ δ Λ) (ht : Tail E L z n) :
    InjOn (H E L n μ Λ) {w | 0 < w.re} := by
  intro w hw w' hw' heq
  have hL0 : 0 < L := hL ▸ by positivity
  have hL1 : (1 : ℝ) < L := by rw [hL]; exact_mod_cast Nat.one_lt_two_pow hm.ne'
  obtain ⟨N, hN⟩ := H_spec hE hL hk ht (lt_min hw hw') (max ‖w‖ ‖w'‖)
  obtain ⟨M, hM⟩ := pow_unbounded_of_one_lt ‖w - w'‖ hL1
  have h1 : ‖w - w'‖ < (L : ℝ) ^ (N + M) :=
    hM.trans_le (pow_le_pow_right₀ hL1.le (by omega))
  obtain ⟨h2, h3⟩ := hN (N + M) (by omega) w (min_le_left _ _) (le_max_left _ _)
  obtain ⟨h4, h5⟩ := hN (N + M) (by omega) w' (min_le_right _ _) (le_max_right _ _)
  rw [h3, h5] at heq
  have h6 := hk.inj h2 h4 (mul_left_cancel₀ (pow_ne_zero _ hμ) heq)
  obtain ⟨p, hp⟩ := (A_eq_iff hE hL0 _ hw hw').1 h6
  by_cases hp0 : p = 0
  · rw [hp0] at hp; exact sub_eq_zero.1 (by simpa using hp)
  · exfalso
    have h7 : ‖w - w'‖ = 2 * Real.pi * |(p : ℝ)| * (L : ℝ) ^ (N + M) := by
      rw [hp]; simp [abs_of_pos Real.pi_pos]
    have h8 : (1 : ℝ) ≤ |(p : ℝ)| := by exact_mod_cast Int.one_le_abs hp0
    have h9 : 1 ≤ 2 * Real.pi * |(p : ℝ)| := by nlinarith [Real.pi_gt_three]
    have h10 := mul_le_mul_of_nonneg_right h9 (show 0 ≤ (L : ℝ) ^ (N + M) by positivity)
    linarith

/-- `H` does not vanish. -/
private theorem H_ne_zero (hE : Bott l E) (hL : L = 2 ^ m) (hz : z ∈ K l) (hμ : μ ≠ 0)
    (hk : Koe (Q l)^[m] z μ δ Λ) (ht : Tail E L z n) {w : ℂ} (hw : 0 < w.re) :
    H E L n μ Λ w ≠ 0 := by
  have hL0 : 0 < L := hL ▸ by positivity
  obtain ⟨N, hN⟩ := H_spec hE hL hk ht hw ‖w‖
  obtain ⟨h1, h2⟩ := hN N le_rfl w le_rfl le_rfl
  rw [h2]
  refine mul_ne_zero (pow_ne_zero _ hμ) (norm_pos_iff.1 ?_)
  refine lt_of_lt_of_le (half_pos (norm_pos_iff.2 (sub_ne_zero.2 fun h => ?_))) (hk.lower _ h1)
  exact hE.notMem _ (pt_pos hL0 N hw) (h ▸ hz)

/-- Preimages of a bounded set have bounded real part. -/
private theorem exists_re_bound (hE : Bott l E) (z : ℂ) (δ : ℝ) :
    ∃ M : ℝ, ∀ w, 0 < w.re → E w ∈ ball z δ → w.re ≤ M := by
  obtain ⟨M, hM⟩ := hE.growth
  refine ⟨M + (δ + ‖z‖), fun w hw hwz => ?_⟩
  have h1 := norm_sub_norm_le (exp w) (E w)
  rw [norm_sub_rev, norm_exp] at h1
  have h2 := norm_sub_norm_le (E w) z
  have h3 := mem_ball_iff_norm.1 hwz
  have h4 := hM w hw
  linarith [Real.add_one_le_exp w.re]

/-- `H` grows at least like a power along the points `L ^ j`. -/
private theorem H_growth (hE : Bott l E) (hL : L = 2 ^ m) (hm : 0 < m) (hz : (Q l)^[m] z = z)
    (hμ : 1 < ‖μ‖) (hk : Koe (Q l)^[m] z μ δ Λ) (ht : Tail E L z n) :
    ∃ (c : ℝ) (s : ℕ), 0 < c ∧
      ∀ j ≥ s, c * ‖μ‖ ^ j ≤ ‖H E L n μ Λ (((L : ℝ) ^ j : ℝ) : ℂ)‖ := by
  have hL0 : 0 < L := hL ▸ by positivity
  have hL1 : (1 : ℝ) < L := by rw [hL]; exact_mod_cast Nat.one_lt_two_pow hm.ne'
  have hμ0 : 0 < ‖μ‖ := by linarith
  obtain ⟨M, hM⟩ := exists_re_bound hE z δ
  obtain ⟨s, hs⟩ := pow_unbounded_of_one_lt M hL1
  obtain ⟨d, hd0, hd⟩ : ∃ d > 0, ∀ y ∈ ball z d, (Q l)^[m] y ∈ ball z δ := by
    have h1 := (continuous_iter l m).continuousAt (x := z)
    rw [ContinuousAt, hz] at h1
    exact Metric.eventually_nhds_iff_ball.1 (h1.eventually (ball_mem_nhds z hk.pos))
  refine ⟨d / 2 / ‖μ‖ ^ s, s, by positivity, fun j hj => ?_⟩
  have hw : 0 < ((((L : ℝ) ^ j : ℝ) : ℂ)).re := by rw [ofReal_re]; positivity
  obtain ⟨w, hwj⟩ : ∃ w : ℂ, w = (((L : ℝ) ^ j : ℝ) : ℂ) := ⟨_, rfl⟩
  have hwre : w.re = (L : ℝ) ^ j := by rw [hwj, ofReal_re]
  rw [← hwj] at hw ⊢
  have hex : ∃ N, ∀ N' ≥ N, A E L n N' w ∈ ball z δ := by
    obtain ⟨N, hN⟩ := H_spec hE hL hk ht hw ‖w‖
    exact ⟨N, fun N' hN' => (hN N' hN' w le_rfl le_rfl).1⟩
  classical
  obtain ⟨N, hN, hmin⟩ : ∃ N, (∀ N' ≥ N, A E L n N' w ∈ ball z δ) ∧
      ∀ N₁ < N, ¬ ∀ N' ≥ N₁, A E L n N' w ∈ ball z δ :=
    ⟨Nat.find hex, Nat.find_spec hex, fun _ h => Nat.find_min hex h⟩
  have h2 : w.re ≤ M * (L : ℝ) ^ N := by
    have := hM _ (pt_pos hL0 N hw) (hN N le_rfl)
    rwa [pt_re, div_le_iff₀ (by positivity)] at this
  have h3 : j < s + N := by
    have h4 : (L : ℝ) ^ j < (L : ℝ) ^ (s + N) := by
      rw [← hwre, pow_add]
      exact h2.trans_lt (mul_lt_mul_of_pos_right hs (by positivity))
    exact (pow_lt_pow_iff_right₀ hL1).1 h4
  obtain ⟨N₁, rfl⟩ : ∃ N₁, N = N₁ + 1 := Nat.exists_eq_succ_of_ne_zero (by omega)
  have h5 : A E L n N₁ w ∉ ball z δ := fun h => hmin N₁ (by omega) fun N' hN' => by
    rcases hN'.eq_or_lt with h' | h'
    · exact h' ▸ h
    · exact hN N' h'
  have h6 : d ≤ ‖A E L n (N₁ + 1) w - z‖ := by
    by_contra! h
    exact h5 (A_step hE hL ht.dvd N₁ hw ▸ hd _ (mem_ball_iff_norm.2 h))
  have h7 := hk.lower _ (hN _ le_rfl)
  rw [H_eq hE hL hk ht hw hN, norm_mul, norm_pow, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  calc d / 2 * ‖μ‖ ^ j ≤ d / 2 * ‖μ‖ ^ (s + (N₁ + 1)) := by
        have := pow_le_pow_right₀ hμ.le h3.le
        gcongr
    _ = ‖μ‖ ^ (N₁ + 1) * (d / 2) * ‖μ‖ ^ s := by rw [pow_add]; ring
    _ ≤ _ := by gcongr; linarith

end Cr.Land
end

/-! ### Invariance of the limit map under a power of the multiplier -/

section

open Set Metric Filter Topology Complex

namespace Cr.Land

/-- A sequence of exponential growth `q` has infinitely many steps with ratio above `t < q`. -/
private theorem exists_big_step {u : ℕ → ℝ} {c q t : ℝ} {s : ℕ} (hc : 0 < c) (ht : 1 < t)
    (htq : t < q)
    (h : ∀ j ≥ s, c * q ^ j ≤ u j) (J : ℕ) : ∃ j ≥ J, t * u j < u (j + 1) := by
  by_contra! hcon
  have ht0 : 0 < t := by linarith
  have hq0 : 0 < q := by linarith
  have h1 : ∀ i, u (J + i) ≤ t ^ i * u J := fun i => by
    induction i with
    | zero => simp
    | succ i ih =>
      refine (hcon (J + i) (by omega)).trans ?_
      rw [pow_succ', mul_assoc]
      exact mul_le_mul_of_nonneg_left ih ht0.le
  have h3 : 1 < q / t := (one_lt_div ht0).2 htq
  obtain ⟨i, hi⟩ := pow_unbounded_of_one_lt (u J / (c * q ^ J)) h3
  have h4 : u J / (c * q ^ J) < (q / t) ^ (i + s) :=
    hi.trans_le (pow_le_pow_right₀ h3.le (by omega))
  have h5 := (h (J + (i + s)) (by omega)).trans (h1 (i + s))
  rw [div_lt_iff₀ (by positivity), div_pow] at h4
  have h6 := mul_lt_mul_of_pos_left h4 (pow_pos ht0 (i + s))
  have h7 : t ^ (i + s) * (q ^ (i + s) / t ^ (i + s) * (c * q ^ J)) = c * q ^ (J + (i + s)) := by
    rw [pow_add q J]; field_simp
  linarith

/-- If a set contains relatively large discs around infinitely many points of a sequence going
to infinity, one of these points is a rescaling of a point of the set. -/
private theorem exists_rescale {a : ℕ → ℂ} {V : Set ℂ} {μ : ℂ} {ε : ℝ} (hμ : 1 < ‖μ‖) (hε : 0 < ε)
    (ha0 : ∀ j, a j ≠ 0) (ha : Tendsto (fun j => ‖a j‖) atTop atTop)
    (hV : ∀ J, ∃ j ≥ J, ball (a j) (ε * ‖a j‖) ⊆ V) :
    ∃ (k j : ℕ) (v : ℂ), 0 < k ∧ v ∈ V ∧ a j = μ ^ k * v := by
  have hμ0 : μ ≠ 0 := norm_pos_iff.1 (by linarith)
  have hμp : 0 < ‖μ‖ := by linarith
  obtain ⟨φ, hφ, hφV⟩ := extraction_of_frequently_atTop (frequently_atTop.2 hV)
  choose κ hκ using fun i => exists_mem_Ico_zpow (norm_pos_iff.2 (ha0 (φ i))) hμ
  have hb : ∀ i, a (φ i) / μ ^ κ i ∈ closedBall (0 : ℂ) ‖μ‖ := fun i => by
    rw [mem_closedBall_zero_iff, norm_div, norm_zpow, div_le_iff₀ (zpow_pos hμp _)]
    have := (hκ i).2.le
    rwa [zpow_add_one₀ hμp.ne', mul_comm] at this
  obtain ⟨b, -, ψ, hψ, hψb⟩ := (isCompact_closedBall (0 : ℂ) ‖μ‖).tendsto_subseq hb
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff'.1 hψb.cauchySeq ε hε
  have h1 : Tendsto (fun i => ‖a (φ (ψ i))‖) atTop atTop :=
    ha.comp (hφ.tendsto_atTop.comp hψ.tendsto_atTop)
  obtain ⟨i, hiN, hi⟩ := ((eventually_ge_atTop N).and
    (h1.eventually_ge_atTop (‖μ‖ ^ (κ (ψ N) + 1)))).exists
  have h2 : κ (ψ N) < κ (ψ i) := by
    have := (zpow_lt_zpow_iff_right₀ hμ).1 (hi.trans_lt (hκ (ψ i)).2)
    omega
  obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.2 h2.le)
  have h3 : μ ^ κ (ψ i) = μ ^ k * μ ^ κ (ψ N) := by
    rw [← zpow_natCast, ← zpow_add₀ hμ0]; congr 1; omega
  refine ⟨k, φ (ψ i), a (φ (ψ i)) / μ ^ κ (ψ i) * μ ^ κ (ψ N), by omega, hφV (ψ N) ?_, ?_⟩
  · have h4 := hN i hiN
    simp only [Function.comp, dist_eq_norm] at h4
    have h5 : a (φ (ψ i)) / μ ^ κ (ψ i) * μ ^ κ (ψ N) - a (φ (ψ N)) =
        (a (φ (ψ i)) / μ ^ κ (ψ i) - a (φ (ψ N)) / μ ^ κ (ψ N)) * μ ^ κ (ψ N) := by
      rw [sub_mul, div_mul_cancel₀ (a (φ (ψ N))) (zpow_ne_zero _ hμ0)]
    rw [mem_ball_iff_norm, h5, norm_mul, norm_zpow]
    exact mul_lt_mul h4 (hκ (ψ N)).1 (zpow_pos hμp _) hε.le
  · rw [mul_left_comm, ← h3, div_mul_cancel₀ _ (zpow_ne_zero _ hμ0)]

/-- Growth of a univalent function on the right half plane between `x` and `L x`. -/
private theorem half_growth {h : ℂ → ℂ} (hd : DifferentiableOn ℂ h {w | 0 < w.re})
    (hi : InjOn h {w | 0 < w.re}) (h0 : ∀ w, 0 < w.re → h w ≠ 0) {x y : ℝ} (hx : 0 < x)
    (hxy : x ≤ y) : ‖h y - h x‖ ≤
      (Real.exp (4 * (y - x) / x) - 1) * infDist (h x) (h '' {w | 0 < w.re})ᶜ := by
  have hH : IsOpen {w : ℂ | 0 < w.re} := isOpen_lt continuous_const continuous_re
  have h1 : ‖(y : ℂ) - x‖ = y - x := by
    rw [← ofReal_sub, norm_real, Real.norm_of_nonneg (by linarith)]
  rw [← h1]
  refine Cr.Grow.growth ⟨0, ?_⟩ (Complex.isOpen_image_of_injOn hH hd hi).isClosed_compl hx
    fun w hw => ?_
  · rintro ⟨w, hw, hw0⟩; exact h0 w hw hw0
  · have h2 : x ≤ w.re :=
      (convex_halfSpace_re_ge x).segment_subset (by simp) (by simpa using hxy) hw
    have h3 : ball w x ⊆ {w | 0 < w.re} := fun v hv => by
      have h4 := (abs_lt.1 ((abs_re_le_norm (w - v)).trans_lt (mem_ball_iff_norm'.1 hv))).2
      rw [sub_re] at h4
      change 0 < v.re
      linarith
    exact ⟨hd.mono h3, hi.mono h3, fun v hv => by
      rw [compl_compl]; exact mem_image_of_mem h (h3 hv)⟩

/-- A univalent function with power growth takes some value and its multiple by `μ ^ k`. -/
private theorem exists_scale {h : ℂ → ℂ} {μ : ℂ} (hμ : 1 < ‖μ‖) {L : ℕ} (hL : 1 < L)
    (hd : DifferentiableOn ℂ h {w | 0 < w.re}) (hi : InjOn h {w | 0 < w.re})
    (h0 : ∀ w, 0 < w.re → h w ≠ 0) {c : ℝ} {s : ℕ} (hc : 0 < c)
    (hg : ∀ j ≥ s, c * ‖μ‖ ^ j ≤ ‖h (((L : ℝ) ^ j : ℝ) : ℂ)‖) :
    ∃ (k : ℕ) (w₁ w₂ : ℂ), 0 < k ∧ 0 < w₁.re ∧ 0 < w₂.re ∧ h w₁ = μ ^ k * h w₂ := by
  have hL1 : (1 : ℝ) < L := by exact_mod_cast hL
  have hpos : ∀ j : ℕ, 0 < (L : ℝ) ^ j := fun j => pow_pos (by linarith) j
  obtain ⟨C, hC⟩ : ∃ C, C = Real.exp (4 * (L - 1)) - 1 := ⟨_, rfl⟩
  have hC0 : 0 < C := by
    rw [hC, sub_pos, Real.one_lt_exp_iff]; linarith
  obtain ⟨t, ht1, ht2⟩ := exists_between hμ
  have hV : ∀ J, ∃ j ≥ J, ball (h (((L : ℝ) ^ j : ℝ) : ℂ))
      ((t - 1) / C * ‖h (((L : ℝ) ^ j : ℝ) : ℂ)‖) ⊆ h '' {w | 0 < w.re} := fun J => by
    obtain ⟨j, hj, hjt⟩ := exists_big_step hc ht1 ht2 hg J
    refine ⟨j, hj, ?_⟩
    have h1 := half_growth hd hi h0 (hpos j) (pow_le_pow_right₀ hL1.le j.le_succ)
    have h2 : 4 * ((L : ℝ) ^ (j + 1) - (L : ℝ) ^ j) / (L : ℝ) ^ j = 4 * (L - 1) := by
      have := (hpos j).ne'
      rw [pow_succ]; field_simp
    rw [h2, ← hC] at h1
    have h3 := norm_sub_norm_le (h (((L : ℝ) ^ (j + 1) : ℝ) : ℂ)) (h (((L : ℝ) ^ j : ℝ) : ℂ))
    refine (ball_subset_ball ?_).trans
      (ball_infDist_subset_compl.trans_eq (compl_compl (h '' {w | 0 < w.re})))
    rw [div_mul_eq_mul_div, div_le_iff₀ hC0]
    linarith
  have hinf : Tendsto (fun j : ℕ => ‖h (((L : ℝ) ^ j : ℝ) : ℂ)‖) atTop atTop := by
    refine tendsto_atTop_mono' atTop ((eventually_ge_atTop s).mono hg) ?_
    exact (tendsto_pow_atTop_atTop_of_one_lt hμ).const_mul_atTop hc
  obtain ⟨k, j, v, hk, ⟨w, hw, rfl⟩, hv⟩ := exists_rescale hμ (div_pos (sub_pos.2 ht1) hC0)
    (fun j => h0 _ (by rw [ofReal_re]; exact hpos j)) hinf hV
  exact ⟨k, _, w, hk, by rw [ofReal_re]; exact hpos j, hw, hv⟩

end Cr.Land
end

/-! ### Periodic rays land at repelling periodic points -/

section

open Set Metric Filter Topology Complex

namespace Cr.Land

variable {l : ℂ} {E : ℂ → ℂ} {z μ : ℂ} {m L : ℕ} {δ : ℝ} {Λ : ℂ → ℂ} {n : ℕ → ℤ}

/-- The tail is invariant under an affine map of the integers. -/
private theorem exists_shift (hE : Bott l E) (hL : L = 2 ^ m) (hμ : μ ≠ 0)
    (hk : Koe (Q l)^[m] z μ δ Λ) (ht : Tail E L z n) {k : ℕ} {w₁ w₂ : ℂ} (hw₁ : 0 < w₁.re)
    (hw₂ : 0 < w₂.re) (h : H E L n μ Λ w₁ = μ ^ k * H E L n μ Λ w₂) :
    ∃ (n₀ : ℤ) (N₀ : ℕ), ∀ N ≥ N₀, ∃ p : ℤ,
      n (N + k) = (L : ℤ) ^ k * n N - n₀ + p * (L : ℤ) ^ (N + k) := by
  have hL0 : 0 < L := hL ▸ by positivity
  have hLc : (L : ℂ) ≠ 0 := by exact_mod_cast hL0.ne'
  obtain ⟨N₁, h1⟩ := H_spec hE hL hk ht hw₁ ‖w₁‖
  obtain ⟨N₂, h2⟩ := H_spec hE hL hk ht hw₂ ‖w₂‖
  have key : ∀ N ≥ max N₁ N₂, ∃ p : ℤ, w₁ - (L : ℂ) ^ k * w₂ = 2 * Real.pi * I *
      (((L : ℤ) ^ k * n N - n (N + k) + p * (L : ℤ) ^ (N + k) : ℤ) : ℂ) := fun N hN => by
    obtain ⟨h3, h4⟩ := h1 (N + k) (by omega) w₁ le_rfl le_rfl
    obtain ⟨h5, h6⟩ := h2 N (by omega) w₂ le_rfl le_rfl
    rw [h4, h6, pow_add, mul_comm (μ ^ N), mul_assoc] at h
    have h7 := hk.inj h3 h5
      (mul_left_cancel₀ (pow_ne_zero N hμ) (mul_left_cancel₀ (pow_ne_zero k hμ) h))
    obtain ⟨p, hp⟩ := (hE.eq_iff _ _ (pt_pos hL0 _ hw₁) (pt_pos hL0 _ hw₂)).1 h7
    refine ⟨p, ?_⟩
    unfold pt at hp
    rw [pow_add] at hp
    field_simp at hp
    push_cast
    rw [pow_add]
    linear_combination hp
  obtain ⟨p₀, hp₀⟩ := key _ le_rfl
  refine ⟨(L : ℤ) ^ k * n (max N₁ N₂) - n (max N₁ N₂ + k) +
    p₀ * (L : ℤ) ^ (max N₁ N₂ + k), max N₁ N₂, fun N hN => ?_⟩
  obtain ⟨p, hp⟩ := key N hN
  have h8 := int_of_two_pi (hp.symm.trans hp₀)
  exact ⟨p, by rw [← h8]; ring⟩

/-- Later integers of a tail are congruent to earlier ones. -/
private theorem dvd_add (hd : ∀ N, (L : ℤ) ^ N ∣ n (N + 1) - n N) (N k : ℕ) :
    (L : ℤ) ^ N ∣ n (N + k) - n N := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 := (pow_dvd_pow (L : ℤ) (Nat.le_add_right N k)).trans (hd (N + k))
    have h2 := _root_.dvd_add h1 ih
    rwa [sub_add_sub_cancel] at h2

/-- Along an arithmetic progression of levels the tail lies on one ray. -/
private theorem angle_const (hL0 : 0 < L) {k N₀ : ℕ} {n₀ : ℤ} {t : ℝ}
    (ht : t - n₀ = (L : ℝ) ^ k * t)
    (h : ∀ N ≥ N₀, ∃ p : ℤ, n (N + k) = (L : ℤ) ^ k * n N - n₀ + p * (L : ℤ) ^ (N + k)) (j : ℕ) :
    ∃ p : ℤ, (t + n (N₀ + k * j)) / (L : ℝ) ^ (N₀ + k * j) =
      (t + n N₀) / (L : ℝ) ^ N₀ + p := by
  have hLc : (L : ℝ) ≠ 0 := by exact_mod_cast hL0.ne'
  induction j with
  | zero => exact ⟨0, by simp⟩
  | succ j ih =>
    obtain ⟨p, hp⟩ := ih
    obtain ⟨p', hp'⟩ := h (N₀ + k * j) (by omega)
    refine ⟨p + p', ?_⟩
    have h1 : N₀ + k * (j + 1) = N₀ + k * j + k := by ring
    have h2 : t + (n (N₀ + k * j + k) : ℝ) =
        (L : ℝ) ^ k * (t + n (N₀ + k * j)) + p' * (L : ℝ) ^ (N₀ + k * j + k) := by
      rw [hp']; push_cast; linear_combination ht
    push_cast
    rw [← add_assoc, ← hp, h1, h2, pow_add]
    field_simp

/-- The real part of a point given by its coordinates. -/
private theorem re_ray (a b : ℝ) : ((a : ℂ) + (b : ℂ) * I).re = a := by simp

/-- The tail at a point of the invariant ray. -/
private theorem A_ray (hE : Bott l E) (hL0 : 0 < L) {k N₀ : ℕ} {n₀ : ℤ} {t : ℝ}
    (ht : t - n₀ = (L : ℝ) ^ k * t)
    (h : ∀ N ≥ N₀, ∃ p : ℤ, n (N + k) = (L : ℤ) ^ k * n N - n₀ + p * (L : ℤ) ^ (N + k)) (j : ℕ)
    {x : ℝ} (hx : 0 < x) : A E L n (N₀ + k * j) (((x * (L : ℝ) ^ (N₀ + k * j) : ℝ) : ℂ) +
      ((2 * Real.pi * t : ℝ) : ℂ) * I) =
        E (x + ((2 * Real.pi * ((t + n N₀) / (L : ℝ) ^ N₀) : ℝ) : ℂ) * I) := by
  have hLc : (L : ℂ) ≠ 0 := by exact_mod_cast hL0.ne'
  obtain ⟨p, hp⟩ := angle_const hL0 ht h j
  unfold A
  refine (hE.eq_iff _ _ (pt_pos hL0 _ ?_) (by rwa [re_ray])).2 ⟨p, ?_⟩
  · rw [re_ray]; positivity
  · have h1 : ((t + n N₀) / (L : ℝ) ^ N₀ : ℝ) =
        (t + n (N₀ + k * j)) / (L : ℝ) ^ (N₀ + k * j) - p := by linarith
    rw [h1]
    unfold pt
    push_cast
    field_simp
    ring

/-- The invariant ray lands at `z`. -/
private theorem ray_tendsto (hE : Bott l E) (hL1 : 1 < L) {k N₀ : ℕ} (hk : 0 < k) {n₀ : ℤ} {t : ℝ}
    (hT : Tail E L z n) (ht : t - n₀ = (L : ℝ) ^ k * t)
    (h : ∀ N ≥ N₀, ∃ p : ℤ, n (N + k) = (L : ℤ) ^ k * n N - n₀ + p * (L : ℤ) ^ (N + k)) :
    Tendsto (fun x : ℝ => E (x + ((2 * Real.pi * ((t + n N₀) / (L : ℝ) ^ N₀) : ℝ) : ℂ) * I))
      (𝓝[>] 0) (𝓝 z) := by
  have hL : (1 : ℝ) < L := by exact_mod_cast hL1
  have hq : 1 < (L : ℝ) ^ k := one_lt_pow₀ hL hk.ne'
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨N₁, hN₁⟩ := hT.conv 1 ((L : ℝ) ^ k + ‖((2 * Real.pi * t : ℝ) : ℂ) * I‖) ε one_pos hε
  have h0 : 0 < ((L : ℝ) ^ (N₀ + k * N₁))⁻¹ := by positivity
  filter_upwards [Ioo_mem_nhdsGT h0] with x hx
  have hx0 : 0 < x := hx.1
  have h1 : 1 ≤ (x * (L : ℝ) ^ N₀)⁻¹ ∧ ((L : ℝ) ^ k) ^ N₁ < (x * (L : ℝ) ^ N₀)⁻¹ := by
    have h2 : x * (L : ℝ) ^ (N₀ + k * N₁) < 1 := by
      have := hx.2; rwa [lt_inv_comm₀ hx0 (by positivity), ← one_div, lt_div_iff₀' hx0] at this
    have h3 : ((L : ℝ) ^ k) ^ N₁ < (x * (L : ℝ) ^ N₀)⁻¹ := by
      rw [← one_div, lt_div_iff₀ (by positivity), ← pow_mul]
      calc _ = x * (L : ℝ) ^ (N₀ + k * N₁) := by rw [pow_add]; ring
        _ < 1 := h2
    exact ⟨(one_le_pow₀ hq.le).trans h3.le, h3⟩
  obtain ⟨i, hi1, hi2⟩ := exists_nat_pow_near h1.1 hq
  have hiN : N₁ < i + 1 := (pow_lt_pow_iff_right₀ hq).1 (h1.2.trans hi2)
  have hxN : 0 < x * (L : ℝ) ^ N₀ := by positivity
  have h4 : x * (L : ℝ) ^ (N₀ + k * (i + 1)) = x * (L : ℝ) ^ N₀ * ((L : ℝ) ^ k) ^ (i + 1) := by
    rw [pow_add, pow_mul]; ring
  have h5 : 1 ≤ x * (L : ℝ) ^ (N₀ + k * (i + 1)) := by
    rw [h4]; rw [← one_div, div_lt_iff₀' hxN] at hi2; exact hi2.le
  have h6 : x * (L : ℝ) ^ (N₀ + k * (i + 1)) ≤ (L : ℝ) ^ k := by
    rw [h4, pow_succ, ← mul_assoc]
    rw [← one_div, le_div_iff₀' hxN] at hi1
    exact mul_le_of_le_one_left (by positivity) hi1
  rw [dist_eq_norm, ← A_ray hE (by omega) ht h (i + 1) hx0]
  refine hN₁ _ ?_ _ (by rwa [re_ray]) ((norm_add_le _ _).trans ?_)
  · have : i + 1 ≤ k * (i + 1) := Nat.le_mul_of_pos_left _ hk
    omega
  · rw [norm_real, Real.norm_of_nonneg (by linarith)]
    linarith

/-- The angle of the invariant ray is periodic under multiplication by `L ^ k`. -/
private theorem angle_periodic (hL0 : 0 < L) (hd : ∀ N, (L : ℤ) ^ N ∣ n (N + 1) - n N) {k N₀ : ℕ}
    {n₀ : ℤ} {t : ℝ} (ht : t - n₀ = (L : ℝ) ^ k * t)
    (h : ∀ N ≥ N₀, ∃ p : ℤ, n (N + k) = (L : ℤ) ^ k * n N - n₀ + p * (L : ℤ) ^ (N + k)) :
    ∃ p : ℤ, (L : ℝ) ^ k * ((t + n N₀) / (L : ℝ) ^ N₀) = (t + n N₀) / (L : ℝ) ^ N₀ + p := by
  have hLc : (L : ℝ) ≠ 0 := by exact_mod_cast hL0.ne'
  obtain ⟨p, hp⟩ := h N₀ le_rfl
  obtain ⟨r, hr⟩ := dvd_add hd N₀ k
  refine ⟨r - p * (L : ℤ) ^ k, ?_⟩
  have h1 : ((L : ℝ) ^ k - 1) * n N₀ - n₀ = (L : ℝ) ^ N₀ * (r - p * (L : ℝ) ^ k) := by
    have h2 : ((L : ℤ) ^ k - 1) * n N₀ - n₀ = (L : ℤ) ^ N₀ * (r - p * (L : ℤ) ^ k) := by
      rw [mul_sub, ← hr, hp, pow_add]; ring
    exact_mod_cast h2
  push_cast
  field_simp
  linear_combination h1 - ht

/-- A3: a repelling periodic point is the landing point of a periodic ray. -/
private theorem periodic_ray {l : ℂ} (hl : ‖l‖ = 1) {E : ℂ → ℂ} (hE : Bott l E) {z : ℂ} {m : ℕ}
    (hm : 0 < m) (hz : (Q l)^[m] z = z) (hrep : 1 < ‖deriv (Q l)^[m] z‖) :
    ∃ (θ : ℝ) (k : ℕ) (n : ℤ), 0 < k ∧ 2 ^ k * θ = θ + 2 * Real.pi * n ∧
      Tendsto (fun x : ℝ => E (x + θ * I)) (𝓝[>] 0) (𝓝 z) := by
  obtain ⟨μ, hμd⟩ : ∃ μ, μ = deriv (Q l)^[m] z := ⟨_, rfl⟩
  obtain ⟨L, hL⟩ : ∃ L, L = 2 ^ m := ⟨_, rfl⟩
  have hL1 : 1 < L := hL ▸ Nat.one_lt_two_pow hm.ne'
  have hL0 : 0 < L := by omega
  rw [← hμd] at hrep
  have hμ0 : μ ≠ 0 := norm_pos_iff.1 (by linarith)
  have hμ : HasDerivAt (Q l)^[m] μ z := hμd ▸ (differentiable_iter l m z).hasDerivAt
  obtain ⟨δ, Λ, hk⟩ := exists_koe (differentiable_iter l m) hz hμ hrep
  obtain ⟨n, hT⟩ := exists_tail hl hE hm hL hz hμ hrep hk
  have hzK : z ∈ K l := mem_K_of_periodic hm hz
  obtain ⟨c, s, hc, hg⟩ := H_growth hE hL hm hz hrep hk hT
  obtain ⟨k, w₁, w₂, hk0, hw₁, hw₂, hw⟩ := exists_scale hrep hL1 (H_diff hE hL hk hT)
    (H_injOn hE hL hm hμ0 hk hT) (fun w hw => H_ne_zero hE hL hzK hμ0 hk hT hw) hc hg
  obtain ⟨n₀, N₀, h⟩ := exists_shift hE hL hμ0 hk hT hw₁ hw₂ hw
  have hq : 1 < (L : ℝ) ^ k := one_lt_pow₀ (by exact_mod_cast hL1) hk0.ne'
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t - n₀ = (L : ℝ) ^ k * t := by
    have : (L : ℝ) ^ k - 1 ≠ 0 := by linarith
    refine ⟨-n₀ / ((L : ℝ) ^ k - 1), ?_⟩
    field_simp
    ring
  obtain ⟨p, hp⟩ := angle_periodic hL0 hT.dvd ht h
  refine ⟨2 * Real.pi * ((t + n N₀) / (L : ℝ) ^ N₀), m * k, p, Nat.mul_pos hm hk0, ?_,
    ray_tendsto hE hL1 hk0 hT ht h⟩
  have h2 : (2 : ℝ) ^ (m * k) = (L : ℝ) ^ k := by rw [hL, pow_mul]; push_cast; rfl
  rw [h2]
  linear_combination 2 * Real.pi * hp

end Cr.Land
end

/-! ### Cycles of the doubling map in a half circle -/

section

open Set Metric Filter Topology Complex

namespace Cr.Cross

/-- Comparison of integers through real multiples of `2 * π`. -/
private theorem int_lt_of_mul {m c : ℤ} (h : 2 * Real.pi * m < 2 * Real.pi * c) : m < c := by
  exact_mod_cast lt_of_mul_lt_mul_left h Real.two_pi_pos.le

/-- Doubling two neighbours of `S`: the first image is the maximum of `S`, or the images are
neighbours again and their distance has doubled. -/
private theorem gap_step {a : ℝ} {S : Set ℝ} {D : ℝ → ℝ}
    (hD : ∀ x, ∃ n : ℤ, D x = 2 * x - 2 * Real.pi * n)
    (hS : S ⊆ Ioo a (a + Real.pi)) (hDS : MapsTo D S S) (hsurj : SurjOn D S S) {x y : ℝ}
    (hx : x ∈ S) (hy : y ∈ S) (hxy : x < y) (hgap : ∀ p ∈ S, x < p → y ≤ p) :
    (∀ p ∈ S, p ≤ D x) ∨ (D y - D x = 2 * (y - x) ∧ ∀ p ∈ S, D x < p → D y ≤ p) := by
  have hp := Real.pi_pos
  obtain ⟨n, hn⟩ := hD x
  obtain ⟨n', hn'⟩ := hD y
  obtain ⟨x1, x2⟩ := hS hx
  obtain ⟨y1, y2⟩ := hS hy
  obtain ⟨u1, u2⟩ := hS (hDS hx)
  obtain ⟨v1, v2⟩ := hS (hDS hy)
  have h1 : n' - n < 2 := int_lt_of_mul (by push_cast; linarith)
  have h2 : -1 < n' - n := int_lt_of_mul (by push_cast; linarith)
  have hcase : ∀ w ∈ S, w ≤ x ∨ y ≤ w := fun w hw =>
    (le_or_gt w x).imp_right (hgap w hw)
  obtain h | h : n' = n ∨ n' = n + 1 := by omega
  · -- the images are neighbours
    subst h
    refine .inr ⟨by linarith, fun p hpS hlt => ?_⟩
    obtain ⟨w, hw, rfl⟩ := hsurj hpS
    obtain ⟨m, hm⟩ := hD w
    obtain ⟨w1, w2⟩ := hS hw
    obtain ⟨p1, p2⟩ := hS hpS
    by_contra hcon
    rcases hcase w hw with h3 | h3
    · have h4 : m < n' := int_lt_of_mul (by linarith)
      have h5 : m + 1 ≤ n' := h4
      have h6 : (m : ℝ) + 1 ≤ n' := by exact_mod_cast h5
      have h7 := mul_le_mul_of_nonneg_left h6 Real.two_pi_pos.le
      linarith
    · have h4 : n' < m := int_lt_of_mul (by linarith)
      have h6 : (n' : ℝ) + 1 ≤ m := by exact_mod_cast h4
      have h7 := mul_le_mul_of_nonneg_left h6 Real.two_pi_pos.le
      linarith
  · -- the first image is the maximum
    subst h
    push_cast at hn'
    refine .inl fun p hpS => ?_
    obtain ⟨w, hw, rfl⟩ := hsurj hpS
    obtain ⟨m, hm⟩ := hD w
    obtain ⟨w1, w2⟩ := hS hw
    obtain ⟨p1, p2⟩ := hS hpS
    by_contra hcon
    rcases hcase w hw with h3 | h3
    · have h4 : m < n := int_lt_of_mul (by linarith)
      have h6 : (m : ℝ) + 1 ≤ n := by exact_mod_cast h4
      have h7 := mul_le_mul_of_nonneg_left h6 Real.two_pi_pos.le
      linarith
    · have h4 : n < m := int_lt_of_mul (by linarith)
      have h6 : (n : ℝ) + 1 ≤ m := by exact_mod_cast h4
      have h7 := mul_le_mul_of_nonneg_left h6 Real.two_pi_pos.le
      linarith

/-- An invariant nonempty subset of a doubling set in an open half circle contains a point that is
not below any other point of the set. -/
private theorem exists_top {a : ℝ} {S C : Set ℝ} {D : ℝ → ℝ}
    (hD : ∀ x, ∃ n : ℤ, D x = 2 * x - 2 * Real.pi * n) (hS : S ⊆ Ioo a (a + Real.pi))
    (hSf : S.Finite) (hDS : MapsTo D S S) (hsurj : SurjOn D S S) (hCS : C ⊆ S) (hC : C.Nonempty)
    (hDC : MapsTo D C C) : ∃ x ∈ C, ∀ p ∈ S, p ≤ x := by
  by_contra hcon
  push Not at hcon
  have hnx : ∀ x ∈ C, ∃ y, IsLeast {y | y ∈ S ∧ x < y} y := fun x hx => by
    have hfin : {y | y ∈ S ∧ x < y}.Finite := hSf.subset fun y hy => hy.1
    exact hfin.isCompact.exists_isLeast (hcon x hx)
  choose! nx hnx using hnx
  obtain ⟨x, hx, hmax⟩ := exists_max_image C (fun x => nx x - x) (hSf.subset hCS) hC
  have h1 := hnx x hx
  have h2 := hnx (D x) (hDC hx)
  rcases gap_step hD hS hDS hsurj (hCS hx) h1.1.1 h1.1.2 fun p hp hlt => h1.2 ⟨hp, hlt⟩ with h | h
  · exact (h _ h2.1.1).not_gt h2.1.2
  · have h3 := h.2 _ h2.1.1 h2.1.2
    have h4 := hmax (D x) (hDC hx)
    have h5 := h1.1.2
    have h6 := h.1
    linarith

/-- The orbit of a periodic point is finite. -/
private theorem orbit_finite {D : ℝ → ℝ} {x : ℝ} {k : ℕ} (hk : 0 < k) (hx : D^[k] x = x) :
    (range fun j => D^[j] x).Finite := by
  refine ((finite_Iio k).image fun j => D^[j] x).subset ?_
  rintro _ ⟨j, rfl⟩
  exact ⟨j % k, Nat.mod_lt _ hk, Function.IsPeriodicPt.iterate_mod_apply hx j⟩

/-- The orbit of a point is invariant. -/
private theorem orbit_mapsTo (D : ℝ → ℝ) (x : ℝ) :
    MapsTo D (range fun j => D^[j] x) (range fun j => D^[j] x) := by
  rintro _ ⟨j, rfl⟩
  exact ⟨j + 1, Function.iterate_succ_apply' D j x⟩

/-- On the orbit of a periodic point the map is onto. -/
private theorem orbit_surjOn {D : ℝ → ℝ} {x : ℝ} {k : ℕ} (hk : 0 < k) (hx : D^[k] x = x) :
    SurjOn D (range fun j => D^[j] x) (range fun j => D^[j] x) := by
  rintro _ ⟨j, rfl⟩
  refine ⟨D^[j + (k - 1)] x, ⟨_, rfl⟩, ?_⟩
  rw [← Function.iterate_succ_apply' D, show (j + (k - 1)).succ = j + k by omega,
    Function.iterate_add_apply, hx]

/-- Two doubling cycles in one open half circle have a common point. -/
private theorem cycles_meet {a : ℝ} {D : ℝ → ℝ} (hD : ∀ x, ∃ n : ℤ, D x = 2 * x - 2 * Real.pi * n)
    {x y : ℝ} {k m : ℕ} (hk : 0 < k) (hm : 0 < m) (hx : D^[k] x = x) (hy : D^[m] y = y)
    (hxa : ∀ j, D^[j] x ∈ Ioo a (a + Real.pi)) (hya : ∀ j, D^[j] y ∈ Ioo a (a + Real.pi)) :
    ∃ i j : ℕ, D^[i] x = D^[j] y := by
  set A := range fun j => D^[j] x with hA
  set B := range fun j => D^[j] y with hB
  have hS : A ∪ B ⊆ Ioo a (a + Real.pi) := by
    rintro _ (⟨j, rfl⟩ | ⟨j, rfl⟩)
    exacts [hxa j, hya j]
  have hf : (A ∪ B).Finite := (orbit_finite hk hx).union (orbit_finite hm hy)
  have hmt : MapsTo D (A ∪ B) (A ∪ B) := (orbit_mapsTo D x).union_union (orbit_mapsTo D y)
  have hsj : SurjOn D (A ∪ B) (A ∪ B) := (orbit_surjOn hk hx).union_union (orbit_surjOn hm hy)
  obtain ⟨_, ⟨i, rfl⟩, hi⟩ := exists_top hD hS hf hmt hsj subset_union_left (range_nonempty _)
    (orbit_mapsTo D x)
  obtain ⟨_, ⟨j, rfl⟩, hj⟩ := exists_top hD hS hf hmt hsj subset_union_right (range_nonempty _)
    (orbit_mapsTo D y)
  exact ⟨i, j, le_antisymm (hj _ (.inl ⟨i, rfl⟩)) (hi _ (.inr ⟨j, rfl⟩))⟩

end Cr.Cross
end

/-! ### Landing rays -/

section

open Set Metric Filter Topology Complex

namespace Cr.Cross

/-- The ray of angle `t` lands at `z`. -/
private def Lands (E : ℂ → ℂ) (t : ℝ) (z : ℂ) : Prop :=
  Tendsto (fun x : ℝ => E (x + t * I)) (𝓝[>] 0) (𝓝 z)

/-- The real part of a point of a ray. -/
private theorem ray_re (x t : ℝ) : ((x : ℂ) + t * I).re = x := by simp

/-- The imaginary part of a point of a ray. -/
private theorem ray_im (x t : ℝ) : ((x : ℂ) + t * I).im = t := by simp

/-- Points with the same image have the same real part and heights equal modulo `2π`. -/
private theorem eq_imp {l : ℂ} {E : ℂ → ℂ} (hE : Bott l E) {w w' : ℂ} (hw : 0 < w.re)
    (hw' : 0 < w'.re)
    (h : E w = E w') : w.re = w'.re ∧ ∃ n : ℤ, w.im - w'.im = 2 * Real.pi * n := by
  obtain ⟨n, hn⟩ := (hE.eq_iff w w' hw hw').1 h
  have h1 := congrArg re hn
  have h2 := congrArg im hn
  simp at h1 h2
  exact ⟨by linarith, n, by linarith⟩

/-- Points whose heights differ by less than `2π`, but differ, have different images. -/
private theorem ne_of_im {l : ℂ} {E : ℂ → ℂ} (hE : Bott l E) {w w' : ℂ} (hw : 0 < w.re)
    (hw' : 0 < w'.re)
    (h1 : w'.im < w.im) (h2 : w.im < w'.im + 2 * Real.pi) : E w ≠ E w' := fun h => by
  obtain ⟨-, n, hn⟩ := eq_imp hE hw hw' h
  have hp := Real.pi_pos
  have a1 : (0 : ℝ) < n := by by_contra hc; nlinarith
  have a2 : (n : ℝ) < 1 := by by_contra hc; nlinarith
  have a3 : 0 < n := by exact_mod_cast a1
  have a4 : n < 1 := by exact_mod_cast a2
  omega

/-- `E` is continuous on the half plane. -/
private theorem continuousOn_E {l : ℂ} {E : ℂ → ℂ} (hE : Bott l E) : ContinuousOn E
    {w | 0 < w.re} :=
  hE.diff.continuousOn

/-- `E` is continuous along a ray. -/
private theorem continuousOn_ray {l : ℂ} {E : ℂ → ℂ} (hE : Bott l E) (t : ℝ) :
    ContinuousOn (fun x : ℝ => E (x + t * I)) (Ioi 0) :=
  (continuousOn_E hE).comp (by fun_prop) fun x hx => by
    simpa only [mem_ofPred_eq, ray_re, mem_Ioi] using hx

/-- Changing the angle by a multiple of `2π` does not change the ray. -/
private theorem lands_shift {l : ℂ} {E : ℂ → ℂ} (hE : Bott l E) {t t' : ℝ} {z : ℂ} {n : ℤ}
    (h : Lands E t z) (ht : t' = t - 2 * Real.pi * n) : Lands E t' z := by
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  refine (hE.eq_iff _ _ (by rw [ray_re]; exact hx) (by rw [ray_re]; exact hx)).2 ⟨n, ?_⟩
  rw [ht]; push_cast; ring

/-- The image of a landing ray lands at the image point. -/
private theorem lands_double {l : ℂ} {E : ℂ → ℂ} (hE : Bott l E) {t : ℝ} {z : ℂ}
    (h : Lands E t z) : Lands E (2 * t) (Q l z) := by
  have h1 : Tendsto (fun x : ℝ => x / 2) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have : Continuous fun x : ℝ => x / 2 := by fun_prop
      simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with x hx
      exact half_pos (mem_Ioi.1 hx)
  refine (((continuous_Q l).tendsto z).comp (h.comp h1)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  have h2 : 0 < (((x / 2 : ℝ) : ℂ) + t * I).re := by rw [ray_re]; exact half_pos (mem_Ioi.1 hx)
  rw [Function.comp_apply, Function.comp_apply, hE.conj _ h2]
  congr 1; push_cast; ring

/-- The opposite ray of a ray that lands at the critical point lands there too. -/
private theorem lands_opposite {l : ℂ} {E : ℂ → ℂ} (hE : Bott l E) {t : ℝ}
    (h : Lands E t (-l / 2)) : Lands E (t + Real.pi) (-l / 2) := by
  have h1 : Tendsto (fun x : ℝ => -l - E (x + t * I)) (𝓝[>] 0) (𝓝 (-l - -l / 2)) :=
    h.const_sub (-l)
  rw [show -l - -l / 2 = -l / 2 by ring] at h1
  refine h1.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  rw [← hE.symm _ (by rw [ray_re]; exact hx)]
  congr 1; push_cast; ring

/-- The critical point is in the filled Julia set. -/
private theorem crit_mem {l : ℂ} {E : ℂ → ℂ} (hE : Bott l E) : -l / 2 ∈ K l := by
  by_contra h
  obtain ⟨w, hw, hwE⟩ := hE.surj _ h
  have h1 := hE.symm w hw
  rw [hwE, show -l - -l / 2 = -l / 2 by ring, ← hwE] at h1
  have hre : (w + Real.pi * I).re = w.re := by simp
  have him : (w + Real.pi * I).im = w.im + Real.pi := by simp
  have hp := Real.pi_pos
  exact ne_of_im hE (hre ▸ hw) hw (by rw [him]; linarith) (by rw [him]; linarith) h1

/-- `E` tends to infinity along a ray. -/
private theorem tendsto_ray {l : ℂ} {E : ℂ → ℂ} (hE : Bott l E) (t : ℝ) :
    Tendsto (fun x : ℝ => ‖E (x + t * I)‖) atTop atTop := by
  obtain ⟨M, hM⟩ := hE.growth
  refine tendsto_atTop_mono' _ ?_ (tendsto_atTop_add_const_right _ (-M) Real.tendsto_exp_atTop)
  filter_upwards [eventually_gt_atTop 0] with x hx
  have h1 := hM (x + t * I) (by rwa [ray_re])
  have h2 : ‖exp ((x : ℂ) + t * I)‖ = Real.exp x := by rw [norm_exp, ray_re]
  have h3 := norm_sub_norm_le (exp ((x : ℂ) + t * I)) (E (x + t * I))
  rw [norm_sub_rev] at h3
  linarith

/-- A ray that lands at a nonzero point stays away from `0`. -/
private theorem ray_away {l : ℂ} {E : ℂ → ℂ} (hE : Bott l E) {t : ℝ} {c : ℂ} (hc : c ≠ 0)
    (h : Lands E t c) : ∃ r > 0, ∀ x : ℝ, 0 < x → r ≤ ‖E (x + t * I)‖ := by
  have hc' : 0 < ‖c‖ := norm_pos_iff.2 hc
  obtain ⟨X, hX⟩ := eventually_atTop.1 ((tendsto_ray hE t).eventually_ge_atTop 1)
  obtain ⟨ε, hε, hεs⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1
    (h.norm.eventually (lt_mem_nhds (half_lt_self hc')))
  rw [mem_Ioi] at hε
  have hsub : Icc ε (max ε X) ⊆ Ioi 0 := fun x hx => hε.trans_le hx.1
  obtain ⟨x₀, hx₀, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 (le_max_left ε X))
    ((continuousOn_ray hE t).mono hsub).norm
  have hpos : 0 < ‖E (x₀ + t * I)‖ := norm_pos_iff.2 fun h0 =>
    hE.notMem (x₀ + t * I) (by rw [ray_re]; exact hsub hx₀) (h0 ▸ zero_mem_K l)
  refine ⟨min (‖c‖ / 2) (min 1 ‖E (x₀ + t * I)‖), by positivity, fun x hx => ?_⟩
  rcases lt_or_ge x ε with h1 | h1
  · exact (min_le_left _ _).trans (hεs ⟨hx, h1⟩).le
  · refine (min_le_right _ _).trans ?_
    rcases le_total X x with h2 | h2
    · exact (min_le_left _ _).trans (hX x h2)
    · exact (min_le_right _ _).trans (hmin ⟨h1, h2.trans (le_max_right _ _)⟩)

/-- A ray that lands in an open ball has points in this ball. -/
private theorem ray_meets {E : ℂ → ℂ} {t r : ℝ} {z : ℂ} (h : Lands E t z)
    (hz : z ∈ ball (0 : ℂ) r) :
    ∃ x : ℝ, 0 < x ∧ E (x + t * I) ∈ ball (0 : ℂ) r :=
  (eventually_mem_nhdsWithin.and (h.eventually (isOpen_ball.mem_nhds hz))).exists

end Cr.Cross
end

/-! ### Two rays at the critical point separate the plane -/

section

open Set Metric Filter Topology Complex

namespace Cr.Cross

open MathlibExt.Dynamics.CubicParameterJordanBoundary

/-- A half strip in the right half plane. -/
private def strip (a b : ℝ) : Set ℂ := {w | 0 < w.re} ∩ ({w | a < w.im} ∩ {w | w.im < b})

/-- The image of a half strip is path connected. -/
private theorem image_strip {l : ℂ} {E : ℂ → ℂ} (hE : Bott l E) {a b : ℝ} (hab : a < b) :
    IsPathConnected (E '' strip a b) := by
  refine IsPathConnected.image' (Convex.isPathConnected ?_ ?_)
    ((continuousOn_E hE).mono inter_subset_left)
  · exact (convex_halfSpace_re_gt 0).inter ((convex_halfSpace_im_gt a).inter
      (convex_halfSpace_im_lt b))
  · obtain ⟨c, h1, h2⟩ := exists_between hab
    exact ⟨(1 : ℝ) + c * I, by simp, by simpa using h1, by simpa using h2⟩

/-- The part of the plane covered by two half strips and a disc. -/
private noncomputable def region (E : ℂ → ℂ) (θ φ r : ℝ) : Set ℂ :=
  E '' strip θ φ ∪ ball 0 r ∪ E '' strip φ (θ + 2 * Real.pi)

/-- The region is path connected when the disc meets the images of both half strips. -/
private theorem region_connected {l : ℂ} {E : ℂ → ℂ} (hE : Bott l E) {θ φ r : ℝ}
    (hφ : φ = θ + Real.pi)
    (hr : 0 < r) {w₁ w₂ : ℂ} (h1 : w₁ ∈ strip θ φ) (h2 : w₂ ∈ strip φ (θ + 2 * Real.pi))
    (h1r : E w₁ ∈ ball 0 r) (h2r : E w₂ ∈ ball 0 r) : IsPathConnected (region E θ φ r) := by
  have hp := Real.pi_pos
  have hb : IsPathConnected (ball (0 : ℂ) r) := (convex_ball 0 r).isPathConnected ⟨0, by simpa⟩
  refine ((image_strip hE (by linarith)).union hb ⟨_, ⟨w₁, h1, rfl⟩, h1r⟩).union
    (image_strip hE (by linarith)) ⟨_, .inr h2r, ⟨w₂, h2, rfl⟩⟩

/-- The region misses both rays. -/
private theorem region_ne_ray {l : ℂ} {E : ℂ → ℂ} (hE : Bott l E) {θ φ r : ℝ} (hφ : φ = θ + Real.pi)
    (hr1 : ∀ x : ℝ, 0 < x → r ≤ ‖E (x + θ * I)‖) (hr2 : ∀ x : ℝ, 0 < x → r ≤ ‖E (x + φ * I)‖)
    {z : ℂ} (hz : z ∈ region E θ φ r) {x : ℝ} (hx : 0 < x) :
    z ≠ E (x + θ * I) ∧ z ≠ E (x + φ * I) := by
  have hp := Real.pi_pos
  have h1 : 0 < ((x : ℂ) + θ * I).re := by rwa [ray_re]
  have h2 : 0 < ((x : ℂ) + φ * I).re := by rwa [ray_re]
  rcases hz with (⟨w, ⟨hw, hw1, hw2⟩, rfl⟩ | hz) | ⟨w, ⟨hw, hw1, hw2⟩, rfl⟩
  · rw [mem_ofPred_eq] at hw hw1 hw2
    exact ⟨ne_of_im hE hw h1 (by rwa [ray_im]) (by rw [ray_im]; linarith),
      (ne_of_im hE h2 hw (by rwa [ray_im]) (by rw [ray_im]; linarith)).symm⟩
  · rw [mem_ball_zero_iff] at hz
    exact ⟨fun h => (hr1 x hx).not_gt (h ▸ hz), fun h => (hr2 x hx).not_gt (h ▸ hz)⟩
  · rw [mem_ofPred_eq] at hw hw1 hw2
    exact ⟨ne_of_im hE hw h1 (by rw [ray_im]; linarith) (by rwa [ray_im]),
      ne_of_im hE hw h2 (by rwa [ray_im]) (by rw [ray_im]; linarith)⟩

/-- The region misses the landing point. -/
private theorem region_ne_crit {l : ℂ} {E : ℂ → ℂ} (hE : Bott l E) {θ φ r : ℝ} {c : ℂ}
    (hc : c ∈ K l)
    (hrc : r ≤ ‖c‖) {z : ℂ} (hz : z ∈ region E θ φ r) : z ≠ c := by
  rcases hz with (⟨w, ⟨hw, -⟩, rfl⟩ | hz) | ⟨w, ⟨hw, -⟩, rfl⟩
  · exact fun h => hE.notMem w hw (h ▸ hc)
  · rw [mem_ball_zero_iff] at hz
    exact fun h => hrc.not_gt (h ▸ hz)
  · exact fun h => hE.notMem w hw (h ▸ hc)

/-- An initial part of a ray together with its landing point is connected. -/
private theorem ray_insert_connected {l : ℂ} {E : ℂ → ℂ} (hE : Bott l E) {t : ℝ} {c : ℂ}
    (h : Lands E t c) {s : Set ℝ} (hs : IsPreconnected s) (hs0 : s ⊆ Ioi 0) (hsn : s ∈ 𝓝[>] 0) :
    IsPreconnected (insert c ((fun x : ℝ => E (x + t * I)) '' s)) := by
  refine (hs.image _ ((continuousOn_ray hE t).mono hs0)).subset_closure (subset_insert _ _) ?_
  refine insert_subset (mem_closure_of_tendsto h ?_) subset_closure
  filter_upwards [hsn] with x hx
  exact ⟨x, hx, rfl⟩

/-- An outer part of a ray is unbounded. -/
private theorem ray_unbounded {l : ℂ} {E : ℂ → ℂ} (hE : Bott l E) (t b : ℝ) {S : Set ℂ}
    (hS : (fun x : ℝ => E (x + t * I)) '' Ioi b ⊆ S) : ¬ Bornology.IsBounded S := fun hb => by
  obtain ⟨R, hR⟩ := (hb.subset hS).exists_norm_le
  obtain ⟨x, h1, h2⟩ := (((tendsto_ray hE t).eventually_gt_atTop R).and
    (eventually_gt_atTop b)).exists
  exact (hR _ ⟨x, h2, rfl⟩).not_gt h1

/-- `E` around the point `1 + φ * I`, in coordinates centred there. -/
private noncomputable def chart (E : ℂ → ℂ) (φ : ℝ) (ζ : ℂ) : ℂ := E (1 + φ * I + ζ)

/-- The disc of radius `1` around `1 + φ * I` is in the half plane. -/
private theorem chart_re {φ : ℝ} {ζ : ℂ} (h : ζ ∈ ball (0 : ℂ) 1) : 0 < (1 + φ * I + ζ).re := by
  have h1 := (abs_re_le_norm ζ).trans_lt (mem_ball_zero_iff.1 h)
  have h2 := (abs_lt.1 h1).1
  simp; linarith

/-- The chart is holomorphic on the unit disc. -/
private theorem chart_diff {l : ℂ} {E : ℂ → ℂ} (hE : Bott l E) (φ : ℝ) :
    DifferentiableOn ℂ (chart E φ) (ball 0 1) :=
  hE.diff.comp (by fun_prop) fun _ => chart_re

/-- The chart is injective on the unit disc. -/
private theorem chart_inj {l : ℂ} {E : ℂ → ℂ} (hE : Bott l E) (φ : ℝ) :
    InjOn (chart E φ) (ball 0 1) := by
  intro ζ hζ ζ' hζ' h
  obtain ⟨h1, n, hn⟩ := eq_imp hE (chart_re hζ) (chart_re hζ') h
  have h2 := abs_lt.1 ((abs_im_le_norm ζ).trans_lt (mem_ball_zero_iff.1 hζ))
  have h3 := abs_lt.1 ((abs_im_le_norm ζ').trans_lt (mem_ball_zero_iff.1 hζ'))
  have hp := Real.pi_gt_three
  simp only [add_re, add_im, one_re, one_im, mul_re, mul_im, ofReal_re, ofReal_im, I_re, I_im]
    at h1 hn
  have a1 : (n : ℝ) < 1 := by by_contra hc; nlinarith
  have a2 : (-1 : ℝ) < n := by by_contra hc; nlinarith
  have a3 : n < 1 := by exact_mod_cast a1
  have a4 : -1 < n := by exact_mod_cast a2
  have h0 : n = 0 := by omega
  rw [h0, Int.cast_zero, mul_zero] at hn
  exact Complex.ext (by linarith) (by linarith)

/-- Points of the chart on the ray of angle `φ`. -/
private theorem chart_ray (E : ℂ → ℂ) (φ x : ℝ) :
    chart E φ (x * cis 0) = E ((1 + x : ℝ) + φ * I) := by
  unfold chart cis; congr 1; push_cast; simp; ring

/-- The small arc is in the region, apart from its middle point. -/
private theorem arc_mem {E : ℂ → ℂ} {θ φ r s : ℝ} (hφ : φ = θ + Real.pi) (hs : s ∈ Icc (-1 : ℝ) 1)
    (hs0 : s ≠ 0) : chart E φ ((1 / 2 : ℝ) * cis s) ∈ region E θ φ r := by
  have hp := Real.pi_gt_three
  have h1 : (1 + φ * I + (1 / 2 : ℝ) * cis s).re = 1 + Real.cos s / 2 := by
    unfold cis
    rw [add_re, re_ofReal_mul, exp_ofReal_mul_I_re]; simp; ring
  have h2 : (1 + φ * I + (1 / 2 : ℝ) * cis s).im = φ + Real.sin s / 2 := by
    unfold cis
    rw [add_im, im_ofReal_mul, exp_ofReal_mul_I_im]; simp; ring
  have h3 : 0 < (1 + φ * I + (1 / 2 : ℝ) * cis s).re := by
    rw [h1]; linarith [Real.neg_one_le_cos s]
  have h4 := Real.neg_one_le_sin s
  have h5 := Real.sin_le_one s
  rcases lt_or_gt_of_ne hs0 with h | h
  · have h6 := Real.sin_neg_of_neg_of_neg_pi_lt h (by linarith [hs.1])
    refine .inl (.inl ⟨_, ⟨h3, ?_, ?_⟩, rfl⟩) <;> rw [mem_ofPred_eq, h2] <;> linarith
  · have h6 := Real.sin_pos_of_pos_of_lt_pi h (by linarith [hs.2])
    refine .inr ⟨_, ⟨h3, ?_, ?_⟩, rfl⟩ <;> rw [mem_ofPred_eq, h2] <;> linarith

/-- SEPARATION: if the rays of angles `θ` and `θ + π` land at the same point `c` of the filled
Julia set and avoid a disc around `0`, then this disc does not meet the images of both
half strips between the rays. -/
private theorem separation {l : ℂ} {E : ℂ → ℂ} (hE : Bott l E) {θ φ r : ℝ} (hφ : φ = θ + Real.pi)
    {c : ℂ} (hc : c ∈ K l) (hθc : Lands E θ c) (hφc : Lands E φ c) (hrc : r ≤ ‖c‖) (hr : 0 < r)
    (hr1 : ∀ x : ℝ, 0 < x → r ≤ ‖E (x + θ * I)‖) (hr2 : ∀ x : ℝ, 0 < x → r ≤ ‖E (x + φ * I)‖)
    {w₁ w₂ : ℂ} (h1 : w₁ ∈ strip θ φ) (h2 : w₂ ∈ strip φ (θ + 2 * Real.pi))
    (h1r : E w₁ ∈ ball 0 r) (h2r : E w₂ ∈ ball 0 r) : False := by
  have hp := Real.pi_gt_three
  have hW := region_connected hE hφ hr h1 h2 h1r h2r
  have hj := hW.joinedIn _ (arc_mem (E := E) (r := r) hφ (left_mem_Icc.2 (by norm_num))
    (by norm_num)) _ (arc_mem hφ (right_mem_Icc.2 (by norm_num)) (by norm_num))
  set σ := hj.somePath.extend with hσ
  have hσW : σ '' Icc 0 1 ⊆ region E θ φ r := by
    rintro _ ⟨t, ht, rfl⟩
    rw [hσ, Path.extend_apply _ ht]; exact hj.somePath_mem _
  have hσc : Continuous σ := hj.somePath.continuous_extend
  have hmid : chart E φ ((1 / 2 : ℝ) * cis 0) = E ((3 / 2 : ℝ) + φ * I) := by
    rw [chart_ray]; norm_num
  -- the loop
  set T := σ '' Icc 0 1 ∪ (fun s : ℝ => chart E φ ((1 / 2 : ℝ) * cis s)) '' Icc (-1) 1 with hT
  have hball : ∀ s : ℝ, ((1 / 2 : ℝ) : ℂ) * cis s ∈ ball (0 : ℂ) 1 := fun s => by
    rw [mem_ball_zero_iff, norm_mul, norm_cis, norm_real]; norm_num
  have hTc : IsCompact T := (isCompact_Icc.image hσc).union <|
    isCompact_Icc.image_of_continuousOn <| ((chart_diff hE φ).continuousOn.comp
      (continuous_const.mul continuous_cis).continuousOn fun s _ => hball s)
  have hTsub : ∀ z ∈ T, z ∈ region E θ φ r ∨ z = E ((3 / 2 : ℝ) + φ * I) := by
    rintro z (hz | ⟨s, hs, rfl⟩)
    · exact .inl (hσW hz)
    · by_cases h0 : s = 0
      · right; rw [← hmid, h0]
      · exact .inl (arc_mem hφ hs h0)
  have h32 : (0 : ℝ) < 3 / 2 := by norm_num
  have hT1 : ∀ x : ℝ, 0 < x → E (x + θ * I) ∉ T := fun x hx hz => by
    rcases hTsub _ hz with h | h
    · exact (region_ne_ray hE hφ hr1 hr2 h hx).1 rfl
    · exact ne_of_im hE (by rwa [ray_re]) (by rwa [ray_re]) (by rw [ray_im, ray_im]; linarith)
        (by rw [ray_im, ray_im]; linarith) h.symm
  have hT2 : ∀ x : ℝ, 0 < x → x ≠ 3 / 2 → E (x + φ * I) ∉ T := fun x hx hne hz => by
    rcases hTsub _ hz with h | h
    · exact (region_ne_ray hE hφ hr1 hr2 h hx).2 rfl
    · have := (eq_imp hE (by rwa [ray_re]) (by rwa [ray_re]) h).1
      rw [ray_re, ray_re] at this
      exact hne this
  have hT3 : c ∉ T := fun hz => by
    rcases hTsub _ hz with h | h
    · exact region_ne_crit hE hc hrc h rfl
    · exact hE.notMem _ (by rwa [ray_re]) (h ▸ hc)
  -- the two sides of the crossing point
  have hin : ∀ x : ℝ, 0 < x → x < 3 / 2 → HasLogOn T (E (x + φ * I)) := fun x hx hx' => by
    have c1 := ray_insert_connected hE hφc isPreconnected_Ioo (fun x hx => hx.1)
      (Ioo_mem_nhdsGT h32)
    have c2 := ray_insert_connected hE hθc isPreconnected_Ioi subset_rfl self_mem_nhdsWithin
    refine hasLogOn_of_joined hTc (c1.union c (mem_insert _ _) (mem_insert _ _) c2)
      (ray_unbounded hE θ 0 fun z hz => .inr (.inr hz)) (disjoint_left.2 ?_)
      (.inl (.inr ⟨x, ⟨hx, hx'⟩, rfl⟩))
    rintro _ ((rfl | ⟨y, hy, rfl⟩) | (rfl | ⟨y, hy, rfl⟩))
    exacts [hT3, hT2 y hy.1 hy.2.ne, hT3, hT1 y hy]
  have hout : ∀ x : ℝ, 3 / 2 < x → HasLogOn T (E (x + φ * I)) := fun x hx => by
    refine hasLogOn_of_joined hTc (isPreconnected_Ioi.image _ ((continuousOn_ray hE φ).mono
      (Ioi_subset_Ioi h32.le))) (ray_unbounded hE φ (3 / 2) subset_rfl) (disjoint_left.2 ?_)
      ⟨x, hx, rfl⟩
    rintro _ ⟨y, hy, rfl⟩
    exact hT2 y (h32.trans hy) (ne_of_gt hy)
  refine false_of_crossing (ψ := chart E φ) (r := 1) (δ := 1 / 2) (α := -1) (θ := 0) (α' := 1)
    (chart_diff hE φ) (chart_inj hE φ) (fun x hx => ?_) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by linarith) (by linarith) hσc.continuousOn hj.somePath.extend_zero
    hj.somePath.extend_one ?_ ?_
  · exact Complex.deriv_ne_zero_of_injOn isOpen_ball
      (chart_diff hE φ) (chart_inj hE φ) hx
  · rw [hmid]
    exact fun h => (region_ne_ray hE hφ hr1 hr2 (hσW h) h32).2 rfl
  · filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num)] with κ hκ
    rw [chart_ray, chart_ray]
    exact ⟨hin _ (by linarith [hκ.2]) (by linarith [hκ.1]), hout _ (by linarith [hκ.1])⟩

end Cr.Cross
end

/-! ### There are no small cycles -/

section

open Set Metric Filter Topology Complex

namespace Cr.Cross

/-- The doubling map on angles in `[θ, θ + 2π)`. -/
private noncomputable def dbl (θ x : ℝ) : ℝ := toIcoMod Real.two_pi_pos θ (2 * x)

/-- The doubling map is multiplication by two modulo `2π`. -/
private theorem dbl_eq (θ x : ℝ) : ∃ n : ℤ, dbl θ x = 2 * x - 2 * Real.pi * n :=
  ⟨toIcoDiv Real.two_pi_pos θ (2 * x), by
    unfold dbl; rw [toIcoMod, zsmul_eq_mul]; ring⟩

/-- Iterates of the doubling map, modulo `2π`. -/
private theorem dbl_iter (θ x : ℝ) (j : ℕ) : ∃ n : ℤ,
    (dbl θ)^[j] x = 2 ^ j * x - 2 * Real.pi * n := by
  induction j with
  | zero => exact ⟨0, by simp⟩
  | succ j ih =>
    obtain ⟨n, hn⟩ := ih
    obtain ⟨m, hm⟩ := dbl_eq θ ((dbl θ)^[j] x)
    refine ⟨2 * n + m, ?_⟩
    rw [Function.iterate_succ_apply', hm, hn]; push_cast; ring

/-- Two numbers in `[θ, θ + 2π)` that differ by a multiple of `2π` are equal. -/
private theorem eq_of_Ico {θ x y : ℝ} (hx : x ∈ Ico θ (θ + 2 * Real.pi))
    (hy : y ∈ Ico θ (θ + 2 * Real.pi)) {n : ℤ} (h : x = y - 2 * Real.pi * n) : x = y := by
  have h1 : n < 1 := int_lt_of_mul (by push_cast; linarith [hx.1, hy.2])
  have h2 : -1 < n := int_lt_of_mul (by push_cast; linarith [hx.2, hy.1])
  have h0 : n = 0 := by omega
  rw [h, h0]; simp

/-- All iterates of a landing angle land, at the iterates of the landing point. -/
private theorem lands_iter {l : ℂ} {E : ℂ → ℂ} (hE : Bott l E) {θ t : ℝ} {z : ℂ} (h : Lands E t z)
    (j : ℕ) : Lands E ((dbl θ)^[j] t) ((Q l)^[j] z) := by
  induction j with
  | zero => exact h
  | succ j ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    obtain ⟨n, hn⟩ := dbl_eq θ ((dbl θ)^[j] t)
    exact lands_shift hE (lands_double hE ih) hn

/-- A nonzero periodic point is the landing point of a ray whose angle in `[θ, θ + 2π)` is
periodic under doubling. -/
private theorem exists_angle {l : ℂ} (hl : ‖l‖ = 1) {E : ℂ → ℂ} (hE : Bott l E) (θ : ℝ) {z : ℂ}
    {m : ℕ}
    (hm : 0 < m) (hz : (Q l)^[m] z = z) (hrep : 1 < ‖deriv (Q l)^[m] z‖) :
    ∃ (x : ℝ) (k : ℕ), 0 < k ∧ (dbl θ)^[k] x = x ∧ Lands E x z ∧
      ∀ j, (dbl θ)^[j] x ∈ Ico θ (θ + 2 * Real.pi) := by
  obtain ⟨t, k, n, hk, ht, hland⟩ := Cr.Land.periodic_ray hl hE hm hz hrep
  have hx := toIcoMod_mem_Ico Real.two_pi_pos θ t
  have hxt : toIcoMod Real.two_pi_pos θ t =
      t - 2 * Real.pi * (toIcoDiv Real.two_pi_pos θ t : ℤ) := by
    rw [toIcoMod, zsmul_eq_mul]; ring
  set x := toIcoMod Real.two_pi_pos θ t
  have hmem : ∀ j, (dbl θ)^[j] x ∈ Ico θ (θ + 2 * Real.pi) := fun j => by
    cases j with
    | zero => exact hx
    | succ j => rw [Function.iterate_succ_apply']; exact toIcoMod_mem_Ico _ _ _
  obtain ⟨p, hp⟩ := dbl_iter θ x k
  refine ⟨x, k, hk, eq_of_Ico (hmem k) hx
    (n := p - n + (2 ^ k - 1) * toIcoDiv Real.two_pi_pos θ t) ?_, lands_shift hE hland hxt, hmem⟩
  rw [hp, hxt]; push_cast; linear_combination ht

/-- The standing situation: the rays of angles `θ` and `φ = θ + π` land at the point `c` of
the filled Julia set, and these rays and `c` avoid `ball 0 r`. -/
private structure Cut (l : ℂ) (E : ℂ → ℂ) (θ φ r : ℝ) (c : ℂ) : Prop where
  eq : φ = θ + Real.pi
  mem : c ∈ K l
  land₁ : Lands E θ c
  land₂ : Lands E φ c
  le : r ≤ ‖c‖
  pos : 0 < r
  away₁ : ∀ x : ℝ, 0 < x → r ≤ ‖E (x + θ * I)‖
  away₂ : ∀ x : ℝ, 0 < x → r ≤ ‖E (x + φ * I)‖

/-- A ray landing at the critical point gives a cut. -/
private theorem exists_cut {l : ℂ} (hl : ‖l‖ = 1) {E : ℂ → ℂ} (hE : Bott l E) {θ : ℝ}
    (hθ : Lands E θ (-l / 2)) : ∃ r, Cut l E θ (θ + Real.pi) r (-l / 2) := by
  have hc : -l / 2 ≠ 0 := by
    rw [← norm_pos_iff, norm_div, norm_neg, hl]; norm_num
  obtain ⟨r₁, h1, h1'⟩ := ray_away hE hc hθ
  obtain ⟨r₂, h2, h2'⟩ := ray_away hE hc (lands_opposite hE hθ)
  refine ⟨min ‖-l / 2‖ (min r₁ r₂), rfl, crit_mem hE, hθ, lands_opposite hE hθ, min_le_left _ _,
    lt_min (norm_pos_iff.2 hc) (lt_min h1 h2), fun x hx => ?_, fun x hx => ?_⟩
  · exact ((min_le_right _ _).trans (min_le_left _ _)).trans (h1' x hx)
  · exact ((min_le_right _ _).trans (min_le_right _ _)).trans (h2' x hx)

/-- Landing angles of points of the disc are in one of the two open half circles. -/
private theorem cut_side {l : ℂ} {E : ℂ → ℂ} {θ φ r : ℝ} {c : ℂ} (hC : Cut l E θ φ r c) {t : ℝ}
    {z : ℂ}
    (ht : t ∈ Ico θ (θ + 2 * Real.pi)) (h : Lands E t z) (hz : ‖z‖ < r) :
    t ∈ Ioo θ (θ + Real.pi) ∨ t ∈ Ioo φ (φ + Real.pi) := by
  have hzc : z ≠ c := fun he => hC.le.not_gt (he ▸ hz)
  have h1 : t ≠ θ := fun he => hzc (tendsto_nhds_unique h (he ▸ hC.land₁))
  have h2 : t ≠ φ := fun he => hzc (tendsto_nhds_unique h (he ▸ hC.land₂))
  have h3 := hC.eq
  rcases lt_or_gt_of_ne h2 with h4 | h4
  · exact .inl ⟨lt_of_le_of_ne ht.1 h1.symm, h3 ▸ h4⟩
  · exact .inr ⟨h4, by linarith [ht.2]⟩

/-- Landing angles of points of the disc are not in different half circles. -/
private theorem cut_false {l : ℂ} {E : ℂ → ℂ} (hE : Bott l E) {θ φ r : ℝ} {c : ℂ}
    (hC : Cut l E θ φ r c)
    {t s : ℝ} {z w : ℂ} (ht : t ∈ Ioo θ (θ + Real.pi)) (hs : s ∈ Ioo φ (φ + Real.pi))
    (htz : Lands E t z) (hsw : Lands E s w) (hz : ‖z‖ < r) (hw : ‖w‖ < r) : False := by
  obtain ⟨x, hx, hxr⟩ := ray_meets htz (mem_ball_zero_iff.2 hz)
  obtain ⟨y, hy, hyr⟩ := ray_meets hsw (mem_ball_zero_iff.2 hw)
  have h3 := hC.eq
  refine separation hE hC.eq hC.mem hC.land₁ hC.land₂ hC.le hC.pos hC.away₁ hC.away₂
    ⟨?_, ?_, ?_⟩ ⟨?_, ?_, ?_⟩ hxr hyr <;> rw [mem_ofPred_eq]
  · rwa [ray_re]
  · rw [ray_im]; exact ht.1
  · rw [ray_im, h3]; exact ht.2
  · rwa [ray_re]
  · rw [ray_im]; exact hs.1
  · rw [ray_im]; linarith [hs.2]

/-- Two nonzero cycles in the disc have a common point. -/
private theorem cut_cycles {l : ℂ} (hl : ‖l‖ = 1) {E : ℂ → ℂ} (hE : Bott l E)
    (hrep : ∀ (z : ℂ) (m : ℕ), 0 < m → (Q l)^[m] z = z → z ≠ 0 → 1 < ‖deriv (Q l)^[m] z‖)
    {θ φ r : ℝ} {c : ℂ} (hC : Cut l E θ φ r c) {z w : ℂ} {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hz : (Q l)^[m] z = z) (hw : (Q l)^[n] w = w) (hz0 : z ≠ 0) (hw0 : w ≠ 0)
    (hzr : ∀ j, ‖(Q l)^[j] z‖ < r) (hwr : ∀ j, ‖(Q l)^[j] w‖ < r) :
    ∃ i j : ℕ, (Q l)^[i] z = (Q l)^[j] w := by
  obtain ⟨x, k, hk, hx, hxz, hxm⟩ := exists_angle hl hE θ hm hz (hrep z m hm hz hz0)
  obtain ⟨y, k', hk', hy, hyw, hym⟩ := exists_angle hl hE θ hn hw (hrep w n hn hw hw0)
  have hxl := lands_iter hE (θ := θ) hxz
  have hyl := lands_iter hE (θ := θ) hyw
  have hxs := fun j => cut_side hC (hxm j) (hxl j) (hzr j)
  have hys := fun j => cut_side hC (hym j) (hyl j) (hwr j)
  obtain ⟨i, j, hij⟩ : ∃ i j : ℕ, (dbl θ)^[i] x = (dbl θ)^[j] y := by
    rcases hxs 0 with h0 | h0
    · have hy1 := fun j => (hys j).resolve_right fun h =>
        cut_false hE hC h0 h (hxl 0) (hyl j) (hzr 0) (hwr j)
      have hx1 := fun j => (hxs j).resolve_right fun h =>
        cut_false hE hC (hy1 0) h (hyl 0) (hxl j) (hwr 0) (hzr j)
      exact cycles_meet (dbl_eq θ) hk hk' hx hy hx1 hy1
    · have hy1 := fun j => (hys j).resolve_left fun h =>
        cut_false hE hC h h0 (hyl j) (hxl 0) (hwr j) (hzr 0)
      have hx1 := fun j => (hxs j).resolve_left fun h =>
        cut_false hE hC h (hy1 0) (hxl j) (hyl 0) (hzr j) (hwr 0)
      exact cycles_meet (dbl_eq θ) hk hk' hx hy hx1 hy1
  exact ⟨i, j, tendsto_nhds_unique (hxl i) (hij ▸ hyl j)⟩

/-- A4+A5: if a ray lands at the critical point there are no small cycles. -/
private theorem noSmall_of_ray {l : ℂ} (hl : ‖l‖ = 1) {E : ℂ → ℂ} (hE : Bott l E)
    (hrep : ∀ (z : ℂ) (m : ℕ), 0 < m → (Q l)^[m] z = z → z ≠ 0 → 1 < ‖deriv (Q l)^[m] z‖)
    {θ : ℝ} (hθ : Tendsto (fun x : ℝ => E (x + θ * I)) (𝓝[>] 0) (𝓝 (-l / 2))) :
    ∃ r : ℝ, 0 < r ∧ NoSmall l r := by
  obtain ⟨r, hC⟩ := exists_cut hl hE hθ
  by_cases hns : NoSmall l r
  · exact ⟨r, hC.pos, hns⟩
  unfold NoSmall at hns
  push Not at hns
  obtain ⟨z, m, hm, hz, hzr, hz0⟩ := hns
  refine ⟨‖z‖, norm_pos_iff.2 hz0, fun w n hn hw hwr => ?_⟩
  by_contra hw0
  obtain ⟨i, j, hij⟩ := cut_cycles hl hE hrep hC hm hn hz hw hz0 hw0 hzr
    fun j => (hwr j).trans (hzr 0)
  -- `z` is on the orbit of `w`
  have h1 : (Q l)^[(m - i % m) + i] z = z := by
    have h2 : m ∣ (m - i % m) + i := by
      have h3 := Nat.mod_lt i hm
      have h4 := Nat.div_add_mod i m
      exact ⟨i / m + 1, by rw [mul_add, mul_one]; omega⟩
    obtain ⟨q, hq⟩ := h2
    rw [hq]; exact (Function.IsPeriodicPt.mul_const (f := Q l) hz q)
  rw [Function.iterate_add_apply, hij, ← Function.iterate_add_apply] at h1
  exact (hwr _).ne (congrArg norm h1)

end Cr.Cross
end

/-! ### The filled Julia set has no interior; the main argument -/

section

open Set Metric Filter Topology Complex

namespace Cr.Main

/-- Iterates preserve the interior of `K`. -/
private theorem comp_iter {l x : ℂ} (n : ℕ)
    (hx : x ∈ interior (K l)) : (Q l)^[n] x ∈ interior (K l) := by
  induction n with
  | zero => exact hx
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    have : Q l '' interior (K l) ⊆ interior (K l) := by
      apply interior_maximal _ (isOpenMap_Q l _ isOpen_interior)
      rintro _ ⟨w, hw, rfl⟩
      exact Q_mem_K_iff.2 (interior_subset hw)
    exact this ⟨_, ih, rfl⟩

/-- A filled Julia set with a Cremer fixed point at `0` has no interior. -/
private theorem interior_empty {l : ℂ} (hl : ‖l‖ = 1) (hirr : ∀ q : ℕ, 0 < q → l ^ q ≠ 1)
    (hlin : ¬ Lin l) : interior (K l) = ∅ := by
  by_contra hne
  obtain ⟨x, hx⟩ := nonempty_iff_ne_empty.2 hne
  obtain ⟨m, n, hmn, h⟩ := Cr.Sul.no_wandering hl (by simpa using hirr 1 one_pos)
    (Cr.Zero.crit_mem_K hl hirr hlin) hx
  refine Cr.Per.no_periodic hl hirr hlin (comp_iter m hx) (Nat.sub_pos_of_lt hmn) ?_
  rw [← Function.iterate_add_apply, Nat.sub_add_cancel hmn.le, h]

/-- The main argument: no path off the Julia set ends at the critical point. -/
private theorem main {l : ℂ} (hl : ‖l‖ = 1) (hirr : ∀ q : ℕ, 0 < q → l ^ q ≠ 1) (hlin : ¬ Lin l)
    {γ : ℝ → ℂ} (hγ : ContinuousOn γ (Icc 0 1))
    (hγJ : ∀ t ∈ Ico (0 : ℝ) 1, γ t ∉ frontier (K l)) (hγ1 : γ 1 = -l / 2) : False := by
  have hf : frontier (K l) = K l := by
    rw [(isClosed_K hl.le).frontier_eq, interior_empty hl hirr hlin, sdiff_empty]
  rw [hf] at hγJ
  have hc := Cr.Zero.crit_mem_K hl hirr hlin
  obtain ⟨E, hE⟩ := Cr.BottPart.exists_bott hl hc
  obtain ⟨θ, hθ⟩ := Cr.Ray.ray_lands hl hE hc hγ hγJ hγ1
  obtain ⟨r, hr, hns⟩ := Cr.Cross.noSmall_of_ray hl hE
    (fun z m hm hz h0 => Cr.Att.repelling_of_ne_zero hl hm hz h0) hθ
  obtain ⟨C, d, hC, hb⟩ := Cr.Mul.multiplier_bound hl hirr hr hns
  exact hlin (Cr.LinPart.lin_of_noSmall hl hirr hr hns hC hb)

end Cr.Main
end

section

open Complex

/--
Resolved false: Kiwi (Corollary 1.2) proves that the critical point of a quadratic polynomial with a
Cremer periodic point is not accessible from the complement of its Julia set; in particular for
every Cremer parameter `α` the critical point of `P_α` is not accessible. Source: J. Milnor,
Problems on local connectivity, in B. Bielefeld and M. Lyubich (eds.), Problems in holomorphic
dynamics (Stony Brook, 1992), arXiv:math/9205209, Problem 5,
https://www.math.stonybrook.edu/open-problems-dynamical-systems; resolution: J. Kiwi, Non-accessible
critical points of Cremer polynomials, Ergodic Theory Dynam. Systems 20 (2000); arXiv:math/9502235,
Corollary 1.2: the critical point of a quadratic polynomial P with a Cremer periodic point is not
accessible from the complement of the Julia set (from the main
theorem and Yoccoz's result that quadratic Cremer points are approximated by small cycles),
https://doi.org/10.1017/S0143385700000754.
-/
public theorem cremerCriticalPointAccessible_refuted : ¬ cremerCriticalPointAccessible := by
  rintro ⟨α, ⟨hα, hlin⟩, γ, hγ, hγJ, hγ1⟩
  refine Cr.Main.main (l := multiplier α) ?_ ?_ hlin hγ hγJ hγ1
  · rw [multiplier, show (2 * Real.pi * I * α : ℂ) = ((2 * Real.pi * α : ℝ) : ℂ) * I by
      push_cast; ring]
    exact norm_exp_ofReal_mul_I _
  · intro q hq h
    rw [multiplier, ← exp_nat_mul, exp_eq_one_iff] at h
    obtain ⟨n, hn⟩ := h
    have h2 : (q * α : ℝ) = n := by
      have h3 : (2 * Real.pi * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
      have h4 : ((q * α : ℝ) : ℂ) = ((n : ℝ) : ℂ) := by
        push_cast
        exact mul_left_cancel₀ h3 (by linear_combination hn)
      exact_mod_cast h4
    have h5 : Irrational (q * α : ℝ) := hα.natCast_mul hq.ne'
    exact h5 ⟨n, by rw [h2]; simp⟩

end

end MathlibExt.Dynamics.CremerCriticalPointAccessibleAMR52Problem0030Wanted
