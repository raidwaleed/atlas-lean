/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Dynamics.StableUnstableManifolds
public import Mathlib.Analysis.InnerProductSpace.EuclideanDist
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.Topology.Instances.AddCircle.Defs
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Order.Filter.AtTopBot.Group
import Mathlib.Topology.Instances.Int
import Mathlib.Tactic.Linarith

/-!
# The stable projection formula for toral homoclinic points

This module proves a description, credited to Manning and Schmidt, of the points of the
torus $\mathbb T^n$ homoclinic to $0$ under a hyperbolic automorphism $T_A$: they are exactly the
images $\pi(P_s m)$ of the integer vectors $m$ under the projection $P_s$ onto the stable
subspace along the unstable one.

## Main statements

* `toral_homoclinic_iff_stable_projection`: the statement above.

## Implementation notes

* If $T_A^j x \to 0$ as $j \to +\infty$, let $w_j$ be a lift of $T_A^j x$ with coordinates
  in $[-1/2, 1/2]$. Then $w_{j+1} - A w_j$ is an integer vector that tends to $0$, so it is $0$ for
  all large $j$, and $w_J$ is in $S_A$ for some $J$. So $x$ is the image of a vector in $S_A$. If
  also $T_A^{-j} x \to 0$, the same argument for $T_A^{-1}$ gives a vector in $U_A$ with image $x$.
  The difference $m$ of the two is an integer vector.
* A vector in $S_A \cap U_A$ is $0$: a small multiple of it lies in the local stable set and in the
  local unstable set of `stable_unstable_manifolds_exist` for the map $A$ at $0$.
* The proof does not use the hypothesis $n \ge 2$.

## References

* [A. Manning and K. Schmidt, *Common Homoclinic Points of Commuting Toral Automorphisms* (ESI
  Preprint 503 (1997), §1, printed p. 1 (PDF p. 2), display immediately before
  (1.1))][manning1999common] (not read; unverified)
-/

public section

namespace WantedExt.Dynamics.ToralHomoclinicWanted

open Filter
open MathlibExt.Dynamics.StableUnstableManifoldsWanted.Dynamics.StableUnstableManifoldsProblem
open scoped Topology

section Lifts

variable {n : ℕ}

/-- The quotient map from `ℝⁿ` to the torus. -/
private def proj (v : E n) : Fin n → UnitAddCircle := fun i => ((v i : ℝ) : UnitAddCircle)

private lemma proj_add (v w : E n) : proj (v + w) = proj v + proj w := by
  funext i
  exact AddCircle.coe_add _ _ _

private lemma proj_sub (v w : E n) : proj (v - w) = proj v - proj w := by
  funext i
  exact AddCircle.coe_sub _ _ _

/-- The integer vector `m` as a point of `ℝⁿ`. -/
private noncomputable def intVec (m : Fin n → ℤ) : E n := WithLp.toLp 2 fun k => (m k : ℝ)

private lemma proj_eq_zero_iff (v : E n) : proj v = 0 ↔ ∃ m, v = intVec m := by
  constructor
  · intro h
    have h1 : ∀ i, ∃ k : ℤ, (k : ℝ) = v i := fun i => by
      obtain ⟨k, hk⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).1 (congrFun h i)
      exact ⟨k, by simpa using hk⟩
    choose m hm using h1
    exact ⟨m, PiLp.ext fun i => (hm i).symm⟩
  · rintro ⟨m, rfl⟩
    funext i
    exact (AddCircle.coe_eq_zero_iff (1 : ℝ)).2 ⟨m i, by simp [intVec]⟩

private lemma tendsto_proj {u : ℕ → E n} (hu : Tendsto u atTop (𝓝 0)) :
    Tendsto (fun k => proj (u k)) atTop (𝓝 0) := by
  refine tendsto_pi_nhds.2 fun i => ?_
  have h1 : Tendsto (fun k => u k i) atTop (𝓝 0) :=
    ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.tendsto 0).comp hu
  exact ((AddCircle.continuous_mk' (1 : ℝ)).tendsto 0).comp h1

/-- Every point of the torus has a lift whose coordinates have as absolute values the norms of the
coordinates of the point. -/
private lemma exists_small_lift (y : Fin n → UnitAddCircle) :
    ∃ v : E n, proj v = y ∧ ∀ i, |v i| = ‖y i‖ := by
  have h : ∀ i, ∃ r : ℝ, (r : UnitAddCircle) = y i ∧ |r| = ‖y i‖ := fun i => by
    obtain ⟨s, hs⟩ := QuotientAddGroup.mk_surjective (y i)
    refine ⟨s - round s, ?_, ?_⟩
    · rw [← hs, AddCircle.coe_sub, sub_eq_self]
      exact (AddCircle.coe_eq_zero_iff (1 : ℝ)).2 ⟨round s, by simp⟩
    · rw [← hs]
      exact UnitAddCircle.norm_eq.symm
  choose r hr hr' using h
  exact ⟨WithLp.toLp 2 r, funext hr, hr'⟩

private lemma pow_add_apply (G : E n →L[ℝ] E n) (a b : ℕ) (v : E n) :
    (G ^ (a + b)) v = (G ^ a) ((G ^ b) v) := by
  rw [pow_add]
  rfl

private lemma pow_succ_apply (G : E n →L[ℝ] E n) (k : ℕ) (v : E n) :
    (G ^ (k + 1)) v = G ((G ^ k) v) := by
  rw [pow_succ']
  rfl

private lemma pow_succ_apply' (G : E n →L[ℝ] E n) (k : ℕ) (v : E n) :
    (G ^ (k + 1)) v = (G ^ k) (G v) := by
  rw [pow_succ]
  rfl

/-- Let `S` be a permutation of the torus and `L` a continuous linear map with `S (π v) = π (L v)`
for all `v`. If `S^k y → 0` as `k → ∞`, then some `S^J y` has a lift `w` with `L^k w → 0`. -/
private lemma exists_stable_lift {S : Equiv.Perm (Fin n → UnitAddCircle)} {L : E n →L[ℝ] E n}
    (hS : ∀ v, S (proj v) = proj (L v)) {y : Fin n → UnitAddCircle}
    (hy : Tendsto (fun k : ℕ => (S ^ k) y) atTop (𝓝 0)) :
    ∃ (J : ℕ) (w : E n), (S ^ J) y = proj w ∧ Tendsto (fun k : ℕ => (L ^ k) w) atTop (𝓝 0) := by
  choose w hw hwn using fun k : ℕ => exists_small_lift ((S ^ k) y)
  have hw0 : Tendsto w atTop (𝓝 0) := by
    have h1 : Tendsto (fun k => (w k).ofLp) atTop (𝓝 0) := by
      refine tendsto_pi_nhds.2 fun i => ?_
      have h2 := (tendsto_pi_nhds.1 hy i).norm
      simp only [← hwn, Pi.zero_apply, norm_zero] at h2
      exact (tendsto_zero_iff_abs_tendsto_zero _).2 h2
    exact ((PiLp.continuous_toLp 2 _).tendsto 0).comp h1
  -- the defects `w (k + 1) - L (w k)` are integer vectors that tend to `0`
  have hd : Tendsto (fun k => w (k + 1) - L (w k)) atTop (𝓝 0) := by
    have h1 := (hw0.comp (tendsto_add_atTop_nat 1)).sub ((L.continuous.tendsto 0).comp hw0)
    simpa using h1
  have hint : ∀ k, ∃ m, w (k + 1) - L (w k) = intVec m := fun k => by
    rw [← proj_eq_zero_iff, proj_sub, hw, ← hS, hw, pow_succ', Equiv.Perm.mul_apply, sub_self]
  have hev : ∀ᶠ k in atTop, w (k + 1) = L (w k) := by
    have h1 : ∀ i, ∀ᶠ k in atTop, |(w (k + 1) - L (w k)) i| < 1 := fun i => by
      have h2 : Tendsto (fun k => (w (k + 1) - L (w k)) i) atTop (𝓝 0) :=
        ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.tendsto 0).comp hd
      have h3 := h2.abs
      rw [abs_zero] at h3
      exact h3.eventually_lt_const one_pos
    filter_upwards [eventually_all.2 h1] with k hk
    obtain ⟨m, hm⟩ := hint k
    refine sub_eq_zero.1 (hm.trans (PiLp.ext fun i => ?_))
    have h4 := hk i
    rw [hm] at h4
    change |(m i : ℝ)| < 1 at h4
    have h5 : m i = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast h4)
    change (m i : ℝ) = 0
    rw [h5, Int.cast_zero]
  obtain ⟨J, hJ⟩ := eventually_atTop.1 hev
  refine ⟨J, w J, (hw J).symm, ?_⟩
  have h1 : ∀ k, (L ^ k) (w J) = w (J + k) := fun k => by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [pow_succ_apply, ih, ← hJ _ (Nat.le_add_right J k)]
      rfl
  simp only [h1]
  exact hw0.comp (tendsto_atTop_mono (fun k => Nat.le_add_left k J) tendsto_id)

/-- Let `L` be a hyperbolic linear map and `Linv` a linear map with `L (Linv v) = v` for all `v`. A
vector `v` with `L^k v → 0` and `Linv^k v → 0` is `0`. -/
private lemma eq_zero_of_homoclinic {L Linv : E n →L[ℝ] E n} (hL : IsHyperbolicLinear L)
    (hinv : ∀ v, L (Linv v) = v) {v : E n} (h1 : Tendsto (fun k : ℕ => (L ^ k) v) atTop (𝓝 0))
    (h2 : Tendsto (fun k : ℕ => (Linv ^ k) v) atTop (𝓝 0)) : v = 0 := by
  obtain ⟨U, hU, h0, Ws, Wu, hWs, hWu, hW⟩ := stable_unstable_manifolds_exist n L 0
    L.contDiff.contDiffAt (map_zero L) (by rwa [ContinuousLinearMap.fderiv])
  -- a small multiple of `v` has its two orbits in `U`
  obtain ⟨r, hr, hrU⟩ := Metric.isOpen_iff.1 hU 0 h0
  obtain ⟨B₁, hB₁⟩ := h1.norm.bddAbove_range
  obtain ⟨B₂, hB₂⟩ := h2.norm.bddAbove_range
  set B := max B₁ B₂ with hB
  have hB0 : 0 ≤ B := (norm_nonneg _).trans ((hB₁ ⟨0, rfl⟩).trans (le_max_left _ _))
  set c := r / (B + 1) with hc
  have hc0 : 0 < c := by positivity
  have hsmall : ∀ w : E n, ‖w‖ ≤ B → c • w ∈ U := fun w hw => by
    refine hrU ?_
    rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos hc0, hc, div_mul_eq_mul_div,
      div_lt_iff₀ (by positivity)]
    exact mul_lt_mul_of_pos_left (by linarith) hr
  have hiter : ∀ k : ℕ, (L : E n → E n)^[k] (c • v) = c • (L ^ k) v := fun k => by
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', ih, map_smul, pow_succ_apply]
  have hs : c • v ∈ Ws := by
    rw [hWs]
    refine ⟨fun k => ?_, ?_⟩
    · rw [hiter]
      exact hsmall _ ((hB₁ ⟨k, rfl⟩).trans (le_max_left _ _))
    · simp only [hiter]
      simpa using h1.const_smul c
  have hu : c • v ∈ Wu := by
    rw [hWu]
    refine ⟨fun k => c • (Linv ^ k) v, by simp, fun k => ?_, fun k => ?_, ?_⟩
    · exact hsmall _ ((hB₂ ⟨k, rfl⟩).trans (le_max_right _ _))
    · rw [map_smul, pow_succ_apply, hinv]
    · simpa using h2.const_smul c
  have h3 : c • v ∈ ({0} : Set (E n)) := hW ▸ ⟨hs, hu⟩
  exact (smul_eq_zero.1 h3).resolve_left hc0.ne'

private lemma tendsto_cofinite_int {X : Type*} {f : ℤ → X} {l : Filter X} :
    Tendsto f cofinite l ↔ Tendsto (fun k : ℕ => f k) atTop l ∧
      Tendsto (fun k : ℕ => f (-k)) atTop l := by
  rw [Int.cofinite_eq, tendsto_sup, and_comm, ← map_neg_atTop, tendsto_map'_iff,
    ← Nat.map_cast_int_atTop, tendsto_map'_iff, tendsto_map'_iff]
  rfl

end Lifts

/-- **Stable projection formula for toral homoclinic points.** Let $n \ge 2$ and let
$A \in \mathrm{GL}(n, \mathbb Z)$ be hyperbolic, meaning that no eigenvalue of $A$ has modulus
one. Write $\pi : \mathbb R^n \to \mathbb T^n = \mathbb R^n / \mathbb Z^n$ for the quotient map and
$T_A$ for the torus automorphism defined by $T_A(\pi(v)) = \pi(A v)$. Let
$S_A = \{v : A^j v \to 0 \text{ as } j \to +\infty\}$ and
$U_A = \{v : A^{-j} v \to 0 \text{ as } j \to +\infty\}$ be the stable and unstable subspaces of
$\mathbb R^n$, respectively, and let $P_s$ be the projection onto $S_A$ along $U_A$ in the
splitting $\mathbb R^n = S_A \oplus U_A$. A point $x \in \mathbb T^n$ satisfies
$T_A^j x \to 0$ as $|j| \to \infty$ if and only if $x = \pi(P_s m)$ for some $m \in \mathbb Z^n$.

Here $\mathbb R^n$ is main's `E n` (`EuclideanSpace ℝ (Fin n)`), $A$ is an integer matrix with
`IsUnit A`, acting on $\mathbb R^n$ as the continuous linear map `L` of `Matrix.toEuclideanLin`
of its real cast, with `Linv` that of the inverse real matrix, and hyperbolicity is main's
`IsHyperbolicLinear L`. The torus is `Fin n → UnitAddCircle`
with $\pi(v)_i = v_i \bmod 1$, $T_A$ is a permutation of it with $T_A(\pi(v)) = \pi(L v)$, and
$T_A^j$ for $j \in \mathbb Z$ is its $j$-th power; $|j| \to \infty$ is the cofinite filter on
$\mathbb Z$. $P_s$ is a linear map with $P_s v \in S_A$ and $v - P_s v \in U_A$ for every $v$, which
determines the projection along the splitting.

Source: as stated on the repository page `graph/roadmap/Dynamics/smooth-dynamics/`
`stable-manifold-theorem/stable-projection-formula-for-toral-homoclinic-points.md`, which credits
[A. Manning and K. Schmidt, *Common Homoclinic Points of Commuting Toral Automorphisms* (ESI
Preprint 503 (1997), §1, printed p. 1 (PDF p. 2), display immediately before
(1.1))][manning1999common] (not read; unverified). -/
public theorem toral_homoclinic_iff_stable_projection (n : ℕ) (hn : 2 ≤ n)
    (A : Matrix (Fin n) (Fin n) ℤ) (hA : IsUnit A) (L Linv : E n →L[ℝ] E n)
    (hL : L = LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin (A.map (Int.cast : ℤ → ℝ))))
    (hLinv : Linv =
      LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin ((A.map (Int.cast : ℤ → ℝ))⁻¹)))
    (hhyp : IsHyperbolicLinear L)
    (T : Equiv.Perm (Fin n → UnitAddCircle))
    (hT : ∀ v : E n, T (fun i => ((v i : ℝ) : UnitAddCircle)) =
      fun i => ((L v i : ℝ) : UnitAddCircle))
    (P : E n →ₗ[ℝ] E n)
    (hP : ∀ v : E n, Tendsto (fun j : ℕ => (L ^ j) (P v)) atTop (𝓝 0) ∧
      Tendsto (fun j : ℕ => (Linv ^ j) (v - P v)) atTop (𝓝 0))
    (x : Fin n → UnitAddCircle) :
    Tendsto (fun j : ℤ => (T ^ j) x) cofinite (𝓝 0) ↔
      ∃ m : Fin n → ℤ, x = fun i => ((P (WithLp.toLp 2 fun k => (m k : ℝ)) i : ℝ) : UnitAddCircle)
    := by
  have _ := hn
  -- `L` and `Linv` are inverse to each other
  have hdet : IsUnit (A.map (Int.cast : ℤ → ℝ)).det := by
    have h1 : IsUnit (A.map (Int.cast : ℤ → ℝ)) :=
      hA.map (Int.castRingHom ℝ).mapMatrix
    exact (Matrix.isUnit_iff_isUnit_det _).1 h1
  have hLL : ∀ v, L (Linv v) = v := fun v => by
    rw [hL, hLinv]
    refine PiLp.ext fun i => ?_
    change (A.map (Int.cast : ℤ → ℝ)).mulVec ((A.map (Int.cast : ℤ → ℝ))⁻¹.mulVec v.ofLp) i = _
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
  have hLL' : ∀ v, Linv (L v) = v := fun v => by
    rw [hL, hLinv]
    refine PiLp.ext fun i => ?_
    change (A.map (Int.cast : ℤ → ℝ))⁻¹.mulVec ((A.map (Int.cast : ℤ → ℝ)).mulVec v.ofLp) i = _
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
  have hpow : ∀ (k : ℕ) v, (L ^ k) ((Linv ^ k) v) = v := by
    intro k
    induction k with
    | zero => exact fun _ => rfl
    | succ k ih =>
      intro v
      rw [pow_succ_apply', pow_succ_apply, hLL, ih]
  have hpow' : ∀ (k : ℕ) v, (Linv ^ k) ((L ^ k) v) = v := by
    intro k
    induction k with
    | zero => exact fun _ => rfl
    | succ k ih =>
      intro v
      rw [pow_succ_apply', pow_succ_apply, hLL', ih]
  -- `T` and its inverse on the images of vectors
  have hT' : ∀ v : E n, T (proj v) = proj (L v) := hT
  have hTi : ∀ v : E n, T⁻¹ (proj v) = proj (Linv v) := fun v => by
    rw [Equiv.Perm.inv_eq_iff_eq, hT', hLL]
  have hiter : ∀ (S : Equiv.Perm (Fin n → UnitAddCircle)) (G : E n →L[ℝ] E n),
      (∀ v, S (proj v) = proj (G v)) → ∀ (k : ℕ) v, (S ^ k) (proj v) = proj ((G ^ k) v) := by
    intro S G h k
    induction k with
    | zero => exact fun _ => rfl
    | succ k ih =>
      intro v
      rw [pow_succ', Equiv.Perm.mul_apply, ih, h, pow_succ_apply]
  -- a vector that is both stable and unstable is `0`
  have hzero : ∀ v : E n, Tendsto (fun k : ℕ => (L ^ k) v) atTop (𝓝 0) →
      Tendsto (fun k : ℕ => (Linv ^ k) v) atTop (𝓝 0) → v = 0 := fun v h1 h2 =>
    eq_zero_of_homoclinic hhyp hLL h1 h2
  rw [tendsto_cofinite_int]
  simp only [zpow_natCast, zpow_neg, ← inv_pow]
  constructor
  · rintro ⟨hfw, hbw⟩
    obtain ⟨J, w, hJ, hw⟩ := exists_stable_lift hT' hfw
    obtain ⟨J', w', hJ', hw'⟩ := exists_stable_lift hTi hbw
    -- `x` is the image of the stable vector `s` and of the unstable vector `u`
    set s := (Linv ^ J) w with hs
    set u := (L ^ J') w' with hu
    have hxs : x = proj s := by
      rw [hs, ← hiter _ _ hTi, ← hJ, inv_pow]
      exact ((T ^ J).symm_apply_apply x).symm
    have hxu : x = proj u := by
      rw [hu, ← hiter _ _ hT', ← hJ', inv_pow]
      exact ((T ^ J').apply_symm_apply x).symm
    have hs0 : Tendsto (fun k : ℕ => (L ^ k) s) atTop (𝓝 0) := by
      refine (tendsto_add_atTop_iff_nat J).1 (hw.congr fun k => ?_)
      rw [pow_add_apply, hs, hpow]
    have hu0 : Tendsto (fun k : ℕ => (Linv ^ k) u) atTop (𝓝 0) := by
      refine (tendsto_add_atTop_iff_nat J').1 (hw'.congr fun k => ?_)
      rw [pow_add_apply, hu, hpow']
    have hPs : P s = s := by
      refine (sub_eq_zero.1 (hzero _ ?_ (hP s).2)).symm
      simpa using hs0.sub (hP s).1
    have hPu : P u = 0 := by
      refine hzero _ (hP u).1 ?_
      simpa using hu0.sub (hP u).2
    obtain ⟨m, hm⟩ := (proj_eq_zero_iff (s - u)).1 (by rw [proj_sub, ← hxs, ← hxu, sub_self])
    refine ⟨m, ?_⟩
    change x = proj (P (intVec m))
    rw [← hm, map_sub, hPs, hPu, sub_zero]
    exact hxs
  · rintro ⟨m, hm⟩
    change x = proj (P (intVec m)) at hm
    have hm' : x = proj (-(intVec m - P (intVec m))) := by
      rw [hm, show P (intVec m) = -(intVec m - P (intVec m)) + intVec m by abel, proj_add,
        (proj_eq_zero_iff (intVec m)).2 ⟨m, rfl⟩, add_zero]
      congr 2
      abel_nf
    constructor
    · rw [hm]
      simp only [hiter _ _ hT']
      exact tendsto_proj (hP _).1
    · rw [hm']
      simp only [hiter _ _ hTi, map_neg]
      refine tendsto_proj ?_
      simpa using (hP (intVec m)).2.neg

end WantedExt.Dynamics.ToralHomoclinicWanted
