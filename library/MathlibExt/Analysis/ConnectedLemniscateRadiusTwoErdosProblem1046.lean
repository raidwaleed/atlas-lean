/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.CStarAlgebra.Classes
public import MathlibExt.Analysis.OpenLemniscate
import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Topology.MetricSpace.Sequences
import MathlibExt.Analysis.Complex.InjectiveHolomorphic
import MathlibExt.Analysis.Complex.KoebeQuarter

/-!
# Connected lemniscates lie in a disc of radius two (Erdős Problem 1046)

Let `f` be a monic complex polynomial whose open lemniscate `E = {z : |f(z)| < 1}` is connected.
Then `E` lies in the open disc of radius `2` centred at the mean of the zeros of `f`. As `E` is
open, an open and a closed disc give the same statement.

## Proof

Fix `v ∈ E`, let `N` be the degree of `f`, and use the coordinate `u = 1 / (z - v)`. With
`Q(u) = ∏ (1 + (v - a) u)`, the product over the zeros `a` of `f`, the set `|f(z)| > 1` becomes
the bounded open set `U = {u : |u| ^ N < |Q(u)|}`, which also contains `u = 0`.

* Since `E` is connected and contains `v` and every zero `a`, each factor `1 + (v - a) u` has a
  holomorphic logarithm on `U`, so `Q = exp L` on `U` with `L` holomorphic and `L 0 = 0`.
* The function `Φ(u) = u exp(-L(u) / N)` satisfies `Φ ^ N Q = u ^ N` and maps `U` into the unit
  disc. Its image is open and relatively closed, so `Φ` is onto the disc, and counting the roots of
  `u ^ N - w ^ N Q(u)` shows that `Φ` is injective.
* The inverse of `Φ` is a normalized univalent function on the disc whose second derivative at `0`
  is `2 L'(0) / N`, twice the difference of `v` and the mean of the zeros. Bieberbach's bound for
  the second coefficient finishes the proof.

## References

* T. F. Bloom, *Erdős Problems*, Problem #1046, <https://www.erdosproblems.com/1046>.
* Ch. Pommerenke, *On some problems by Erdős, Herzog and Piranian*, Michigan Math. J. 6 (1959),
  221-225, <https://doi.org/10.1307/mmj/1028998227>.
-/

@[expose] public section

namespace MathlibExt.Analysis.ConnectedLemniscateRadiusTwoErdosProblem1046Wanted

open Filter Metric Set Topology

/-- Erdős Problem 1046: if `f ∈ ℂ[x]` is monic and `E = {z : |f(z)| < 1}` is connected, then `E`
lies in a disc of radius `2`. -/
def connectedLemniscateInDiscRadiusTwo : Prop :=
  ∀ f : Polynomial ℂ, f.Monic → IsConnected (lemniscate f) →
    ∃ c : ℂ, lemniscate f ⊆ Metric.ball c 2

/-! ### Holomorphic logarithms from connectedness -/

section Logarithm

variable {E U : Set ℂ} {v : ℂ}

/-- If `u = 0` or `v + u⁻¹` lies outside the open ball of radius `δ` about `x`, then
`|(x - y) u| < |1 + (v - x) u|` for every `y` in that ball. -/
private theorem norm_sub_mul_lt {x y u : ℂ} {δ : ℝ} (hu : u ≠ 0 → v + u⁻¹ ∉ ball x δ)
    (hy : y ∈ ball x δ) : ‖(x - y) * u‖ < ‖1 + (v - x) * u‖ := by
  rcases eq_or_ne u 0 with rfl | h0
  · simp
  have h1 : δ ≤ ‖v + u⁻¹ - x‖ := by
    simpa [mem_ball, dist_eq_norm] using hu h0
  have h2 : 1 + (v - x) * u = (v + u⁻¹ - x) * u := by
    field_simp
    ring
  have h3 : ‖x - y‖ < δ := by
    rw [← dist_eq_norm, dist_comm]
    exact hy
  rw [h2, norm_mul, norm_mul]
  exact mul_lt_mul_of_pos_right (h3.trans_le h1) (norm_pos_iff.mpr h0)

/-- If `E` is open and connected, contains `v` and `a`, and avoids every point `v + u⁻¹` with
`u ∈ U` nonzero, then `1 + (v - a) u` has a holomorphic logarithm on `U`. -/
private theorem exists_log_factor (hE : IsPreconnected E) (hEo : IsOpen E) (hv : v ∈ E)
    (hU : ∀ u ∈ U, u ≠ 0 → v + u⁻¹ ∉ E) {a : ℂ} (ha : a ∈ E) :
    ∃ l : ℂ → ℂ, DifferentiableOn ℂ l U ∧ ∀ u ∈ U, Complex.exp (l u) = 1 + (v - a) * u := by
  let P : ℂ → ℂ → Prop := fun x y => ∃ l : ℂ → ℂ, DifferentiableOn ℂ l U ∧
    ∀ u ∈ U, (1 + (v - x) * u) * Complex.exp (l u) = 1 + (v - y) * u
  have hP : P v a := by
    refine hE.induction₂ P (fun x hx => ?_) (fun x y z _ _ _ => ?_) (fun x y _ _ => ?_) hv ha
    · obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hEo x hx
      filter_upwards [mem_nhdsWithin_of_mem_nhds (ball_mem_nhds x hδ)] with y hy
      have hlt : ∀ u ∈ U, ‖(x - y) * u‖ < ‖1 + (v - x) * u‖ := fun u hu =>
        norm_sub_mul_lt (fun h0 h => hU u hu h0 (hball h)) hy
      have hne : ∀ u ∈ U, 1 + (v - x) * u ≠ 0 := fun u hu =>
        norm_pos_iff.mp ((norm_nonneg _).trans_lt (hlt u hu))
      have hslit : ∀ u ∈ U, (1 + (v - y) * u) / (1 + (v - x) * u) ∈ Complex.slitPlane := by
        intro u hu
        have h1 : (1 + (v - y) * u) / (1 + (v - x) * u) =
            1 + (x - y) * u / (1 + (v - x) * u) := by
          have := hne u hu
          rw [eq_comm, one_add_div this]
          congr 1
          ring
        rw [h1]
        refine Complex.mem_slitPlane_of_norm_lt_one ?_
        rw [norm_div]
        exact (div_lt_one (norm_pos_iff.mpr (hne u hu))).mpr (hlt u hu)
      refine ⟨fun u => Complex.log ((1 + (v - y) * u) / (1 + (v - x) * u)), ?_, fun u hu => ?_⟩
      · refine DifferentiableOn.clog (DifferentiableOn.div ?_ ?_ hne) hslit
        · exact Differentiable.differentiableOn (by fun_prop)
        · exact Differentiable.differentiableOn (by fun_prop)
      · rw [Complex.exp_log (Complex.slitPlane_ne_zero (hslit u hu)),
          mul_div_cancel₀ _ (hne u hu)]
    · rintro ⟨l, hl, hl'⟩ ⟨m, hm, hm'⟩
      refine ⟨fun u => l u + m u, hl.add hm, fun u hu => ?_⟩
      rw [Complex.exp_add, ← mul_assoc, hl' u hu, hm' u hu]
    · rintro ⟨l, hl, hl'⟩
      refine ⟨fun u => -l u, hl.neg, fun u hu => ?_⟩
      rw [← hl' u hu, mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, mul_one]
  obtain ⟨l, hl, hl'⟩ := hP
  exact ⟨l, hl, fun u hu => by simpa using hl' u hu⟩

/-- Logarithms of the factors `1 + (v - a) u`, for `a` in a multiset `s`, add up to a logarithm
`L` of their product with `L 0 = 0` and `L' 0 = ∑ (v - a)`. -/
private theorem exists_log_prod (hUo : IsOpen U) (h0 : (0 : ℂ) ∈ U) (s : Multiset ℂ)
    (hs : ∀ a ∈ s, ∃ l : ℂ → ℂ, DifferentiableOn ℂ l U ∧
      ∀ u ∈ U, Complex.exp (l u) = 1 + (v - a) * u) :
    ∃ L : ℂ → ℂ, DifferentiableOn ℂ L U ∧ L 0 = 0 ∧ deriv L 0 = (s.map fun a => v - a).sum ∧
      ∀ u ∈ U, Complex.exp (L u) = (s.map fun a => 1 + (v - a) * u).prod := by
  induction s using Multiset.induction with
  | empty => exact ⟨fun _ => 0, differentiableOn_const 0, rfl, by simp, by simp⟩
  | cons a s ih =>
    obtain ⟨L, hL, hL0, hLd, hLe⟩ := ih fun b hb => hs b (Multiset.mem_cons_of_mem hb)
    obtain ⟨l, hl, hle⟩ := hs a (Multiset.mem_cons_self a s)
    have hl0 : Complex.exp (l 0) = 1 := by simpa using hle 0 h0
    have hld : HasDerivAt l (deriv l 0) 0 := hl.hasDerivAt (hUo.mem_nhds h0)
    have hLd' : HasDerivAt L (deriv L 0) 0 := hL.hasDerivAt (hUo.mem_nhds h0)
    have hla : deriv l 0 = v - a := by
      have h1 : HasDerivAt (fun u => Complex.exp (l u)) (Complex.exp (l 0) * deriv l 0) 0 :=
        hld.cexp
      have h2 : HasDerivAt (fun u : ℂ => 1 + (v - a) * u) (v - a) 0 := by
        simpa using ((hasDerivAt_id (0 : ℂ)).const_mul (v - a)).const_add 1
      have h3 := h1.unique
        (h2.congr_of_eventuallyEq (Filter.eventually_of_mem (hUo.mem_nhds h0) hle))
      rwa [hl0, one_mul] at h3
    refine ⟨fun u => l u - l 0 + L u, (hl.sub_const _).add hL, by simp [hL0], ?_, fun u hu => ?_⟩
    · rw [((hld.sub_const (l 0)).fun_add hLd').deriv, hla, hLd, Multiset.map_cons,
        Multiset.sum_cons]
    · rw [Complex.exp_add, Complex.exp_sub, hl0, div_one, hle u hu, hLe u hu, Multiset.map_cons,
        Multiset.prod_cons]

end Logarithm

/-! ### The conformal map onto the disc -/

section Chart

variable {Q : Polynomial ℂ} {N : ℕ} {L : ℂ → ℂ}

/-- The set of `u` with `|u| ^ N < |Q(u)|`. -/
private def region (Q : Polynomial ℂ) (N : ℕ) : Set ℂ :=
  {u | ‖u‖ ^ N < ‖Q.eval u‖}

/-- The function `u exp(-L(u) / N)`. -/
private noncomputable def chart (N : ℕ) (L : ℂ → ℂ) (u : ℂ) : ℂ :=
  u * Complex.exp (-L u / N)

private theorem isOpen_region : IsOpen (region Q N) :=
  isOpen_lt (continuous_norm.pow N) Q.continuous.norm

private theorem zero_mem_region (hN : N ≠ 0) (hQ0 : Q.eval 0 = 1) : (0 : ℂ) ∈ region Q N := by
  simp [region, hN, hQ0]

private theorem chart_zero : chart N L 0 = 0 := by
  simp [chart]

/-- If `N ≠ 0` and `Q = exp L` on the region, then the chart `Φ` satisfies `Φ ^ N Q = u ^ N`
there. -/
private theorem chart_pow_mul (hN : N ≠ 0)
    (hexp : ∀ u ∈ region Q N, Complex.exp (L u) = Q.eval u) {u : ℂ} (hu : u ∈ region Q N) :
    chart N L u ^ N * Q.eval u = u ^ N := by
  have hN' : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  have h : (N : ℂ) * (-L u / N) + L u = 0 := by
    rw [mul_div_cancel₀ _ hN', neg_add_cancel]
  rw [chart, mul_pow, ← Complex.exp_nat_mul, ← hexp u hu, mul_assoc, ← Complex.exp_add, h,
    Complex.exp_zero, mul_one]

private theorem mapsTo_chart (hN : N ≠ 0)
    (hexp : ∀ u ∈ region Q N, Complex.exp (L u) = Q.eval u) :
    MapsTo (chart N L) (region Q N) (ball 0 1) := by
  intro u hu
  have h1 : ‖chart N L u‖ ^ N * ‖Q.eval u‖ = ‖u‖ ^ N := by
    rw [← norm_pow, ← norm_mul, chart_pow_mul hN hexp hu, norm_pow]
  have h2 : 0 < ‖Q.eval u‖ := (pow_nonneg (norm_nonneg u) N).trans_lt hu
  have h3 : ‖chart N L u‖ ^ N < 1 := by
    have h4 : ‖chart N L u‖ ^ N * ‖Q.eval u‖ < 1 * ‖Q.eval u‖ := by
      rw [h1, one_mul]
      exact hu
    exact lt_of_mul_lt_mul_right h4 h2.le
  rw [mem_ball_zero_iff]
  exact (pow_lt_one_iff_of_nonneg (norm_nonneg _) hN).mp h3

private theorem differentiableOn_chart (hL : DifferentiableOn ℂ L (region Q N)) :
    DifferentiableOn ℂ (chart N L) (region Q N) :=
  differentiableOn_id.mul (hL.neg.div_const _).cexp

private theorem X_pow_sub_ne_zero (hN : N ≠ 0) (hQ0 : Q.eval 0 = 1) (w : ℂ) :
    (Polynomial.X ^ N - Polynomial.C w * Q : Polynomial ℂ) ≠ 0 := by
  intro h
  have h1 := congrArg (Polynomial.eval 0) h
  have h2 : w = 0 := by simpa [hN, hQ0] using h1
  rw [h2, Polynomial.C_0, zero_mul, sub_zero] at h
  exact pow_ne_zero N Polynomial.X_ne_zero h

private theorem isOpen_image_chart (hN : N ≠ 0) (hQ0 : Q.eval 0 = 1)
    (hL : DifferentiableOn ℂ L (region Q N))
    (hexp : ∀ u ∈ region Q N, Complex.exp (L u) = Q.eval u) :
    IsOpen (chart N L '' region Q N) := by
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨u, hu, rfl⟩
  have hnhds : region Q N ∈ 𝓝 u := isOpen_region.mem_nhds hu
  have han : AnalyticAt ℂ (chart N L) u := (differentiableOn_chart hL).analyticAt hnhds
  rcases han.eventually_constant_or_nhds_le_map_nhds with hconst | hle
  · exfalso
    refine X_pow_sub_ne_zero hN hQ0 (chart N L u ^ N)
      (Polynomial.eq_zero_of_infinite_isRoot _ (infinite_of_mem_nhds u ?_))
    filter_upwards [hconst, hnhds] with x hx hxU
    have h1 := chart_pow_mul hN hexp hxU
    rw [hx] at h1
    simp [Polynomial.IsRoot, h1]
  · exact hle (image_mem_map hnhds)

private theorem surjOn_chart (hN : N ≠ 0) (hQ0 : Q.eval 0 = 1)
    (hb : Bornology.IsBounded (region Q N)) (hL : DifferentiableOn ℂ L (region Q N))
    (hexp : ∀ u ∈ region Q N, Complex.exp (L u) = Q.eval u) :
    SurjOn (chart N L) (region Q N) (ball 0 1) := by
  refine (convex_ball (0 : ℂ) 1).isPreconnected.subset_of_closure_inter_subset
    (isOpen_image_chart hN hQ0 hL hexp)
    ⟨0, mem_ball_self one_pos, 0, zero_mem_region hN hQ0, chart_zero⟩ ?_
  rintro w ⟨hw, hw1⟩
  obtain ⟨x, hx, hxw⟩ := mem_closure_iff_seq_limit.mp hw
  choose u hu hux using hx
  obtain ⟨a, -, φ, hφ, ha⟩ := tendsto_subseq_of_bounded hb hu
  have hxφ : Tendsto (fun n => chart N L (u (φ n))) atTop (𝓝 w) := by
    simp only [hux]
    exact hxw.comp hφ.tendsto_atTop
  have hlim : w ^ N * Q.eval a = a ^ N := by
    refine tendsto_nhds_unique ((hxφ.pow N).mul ((Q.continuous.tendsto a).comp ha)) ?_
    refine (ha.pow N).congr fun n => ?_
    exact (chart_pow_mul hN hexp (hu (φ n))).symm
  have hQa : Q.eval a ≠ 0 := by
    intro h
    rw [h, mul_zero, eq_comm, pow_eq_zero_iff hN] at hlim
    rw [hlim, hQ0] at h
    exact one_ne_zero h
  have haU : a ∈ region Q N := by
    change ‖a‖ ^ N < ‖Q.eval a‖
    rw [← norm_pow, ← hlim, norm_mul, norm_pow]
    refine mul_lt_of_lt_one_left (norm_pos_iff.mpr hQa) ?_
    exact pow_lt_one₀ (norm_nonneg w) (mem_ball_zero_iff.mp hw1) hN
  have hca : ContinuousAt (chart N L) a :=
    (differentiableOn_chart hL).continuousOn.continuousAt (isOpen_region.mem_nhds haU)
  exact ⟨a, haU, tendsto_nhds_unique (hca.tendsto.comp ha) hxφ⟩

private theorem injOn_chart (hN : N ≠ 0) (hQ0 : Q.eval 0 = 1) (hdeg : Q.natDegree ≤ N)
    (hsurj : SurjOn (chart N L) (region Q N) (ball 0 1))
    (hexp : ∀ u ∈ region Q N, Complex.exp (L u) = Q.eval u) :
    InjOn (chart N L) (region Q N) := by
  classical
  intro x hx y hy hxy
  by_contra hne
  have hzero : ∀ u, chart N L u = 0 → u = 0 := fun u h =>
    (mul_eq_zero.mp h).resolve_right (Complex.exp_ne_zero _)
  have hw0 : chart N L x ≠ 0 := fun h => hne ((hzero x h).trans (hzero y (hxy ▸ h)).symm)
  obtain ⟨w, hw⟩ : ∃ w, w = chart N L x := ⟨_, rfl⟩
  have hw1 : ‖w‖ < 1 := by
    rw [hw]
    exact mem_ball_zero_iff.mp (mapsTo_chart hN hexp hx)
  rw [← hw] at hw0 hxy
  let R : Finset ℂ := Polynomial.nthRootsFinset N (1 : ℂ)
  have hR : R.card = N := (Complex.isPrimitiveRoot_exp N hN).card_nthRootsFinset
  have hmemR : ∀ {ω : ℂ}, ω ∈ R ↔ ω ^ N = 1 :=
    Polynomial.mem_nthRootsFinset (Nat.pos_of_ne_zero hN) 1
  have hsol : ∀ ω ∈ R, ∃ u ∈ region Q N, chart N L u = ω * w := by
    intro ω hω
    have h1 : ‖ω‖ = 1 := Complex.norm_eq_one_of_pow_eq_one (hmemR.mp hω) hN
    exact hsurj (by rw [mem_ball_zero_iff, norm_mul, h1, one_mul]; exact hw1)
  choose! g hgU hg using hsol
  let p : Polynomial ℂ := Polynomial.X ^ N - Polynomial.C (w ^ N) * Q
  have hroot : ∀ u ∈ region Q N, ∀ ω ∈ R, chart N L u = ω * w → u ∈ p.roots := by
    intro u hu ω hω h
    refine (Polynomial.mem_roots (X_pow_sub_ne_zero hN hQ0 _)).mpr ?_
    have h1 := chart_pow_mul hN hexp hu
    rw [h, mul_pow, hmemR.mp hω, one_mul] at h1
    simp [Polynomial.IsRoot, h1]
  have h1R : (1 : ℂ) ∈ R := hmemR.mpr (one_pow N)
  let T : Finset ℂ := (R.erase 1).image g
  have hT : ∀ u, chart N L u = w → u ∉ T := by
    intro u hu h
    obtain ⟨ω, hω, rfl⟩ := Finset.mem_image.mp h
    rw [hg ω (Finset.mem_of_mem_erase hω)] at hu
    exact Finset.ne_of_mem_erase hω (mul_right_cancel₀ hw0 (hu.trans (one_mul w).symm))
  have hTcard : T.card = N - 1 := by
    rw [Finset.card_image_of_injOn, Finset.card_erase_of_mem h1R, hR]
    intro ω hω η hη h
    have h1 := hg ω (Finset.mem_of_mem_erase hω)
    have h2 := hg η (Finset.mem_of_mem_erase hη)
    exact mul_right_cancel₀ hw0 (h1.symm.trans ((congrArg (chart N L) h).trans h2))
  have hcard : (insert x (insert y T)).card = N + 1 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem (hT y hxy.symm), hTcard]
    · have := Nat.pos_of_ne_zero hN
      omega
    · rw [Finset.mem_insert, not_or]
      exact ⟨hne, hT x hw.symm⟩
  have hle : (insert x (insert y T)).card ≤ p.natDegree := by
    refine Polynomial.card_le_degree_of_subset_roots fun u hu => ?_
    rw [Finset.mem_val, Finset.mem_insert, Finset.mem_insert] at hu
    rcases hu with rfl | rfl | hu
    · exact hroot _ hx 1 h1R (by rw [one_mul, hw])
    · exact hroot _ hy 1 h1R (by rw [one_mul, hxy])
    · obtain ⟨ω, hω, rfl⟩ := Finset.mem_image.mp hu
      have hω' := Finset.mem_of_mem_erase hω
      exact hroot _ (hgU ω hω') ω hω' (hg ω hω')
  have hp : p.natDegree ≤ N := by
    refine (Polynomial.natDegree_sub_le_of_le (Polynomial.natDegree_X_pow_le N)
      ((Polynomial.natDegree_C_mul_le _ _).trans hdeg)).trans ?_
    rw [max_self]
  omega

/-- The first two derivatives at `0` of the chart `Φ`, when `N ≠ 0`, `Q(0) = 1`, and `L` is
holomorphic on the region with `L 0 = 0`: `Φ' 0 = 1` and `Φ'' 0 = -2 L' 0 / N`. -/
private theorem hasDerivAt_deriv_chart (hN : N ≠ 0) (hQ0 : Q.eval 0 = 1)
    (hL : DifferentiableOn ℂ L (region Q N)) (hL0 : L 0 = 0) :
    deriv (chart N L) 0 = 1 ∧
      HasDerivAt (deriv (chart N L)) (-(2 * (deriv L 0 / N))) 0 := by
  have hU : region Q N ∈ 𝓝 (0 : ℂ) := isOpen_region.mem_nhds (zero_mem_region hN hQ0)
  let e : ℂ → ℂ := fun u => Complex.exp (-L u / N)
  let m : ℂ → ℂ := fun u => e u * (-deriv L u / N)
  have he : ∀ u ∈ region Q N, HasDerivAt e (m u) u := fun u hu =>
    ((hL.hasDerivAt (isOpen_region.mem_nhds hu)).neg.div_const (N : ℂ)).cexp
  have hd : ∀ u ∈ region Q N, HasDerivAt (chart N L) (e u + u * m u) u := by
    intro u hu
    have h := (hasDerivAt_id' u).fun_mul (he u hu)
    rw [one_mul] at h
    exact h
  have he0 : e 0 = 1 := by simp [e, hL0]
  have hm0 : m 0 = -(deriv L 0 / N) := by
    simp only [m, he0, one_mul, neg_div]
  have hm : HasDerivAt m (deriv m 0) 0 := by
    have h1 : DifferentiableOn ℂ (deriv L) (region Q N) := hL.deriv isOpen_region
    have h2 : DifferentiableOn ℂ e (region Q N) := fun u hu =>
      (he u hu).differentiableAt.differentiableWithinAt
    exact (h2.mul (h1.neg.div_const _)).hasDerivAt hU
  refine ⟨?_, ?_⟩
  · rw [(hd 0 (mem_of_mem_nhds hU)).deriv, he0, zero_mul, add_zero]
  · have h1 : HasDerivAt (fun u => e u + u * m u) (m 0 + (1 * m 0 + 0 * deriv m 0)) 0 :=
      (he 0 (mem_of_mem_nhds hU)).fun_add ((hasDerivAt_id' (0 : ℂ)).fun_mul hm)
    have h2 : m 0 + (1 * m 0 + 0 * deriv m 0) = -(2 * (deriv L 0 / N)) := by
      rw [hm0]
      ring
    rw [h2] at h1
    exact h1.congr_of_eventuallyEq
      (Filter.eventually_of_mem hU fun u hu => (hd u hu).deriv)

/-- If `N ≠ 0`, `Q` has degree at most `N`, `Q(0) = 1`, the set `|u| ^ N < |Q(u)|` is bounded, and
`L` is a holomorphic logarithm of `Q` on it with `L 0 = 0`, then `|L' 0| ≤ 2 N`. -/
private theorem norm_deriv_log_le (hN : N ≠ 0) (hQ0 : Q.eval 0 = 1) (hdeg : Q.natDegree ≤ N)
    (hb : Bornology.IsBounded (region Q N)) (hL : DifferentiableOn ℂ L (region Q N))
    (hL0 : L 0 = 0) (hexp : ∀ u ∈ region Q N, Complex.exp (L u) = Q.eval u) :
    ‖deriv L 0‖ ≤ 2 * N := by
  have hsurj := surjOn_chart hN hQ0 hb hL hexp
  have hinj := injOn_chart hN hQ0 hdeg hsurj hexp
  have hΦ := differentiableOn_chart hL
  have h0 : (0 : ℂ) ∈ region Q N := zero_mem_region hN hQ0
  obtain ⟨hd1, hd2⟩ := hasDerivAt_deriv_chart hN hQ0 hL hL0
  let g : ℂ → ℂ := Function.invFunOn (chart N L) (region Q N)
  have hgU : ∀ w ∈ ball (0 : ℂ) 1, g w ∈ region Q N := fun w hw =>
    Function.invFunOn_mem (hsurj hw)
  have hgw : ∀ w ∈ ball (0 : ℂ) 1, chart N L (g w) = w := fun w hw =>
    Function.invFunOn_eq (hsurj hw)
  have hg : ∀ w ∈ ball (0 : ℂ) 1, HasDerivAt g (deriv (chart N L) (g w))⁻¹ w := by
    intro w hw
    have h := Complex.hasDerivAt_invFunOn isOpen_region hΦ hinj (hgU w hw)
    rwa [hgw w hw] at h
  have hball : ball (0 : ℂ) 1 ∈ 𝓝 (0 : ℂ) := ball_mem_nhds 0 one_pos
  have hg0 : g 0 = 0 := by
    have h := hinj.leftInvOn_invFunOn h0
    rwa [chart_zero] at h
  have hgd : HasDerivAt g 1 0 := by
    have h := hg 0 (mem_ball_self one_pos)
    rwa [hg0, hd1, inv_one] at h
  have hg2 : iteratedDeriv 2 g 0 = 2 * (deriv L 0 / N) := by
    have h1 : HasDerivAt (fun w => (deriv (chart N L) (g w))⁻¹)
        (-(-(2 * (deriv L 0 / N)) * 1) / deriv (chart N L) (g 0) ^ 2) 0 := by
      have h2 : HasDerivAt (deriv (chart N L)) (-(2 * (deriv L 0 / N))) (g 0) := by
        rw [hg0]
        exact hd2
      refine (h2.comp 0 hgd).fun_inv ?_
      simp [hg0, hd1]
    have h3 : deriv g =ᶠ[𝓝 0] fun w => (deriv (chart N L) (g w))⁻¹ :=
      Filter.eventually_of_mem hball fun w hw => (hg w hw).deriv
    rw [iteratedDeriv_succ, iteratedDeriv_one, h3.deriv_eq, h1.deriv, hg0, hd1]
    simp
  have hB := MathlibExt.Analysis.Complex.KoebeQuarterWanted.koebe_bieberbach g
    (fun w hw => (hg w hw).differentiableAt.differentiableWithinAt)
    (LeftInvOn.injOn (f₁' := chart N L) hgw) hg0 hgd.deriv
  have hN' : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
  rw [hg2, norm_mul, norm_div, Complex.norm_natCast, Complex.norm_ofNat] at hB
  have h4 : ‖deriv L 0‖ / N ≤ 2 := by linarith
  exact (div_le_iff₀ hN').mp h4

end Chart

/-! ### Lemniscates -/

/-- The polynomial `∏ (1 + (v - a) X)`, the product over `a ∈ s`. -/
private noncomputable def reciprocalPoly (s : Multiset ℂ) (v : ℂ) : Polynomial ℂ :=
  (s.map fun a => 1 + Polynomial.C (v - a) * Polynomial.X).prod

private theorem eval_reciprocalPoly (s : Multiset ℂ) (v u : ℂ) :
    (reciprocalPoly s v).eval u = (s.map fun a => 1 + (v - a) * u).prod := by
  simp [reciprocalPoly, Polynomial.eval_multiset_prod, Multiset.map_map]

private theorem natDegree_reciprocalPoly_le (s : Multiset ℂ) (v : ℂ) :
    (reciprocalPoly s v).natDegree ≤ s.card := by
  induction s using Multiset.induction with
  | empty => simp [reciprocalPoly]
  | cons a s ih =>
    have h1 : (1 + Polynomial.C (v - a) * Polynomial.X : Polynomial ℂ).natDegree ≤ 1 := by
      refine Polynomial.natDegree_add_le_of_degree_le (by simp) ?_
      exact (Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le
    have h2 : reciprocalPoly (a ::ₘ s) v =
        (1 + Polynomial.C (v - a) * Polynomial.X) * reciprocalPoly s v := by
      simp [reciprocalPoly]
    rw [h2, Multiset.card_cons, Nat.add_comm s.card 1]
    exact Polynomial.natDegree_mul_le.trans (add_le_add h1 ih)

private theorem prod_sub_mul_pow (s : Multiset ℂ) (v : ℂ) {u : ℂ} (hu : u ≠ 0) :
    (s.map fun a => v + u⁻¹ - a).prod * u ^ s.card = (reciprocalPoly s v).eval u := by
  rw [eval_reciprocalPoly]
  induction s using Multiset.induction with
  | empty => simp
  | cons a s ih =>
    have h : (v + u⁻¹ - a) * u = 1 + (v - a) * u := by
      field_simp
      ring
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.map_cons, Multiset.prod_cons,
      Multiset.card_cons, pow_succ, ← ih, ← h]
    ring

private theorem sum_map_sub_left (s : Multiset ℂ) (v : ℂ) :
    (s.map fun a => v - a).sum = s.card * v - s.sum := by
  induction s using Multiset.induction with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.sum_cons, ih, Multiset.card_cons, Multiset.sum_cons]
    push_cast
    ring

private theorem isOpen_lemniscate (f : Polynomial ℂ) : IsOpen (lemniscate f) :=
  isOpen_lt f.continuous.norm continuous_const

/-- A connected lemniscate of a monic polynomial lies in the closed disc of radius `2` centred at
the mean of the zeros. -/
private theorem lemniscate_subset_closedBall {f : Polynomial ℂ} (hf : f.Monic)
    (hE : IsConnected (lemniscate f)) :
    lemniscate f ⊆ closedBall (f.roots.sum / f.roots.card) 2 := by
  intro v hv
  have heval : ∀ z, f.eval z = (f.roots.map fun a => z - a).prod := fun z =>
    (IsAlgClosed.splits f).eval_eq_prod_roots_of_monic hf z
  have hN : f.roots.card ≠ 0 := by
    intro h
    have h1 : ‖f.eval v‖ < 1 := hv
    rw [heval, Multiset.card_eq_zero.mp h] at h1
    simp at h1
  have hroots : ∀ a ∈ f.roots, a ∈ lemniscate f := by
    intro a ha
    have h1 : f.eval a = 0 := Polynomial.isRoot_of_mem_roots ha
    simp [lemniscate, h1]
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = reciprocalPoly f.roots v := ⟨_, rfl⟩
  have hQ0 : Q.eval 0 = 1 := by simp [hQ, eval_reciprocalPoly]
  have hout : ∀ u ∈ region Q f.roots.card, u ≠ 0 → v + u⁻¹ ∉ lemniscate f := by
    intro u hu h0 h
    have h1 : ‖f.eval (v + u⁻¹)‖ < 1 := h
    have h2 : ‖u‖ ^ f.roots.card < ‖Q.eval u‖ := hu
    rw [hQ, ← prod_sub_mul_pow _ _ h0, ← heval, norm_mul, norm_pow] at h2
    have h3 : 0 < ‖u‖ ^ f.roots.card := pow_pos (norm_pos_iff.mpr h0) _
    exact absurd h2 (not_lt.mpr (mul_le_of_le_one_left h3.le h1.le))
  have hb : Bornology.IsBounded (region Q f.roots.card) := by
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp (isOpen_lemniscate f) v hv
    refine isBounded_iff_forall_norm_le.mpr ⟨δ⁻¹, fun u hu => ?_⟩
    rcases eq_or_ne u 0 with rfl | h0
    · simpa using hδ.le
    have h1 : δ ≤ ‖u‖⁻¹ := by
      have h2 : v + u⁻¹ ∉ ball v δ := fun h => hout u hu h0 (hball h)
      simpa [mem_ball, dist_eq_norm] using h2
    exact (le_inv_comm₀ hδ (norm_pos_iff.mpr h0)).mp h1
  obtain ⟨L, hL, hL0, hLd, hLe⟩ := exists_log_prod (v := v) isOpen_region
    (zero_mem_region hN hQ0) f.roots fun a ha =>
      exists_log_factor hE.isPreconnected (isOpen_lemniscate f) hv hout (hroots a ha)
  have hdeg : Q.natDegree ≤ f.roots.card := hQ ▸ natDegree_reciprocalPoly_le f.roots v
  have hle := norm_deriv_log_le hN hQ0 hdeg hb hL hL0 fun u hu => by
    rw [hLe u hu, hQ, eval_reciprocalPoly]
  have hN' : (f.roots.card : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  have hN'' : (0 : ℝ) < f.roots.card := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
  rw [hLd, sum_map_sub_left] at hle
  rw [mem_closedBall, dist_eq_norm]
  have h1 : v - f.roots.sum / f.roots.card =
      (f.roots.card * v - f.roots.sum) / f.roots.card := by
    field_simp
  rw [h1, norm_div, Complex.norm_natCast]
  exact (div_le_iff₀ hN'').mpr hle

/--
Resolved true: Pommerenke proved that a connected lemniscate `{z : |f(z)| < 1}` of a monic
polynomial lies in the disc of radius `2` centred at the mean of the zeros of `f`;
erdosproblems.com/1046 states that the answer is yes (its status field says disproved, against its
own text), and plby/lean-proofs (`Erdos1046.lean`) has a formal proof of the formal-conjectures
statement. Source: T. F. Bloom, Erdős Problems, Problem #1046, https://www.erdosproblems.com/1046
(status field DISPROVED, contradicted by the page text); resolution: Ch. Pommerenke, On some
problems by Erdős, Herzog and Piranian, Michigan Math. J. 6 (1959), 221-225, the answer is yes, with
the centre at the centroid of the zeros of f (erdosproblems.com/1046),
https://doi.org/10.1307/mmj/1028998227.
-/
public theorem connectedLemniscateInDiscRadiusTwo_holds : connectedLemniscateInDiscRadiusTwo := by
  intro f hf hE
  refine ⟨f.roots.sum / f.roots.card, ?_⟩
  rw [← interior_closedBall _ (two_ne_zero' ℝ)]
  exact (isOpen_lemniscate f).subset_interior_iff.mpr (lemniscate_subset_closedBall hf hE)

end MathlibExt.Analysis.ConnectedLemniscateRadiusTwoErdosProblem1046Wanted
