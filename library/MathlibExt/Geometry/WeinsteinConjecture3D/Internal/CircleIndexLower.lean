/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.WeinsteinConjecture3D.Internal.CircleSurgery
import MathlibExt.Geometry.WeinsteinConjecture3D.Internal.CircleMinMaxPush
import Mathlib.Tactic

/-!
# Localization at a critical point which cannot be excised

A near-minimizing family can be altered finitely many times if each alteration increases the
height arbitrarily little and moves points arbitrarily little. The parameter space itself may
change. Compactness of the critical points with the upper index bound reduces a local excision
criterion to finitely many such alterations.
-/

@[expose] public section

open Metric Set Module Filter
open scoped Topology ContDiff

namespace MathlibExt.Geometry.WeinsteinConjecture3D.Internal

variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [FiniteDimensional ℝ U]
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
  {k : ℕ} {H c : ℝ} {f : U × W → ℝ}

/- Upper bound on the dimensions of real subspaces of strict negativity of the Hessian. -/
def IndexAtMost (f : U × W → ℝ) (n : ℕ) (x : U × W) : Prop :=
  ∀ N : Submodule ℝ (U × W), (∀ v ∈ N, v ≠ 0 → fderiv ℝ (fderiv ℝ f) x v v < 0) →
    finrank ℝ N ≤ n

private lemma index_high_near {n : ℕ} {x : U × W} (hx : ContDiffAt ℝ ∞ f x)
    (h : ¬ IndexAtMost f n x) : ∀ᶠ y in 𝓝 x, ¬ IndexAtMost f n y := by
  unfold IndexAtMost at h
  push Not at h
  obtain ⟨N, hN, hd⟩ := h
  obtain ⟨b, hbx, _⟩ := exists_negativeBall (n := n + 1) hx hN hd one_pos
  have hb : 0 < 4 * b.ρ := mul_pos (by norm_num) b.ρ_pos
  have hmem : ball b.x (4 * b.ρ) ∈ 𝓝 x := by rw [hbx]; exact ball_mem_nhds _ hb
  filter_upwards [hmem] with y hy hle
  have hneg (v) (hv : v ≠ 0) : fderiv ℝ (fderiv ℝ f) y (b.B v) (b.B v) < 0 :=
    (b.neg _ hy v).trans_lt (mul_neg_of_neg_of_pos (neg_neg_of_pos b.lam_pos)
      (sq_pos_of_pos (norm_pos_iff.mpr hv)))
  have hinj : Function.Injective b.B.toLinearMap := by
    apply (injective_iff_map_eq_zero _).mpr
    intro v hv
    by_contra hv0
    have hn := hneg v hv0
    rw [show b.B v = 0 from hv] at hn
    simp at hn
  have hr := hle b.B.toLinearMap.range (by
    rintro _ ⟨v, rfl⟩ hn
    exact hneg v (fun hv => hn (by rw [hv, map_zero])))
  rw [LinearMap.finrank_range_of_inj hinj, finrank_euclideanSpace_fin] at hr
  omega

private lemma compact_small_index (hf : Differentiable ℝ f)
    (hf' : LocallyLipschitz (fderiv ℝ f)) (hC : IsCeramiAt f c)
    (hsm : ∀ x, fderiv ℝ f x = 0 → f x = c → ContDiffAt ℝ ∞ f x) (n : ℕ) :
    IsCompact {x ∈ critSet f c | IndexAtMost f n x} := by
  have hk := hC.isCompact_critSet hf hf'.continuous
  refine hk.of_isClosed_subset ?_ (fun _ h => h.1)
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro x hx
  by_cases h : x ∈ critSet f c
  · have hn : ¬ IndexAtMost f n x := fun hi => hx ⟨h, hi⟩
    filter_upwards [index_high_near (hsm x h.1 h.2) hn] with y hy
    exact fun h' => hy h'.2
  · filter_upwards [hk.isClosed.isOpen_compl.mem_nhds h] with y hy
    exact fun h' => hy h'.1

variable [MeasurableSpace U] [BorelSpace U]

/- A family with a bound on its height and no fixed ambient sphere dimension. -/
structure LevelFamily (H : ℝ) (k : ℕ) (f : U × W → ℝ) (a : ℝ) where
  /- The complex dimension of the space containing the parameter sphere. -/
  K : ℕ
  /- The set on which the family is defined. -/
  P : Set (U × EuclideanSpace ℂ (Fin K))
  /- The map specifying the family on its parameter set. -/
  g : U × EuclideanSpace ℂ (Fin K) → U × W
  /- The parameter set has order `k`. -/
  param : IsParam k P
  /- The map is continuous and equivariant on `P` and takes the prescribed boundary values. -/
  family : IsFamily H P g
  /- The function is at most `a` everywhere on the image of `P`. -/
  bound : ∀ q ∈ P, f (g q) ≤ a

/- A critical point can be removed locally if there is a fixed neighbourhood such that, for
any prescribed displacement bound, one can move all sufficiently near-minimizing families
uniformly away from the critical points there. The height excess can be doubled, and the
parameter set and its ambient dimension may change. -/
def LocallyRemovable (H : ℝ) (k : ℕ) (f : U × W → ℝ) (c : ℝ) (x : U × W) : Prop :=
  ∃ D ∈ 𝓝 x, ∀ σ : ℝ, 0 < σ → ∃ ρ > (0 : ℝ), ∃ δ > (0 : ℝ),
    ∀ ε ∈ Ioo (0 : ℝ) δ, ∀ g : LevelFamily H k f (c + ε),
      ∃ h : LevelFamily H k f (c + 2 * ε),
        (∀ q ∈ h.P, ∃ p ∈ g.P, dist (h.g q) (g.g p) ≤ σ) ∧
        ∀ q ∈ h.P, ∀ y ∈ D ∩ critSet f c, ρ ≤ dist (h.g q) y

omit [FiniteDimensional ℂ W] in
private lemma near_family (hf : Continuous f) (H : ℝ) (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    Nonempty (LevelFamily H k f (setValue H k f + ε)) := by
  obtain ⟨K, P, g, hp, hg, ha⟩ := exists_family_near_setValue H k hf hε
  exact ⟨⟨K, P, g, hp, hg, ha⟩⟩

omit [FiniteDimensional ℂ W] in
private lemma avoid_finite (hf : Continuous f) (H : ℝ) (k : ℕ) {ι : Type*}
    (D : ι → Set (U × W)) (l : Finset ι)
    (hstep : ∀ i, ∀ σ : ℝ, 0 < σ → ∃ ρ > (0 : ℝ), ∃ δ > (0 : ℝ),
      ∀ ε ∈ Ioo (0 : ℝ) δ, ∀ g : LevelFamily H k f (setValue H k f + ε),
        ∃ h : LevelFamily H k f (setValue H k f + 2 * ε),
          (∀ q ∈ h.P, ∃ p ∈ g.P, dist (h.g q) (g.g p) ≤ σ) ∧
          ∀ q ∈ h.P, ∀ y ∈ D i ∩ critSet f (setValue H k f), ρ ≤ dist (h.g q) y) :
    ∃ ρ > (0 : ℝ), ∀ ε > (0 : ℝ), ∃ g : LevelFamily H k f (setValue H k f + ε),
      ∀ q ∈ g.P, ∀ i ∈ l, ∀ y ∈ D i ∩ critSet f (setValue H k f), ρ ≤ dist (g.g q) y := by
  classical
  induction l using Finset.induction_on with
  | empty =>
    refine ⟨1, one_pos, fun ε hε => ?_⟩
    obtain ⟨g⟩ := near_family hf H k hε
    exact ⟨g, by simp⟩
  | @insert i l _ ih =>
    obtain ⟨r, hr, hprev⟩ := ih
    obtain ⟨s, hs, δ, hδ, hnew⟩ := hstep i (r / 2) (half_pos hr)
    refine ⟨min s (r / 2), lt_min hs (half_pos hr), ?_⟩
    intro ε hε
    let t := min ε δ / 2
    have ht : 0 < t := half_pos (lt_min hε hδ)
    have htδ : t < δ := lt_of_lt_of_le (half_lt_self (lt_min hε hδ)) (min_le_right _ _)
    have hte : 2 * t ≤ ε := by unfold t; linarith [min_le_left ε δ]
    obtain ⟨g, hsep⟩ := hprev t ht
    obtain ⟨h, hclose, hlow⟩ := hnew t ⟨ht, htδ⟩ g
    refine ⟨⟨h.K, h.P, h.g, h.param, h.family, fun q hq => (h.bound q hq).trans
      (add_le_add le_rfl hte)⟩, ?_⟩
    intro q hq j hj y hy
    change min s (r / 2) ≤ dist (h.g q) y
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact (min_le_left _ _).trans (hlow q hq y hy)
    obtain ⟨p, hp, hdist⟩ := hclose q hq
    refine (min_le_right _ _).trans ?_
    linarith [hsep p hp j hj y hy, dist_triangle_left (g.g p) y (h.g q)]

/- At a Cerami min-max level strictly above the boundary values, with a lower bound as in
`IsSetBound`, at least one critical point with the upper index bound is not locally removable. The
invariant function is differentiable with locally Lipschitz derivative and smooth near all critical
points at the level. -/
theorem exists_critical_not_removable (hf : Differentiable ℝ f)
    (hf' : LocallyLipschitz (fderiv ℝ f))
    (hinv : ∀ u w, ∀ z : ℂ, ‖z‖ = 1 → f (u, z • w) = f (u, w)) {β : ℝ}
    (hβ : IsSetBound H k f β)
    (hbd : ∀ v : U, ‖v‖ = 1 → f (H • v, 0) < setValue H k f)
    (hC : IsCeramiAt f (setValue H k f))
    (hsm : ∀ x, fderiv ℝ f x = 0 → f x = setValue H k f → ContDiffAt ℝ ∞ f x) :
    ∃ x ∈ critSet f (setValue H k f), IndexAtMost f (finrank ℝ U + 2 * k + 1) x ∧
      ¬ LocallyRemovable H k f (setValue H k f) x := by
  classical
  by_contra! hn
  let A := {x ∈ critSet f (setValue H k f) | IndexAtMost f (finrank ℝ U + 2 * k + 1) x}
  have hA : IsCompact A := compact_small_index hf hf' hC hsm _
  have hrem (x : A) : LocallyRemovable H k f (setValue H k f) x := hn x x.prop.1 x.prop.2
  unfold LocallyRemovable at hrem
  choose D hd hstep using hrem
  obtain ⟨l, hl⟩ := hA.elim_nhds_subcover' (fun x hx => D ⟨x, hx⟩) (fun x hx => hd ⟨x, hx⟩)
  obtain ⟨r, hr, hsep⟩ := avoid_finite hf.continuous H k D l hstep
  obtain ⟨x, hx, hv, hout, hidx⟩ := exists_critical_setValue_index_away hf hf' hinv hβ hbd hC hsm
    (isOpen_thickening (δ := r / 2) (E := A)) (half_pos hr) (by
      intro ε hε
      obtain ⟨g, hg⟩ := hsep ε hε
      refine ⟨g.K, g.P, g.g, g.param, g.family, g.bound, ?_⟩
      intro q hq y hy
      obtain ⟨z, hz, hzy⟩ := mem_thickening_iff.mp hy
      obtain ⟨i, hi, hzi⟩ := mem_iUnion₂.mp (hl hz)
      have h := hg _ hq i hi z ⟨hzi, hz.1⟩
      linarith [dist_triangle (g.g q) y z])
  exact hout (self_subset_thickening (half_pos hr) _ (show x ∈ A from ⟨⟨hx, hv⟩, hidx⟩))

end MathlibExt.Geometry.WeinsteinConjecture3D.Internal
