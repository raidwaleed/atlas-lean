/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Normed.Module.DoubleDual
import Mathlib.Topology.Algebra.InfiniteSum.Module
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.Normed.Module.Dual
import Mathlib.Analysis.Normed.Module.WeakDual
import Mathlib.Topology.ContinuousMap.ZeroAtInfty

@[expose] public section

namespace MathlibExt.Analysis.FunctionalAnalysis.BanachSpaceWanted

open Set Metric

open scoped ZeroAtInfty

/-! # Krein–Šmulian theorem -/

/-- Real polar of a set `F ⊆ E`: functionals whose real part is at most `1` on `F`. -/
private def ks_rpol {𝕜 : Type*} [RCLike 𝕜] {E : Type*} [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] (F : Set E) : Set (WeakDual 𝕜 E) :=
  {φ | ∀ x ∈ F, RCLike.re (φ x) ≤ 1}

/-- Real polar of a ball: control of real parts on a ball bounds the dual norm. -/
private lemma ks_norm_le_of_rpol {𝕜 : Type*} [RCLike 𝕜] {E : Type*} [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] {ρ : ℝ} (hρ : 0 < ρ) {φ : WeakDual 𝕜 E}
    (h : ∀ x : E, ‖x‖ ≤ ρ → RCLike.re (φ x) ≤ 1) :
    ‖WeakDual.toStrongDual φ‖ ≤ ρ⁻¹ := by
  have hmem : WeakDual.toStrongDual φ ∈ StrongDual.polar 𝕜 (closedBall (0 : E) ρ) := by
    rw [StrongDual.mem_polar_iff]
    intro x hx
    -- Rotate `x` so that `φ x` becomes the real number `‖φ x‖`.
    obtain ⟨c, hc, hcx⟩ := RCLike.exists_norm_eq_mul_self (φ x)
    have h1 := h (c • x) (by rwa [norm_smul, hc, one_mul, ← mem_closedBall_zero_iff])
    rwa [map_smul, smul_eq_mul, ← hcx, RCLike.ofReal_re] at h1
  rw [NormedSpace.polar_closedBall hρ] at hmem
  exact mem_closedBall_zero_iff.mp hmem

/-- Sublevel sets of real parts of evaluations are weak-* closed. -/
private lemma ks_isClosed_re_le {𝕜 : Type*} [RCLike 𝕜] {E : Type*} [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] (x : E) (c : ℝ) :
    IsClosed {φ : WeakDual 𝕜 E | RCLike.re (φ x) ≤ c} :=
  isClosed_le (RCLike.continuous_re.comp (WeakDual.eval_continuous x)) continuous_const

/-- Superlevel sets of real parts of evaluations are weak-* closed. -/
private lemma ks_isClosed_le_re {𝕜 : Type*} [RCLike 𝕜] {E : Type*} [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] (x : E) (c : ℝ) :
    IsClosed {φ : WeakDual 𝕜 E | c ≤ RCLike.re (φ x)} :=
  isClosed_le continuous_const (RCLike.continuous_re.comp (WeakDual.eval_continuous x))

/-- Real polars are weak-* closed. -/
private lemma ks_isClosed_rpol {𝕜 : Type*} [RCLike 𝕜] {E : Type*} [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] (F : Set E) : IsClosed (ks_rpol (𝕜 := 𝕜) F) := by
  have heq : ks_rpol (𝕜 := 𝕜) F
      = ⋂ x ∈ F, {φ : WeakDual 𝕜 E | RCLike.re (φ x) ≤ 1} := by
    ext φ
    simp [ks_rpol]
  rw [heq]
  exact isClosed_biInter fun x _ => ks_isClosed_re_le x 1

/-- A norm gap: if `0 ∉ K` and `K ∩ B 1` is closed, dual norms on `K` stay above
some positive `δ ≤ 1`. -/
private lemma ks_norm_gap {𝕜 : Type*} [RCLike 𝕜] {E : Type*} [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] {K : Set (WeakDual 𝕜 E)} (h0 : (0 : WeakDual 𝕜 E) ∉ K)
    (hcl : IsClosed (K ∩ WeakDual.toStrongDual ⁻¹' closedBall (0 : StrongDual 𝕜 E) 1)) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧
      ∀ φ : WeakDual 𝕜 E, φ ∈ K → δ < ‖WeakDual.toStrongDual φ‖ := by
  have hev : ∀ᶠ ψ : StrongDual 𝕜 E in nhds 0, StrongDual.toWeakDual ψ ∈
      (K ∩ WeakDual.toStrongDual ⁻¹' closedBall (0 : StrongDual 𝕜 E) 1)ᶜ :=
    NormedSpace.Dual.toWeakDual_continuous.continuousAt.eventually_mem
      (hcl.isOpen_compl.mem_nhds (by rw [map_zero]; exact fun h => h0 h.1))
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1 hev
  refine ⟨min (ε / 2) 1, by positivity, min_le_right _ _, fun φ hφ => ?_⟩
  by_contra! hcon
  exact hball (WeakDual.toStrongDual φ) (mem_ball_zero_iff.2
    (hcon.trans_lt ((min_le_left _ _).trans_lt (half_lt_self hε))))
      ⟨hφ, mem_closedBall_zero_iff.2 (hcon.trans (min_le_right _ _))⟩

/-- One step of the Banach–Dieudonné construction. Suppose `K` meets every closed ball of
positive radius about `0` in a weak-* closed set, `r` and `R` are positive, and no `φ ∈ K` with
`‖φ‖ ≤ r` lies in the real polar of `G`. Then there is a finite set `F` of vectors of norm at most
`r⁻¹` such that no `φ ∈ K` with `‖φ‖ ≤ R` lies in the real polar of `G ∪ F`. -/
private lemma ks_step {𝕜 : Type*} [RCLike 𝕜] {E : Type*} [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] {K : Set (WeakDual 𝕜 E)}
    (hK : ∀ r : ℝ, 0 < r →
      IsClosed (K ∩ WeakDual.toStrongDual ⁻¹' closedBall (0 : StrongDual 𝕜 E) r))
    {r R : ℝ} (hr : 0 < r) (hR : 0 < R) {G : Finset E}
    (hempty : K ∩ WeakDual.toStrongDual ⁻¹' closedBall (0 : StrongDual 𝕜 E) r
      ∩ ks_rpol (𝕜 := 𝕜) ↑G = ∅) :
    ∃ F : Finset E, (∀ x ∈ F, ‖x‖ ≤ r⁻¹) ∧
      K ∩ WeakDual.toStrongDual ⁻¹' closedBall (0 : StrongDual 𝕜 E) R
        ∩ ks_rpol (𝕜 := 𝕜) (↑G ∪ ↑F) = ∅ := by
  classical
  have hQ : IsCompact (K ∩ WeakDual.toStrongDual ⁻¹'
      closedBall (0 : StrongDual 𝕜 E) R ∩ ks_rpol (𝕜 := 𝕜) ↑G) :=
    (WeakDual.isCompact_closedBall 0 _).of_isClosed_subset
      ((hK _ hR).inter (ks_isClosed_rpol _)) fun φ h => h.1.2
  obtain ⟨u, hu⟩ := hQ.elim_finite_subfamily_closed
    (fun v : ↥(closedBall (0 : E) r⁻¹) => {φ : WeakDual 𝕜 E | RCLike.re (φ v.val) ≤ 1})
    (fun v => ks_isClosed_re_le v.val 1) (by
      refine Set.disjoint_left.2 fun φ hφ hmem => (hempty ▸ Set.notMem_empty φ :) ?_
      have hnorm := ks_norm_le_of_rpol (inv_pos.mpr hr) fun x hx =>
        (Set.mem_iInter.mp hmem) ⟨x, mem_closedBall_zero_iff.mpr hx⟩
      rw [inv_inv] at hnorm
      exact ⟨⟨hφ.1.1, mem_closedBall_zero_iff.2 hnorm⟩, hφ.2⟩)
  refine ⟨u.image Subtype.val, fun x hx => ?_, Set.eq_empty_iff_forall_notMem.mpr ?_⟩
  · obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hx
    exact mem_closedBall_zero_iff.mp v.property
  · rintro φ ⟨hKB, hrpol⟩
    exact Set.disjoint_left.mp hu ⟨hKB, fun x hx => hrpol x (.inl hx)⟩
      (Set.mem_iInter₂.2 fun v hv => hrpol _ (.inr (Finset.mem_image_of_mem _ hv)))

/-- The null family. Suppose `K` meets every closed ball of positive radius about `0` in a
weak-* closed set, `δ` is positive, and `K` misses the closed ball of radius `δ` about `0`. Then
there is a set `T` of vectors of norm at most `δ⁻¹`, only finitely many of them of norm at least `ε`
for each `ε > 0`, such that every `φ ∈ K` has real part greater than `1` at some vector of `T`. -/
private lemma ks_null_family {𝕜 : Type*} [RCLike 𝕜] {E : Type*} [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] {K : Set (WeakDual 𝕜 E)}
    (hK : ∀ r : ℝ, 0 < r →
      IsClosed (K ∩ WeakDual.toStrongDual ⁻¹' closedBall (0 : StrongDual 𝕜 E) r))
    {δ : ℝ} (hδ : 0 < δ)
    (hKδ : K ∩ WeakDual.toStrongDual ⁻¹' closedBall (0 : StrongDual 𝕜 E) δ = ∅) :
    ∃ T : Set E, (∀ ε : ℝ, 0 < ε → {x ∈ T | ε ≤ ‖x‖}.Finite) ∧
      (∀ x ∈ T, ‖x‖ ≤ δ⁻¹) ∧
      (∀ φ : WeakDual 𝕜 E, φ ∈ K → ∃ x ∈ T, 1 < RCLike.re (φ x)) := by
  classical
  -- Increasing finite sets `s m` whose real polars miss `K` in the ball of radius `δ * (m + 1)`;
  -- the vectors added at stage `m` have norm at most `(δ * (m + 1))⁻¹`.
  let P (m : ℕ) := {G : Finset E // K ∩ WeakDual.toStrongDual ⁻¹'
    closedBall (0 : StrongDual 𝕜 E) (δ * (m + 1)) ∩ ks_rpol (𝕜 := 𝕜) ↑G = ∅}
  have step (m : ℕ) (G : P m) : ∃ G' : P (m + 1), G.1 ⊆ G'.1 ∧
      ∀ x ∈ G'.1, x ∈ G.1 ∨ ‖x‖ ≤ (δ * (m + 1))⁻¹ := by
    obtain ⟨F, hF, hFe⟩ := ks_step hK (by positivity)
      (by positivity : 0 < δ * (((m + 1 : ℕ) : ℝ) + 1)) G.2
    exact ⟨⟨G.1 ∪ F, by rwa [Finset.coe_union]⟩, Finset.subset_union_left,
      fun x hx => (Finset.mem_union.1 hx).imp_right (hF x)⟩
  choose next hsub hnew using step
  have hP0 : K ∩ WeakDual.toStrongDual ⁻¹' closedBall (0 : StrongDual 𝕜 E) (δ * ((0 : ℕ) + 1))
      ∩ ks_rpol (𝕜 := 𝕜) ↑(∅ : Finset E) = ∅ := by
    rw [Nat.cast_zero, zero_add, mul_one, hKδ, Set.empty_inter]
  let s (m : ℕ) : P m := m.rec ⟨∅, hP0⟩ next
  have hmono : Monotone fun m => (s m).1 := monotone_nat_of_le_succ fun m => hsub m (s m)
  have hsmall (N n : ℕ) : ∀ x ∈ (s n).1, x ∈ (s N).1 ∨ ‖x‖ ≤ (δ * (N + 1))⁻¹ := by
    induction n with
    | zero => exact fun x hx => .inl (hmono N.zero_le hx)
    | succ n ih =>
      intro x hx
      rcases le_or_gt (n + 1) N with hn | hn
      · exact .inl (hmono hn hx)
      · refine (hnew n (s n) x hx).elim (ih x) fun h => .inr (h.trans ?_)
        have : (N : ℝ) ≤ n := by exact_mod_cast Nat.lt_succ_iff.1 hn
        gcongr
  refine ⟨⋃ n, ↑(s n).1, fun ε hε => ?_, fun x hx => ?_, fun φ hφ => ?_⟩
  · obtain ⟨N, hN⟩ := exists_nat_gt (δ⁻¹ / ε)
    refine (s N).1.finite_toSet.subset fun x ⟨hx, hxε⟩ => ?_
    obtain ⟨n, hn⟩ := Set.mem_iUnion.1 hx
    refine (hsmall N n x hn).resolve_right fun h => absurd (hxε.trans h) (not_le.2 ?_)
    rw [div_lt_iff₀ hε] at hN
    rw [mul_inv, ← div_eq_mul_inv, div_lt_iff₀ (by positivity)]
    linarith
  · obtain ⟨n, hn⟩ := Set.mem_iUnion.1 hx
    simpa [s] using hsmall 0 n x hn
  · obtain ⟨N, hN⟩ := exists_nat_ge (‖WeakDual.toStrongDual φ‖ / δ)
    rw [div_le_iff₀' hδ] at hN
    by_contra! h
    exact Set.notMem_empty φ ((s N).2 ▸ ⟨⟨hφ, mem_closedBall_zero_iff.2 (by linarith)⟩,
      fun x hx => h x (Set.mem_iUnion.2 ⟨N, hx⟩)⟩)

/-- For a family `x : ι → E` on a discrete space `ι` that tends to `0` along the cofinite filter,
the real linear map from `WeakDual 𝕜 E` to `C₀(ι, ℝ)` sending `φ` to `p ↦ re (φ (x p))`. -/
private noncomputable def ks_c0lin {𝕜 : Type*} [RCLike 𝕜] {E : Type*} [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] {ι : Type*} [TopologicalSpace ι] [DiscreteTopology ι] {x : ι → E}
    (hx0 : Filter.Tendsto x Filter.cofinite (nhds 0)) : WeakDual 𝕜 E →ₗ[ℝ] C₀(ι, ℝ) where
  toFun φ := ⟨⟨fun p => RCLike.re (φ (x p)), continuous_of_discreteTopology⟩, by
    rw [Filter.cocompact_eq_cofinite]
    simpa [Function.comp_def] using ((RCLike.continuous_re.comp
      (WeakDual.toStrongDual φ).continuous).tendsto 0).comp hx0⟩
  map_add' φ ψ := by
    ext p
    exact map_add RCLike.re (φ (x p)) (ψ (x p))
  map_smul' c φ := by
    ext p
    exact RCLike.smul_re c (φ (x p))

/-- The absolute value of `y : C₀(ι, ℝ)` at any point is at most the norm of `y`. -/
private lemma ks_c0norm {ι : Type*} [TopologicalSpace ι] (y : C₀(ι, ℝ)) (p : ι) : |y p| ≤ ‖y‖ :=
  (BoundedContinuousFunction.norm_coe_le_norm y.toBCF p).trans_eq
    ZeroAtInftyContinuousMap.norm_toBCF_eq_norm

/-- If `C` is nonnegative and `‖y q‖ ≤ C` at every point `q`, then `y : C₀(ι, ℝ)` has norm at
most `C`. -/
private lemma ks_c0norm_le {ι : Type*} [TopologicalSpace ι] {y : C₀(ι, ℝ)} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ q, ‖y q‖ ≤ C) : ‖y‖ ≤ C := by
  rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
  exact (BoundedContinuousFunction.norm_le hC).2 h

/-- Indicator of the singleton `{p}` in `C₀(ι, ℝ)`, for a discrete space `ι`. -/
private noncomputable def ks_ind {ι : Type*} [TopologicalSpace ι] [DiscreteTopology ι] (p : ι) :
    C₀(ι, ℝ) :=
  ⟨⟨Set.indicator {p} (fun _ => (1 : ℝ)), continuous_of_discreteTopology⟩, by
    rw [Filter.cocompact_eq_cofinite]
    exact tendsto_const_nhds.congr' ((Filter.eventually_cofinite_ne p).mono fun q hq =>
      (Set.indicator_of_notMem (s := {p}) (f := fun _ => (1 : ℝ)) hq).symm)⟩

/-- At a point `q` of a discrete space, the finite combination `∑ p ∈ S, c p • ks_ind p` takes the
value `c q` if `q ∈ S` and `0` otherwise. -/
private lemma ks_sum_smul_ind_apply {ι : Type*} [TopologicalSpace ι] [DiscreteTopology ι]
    [DecidableEq ι] (S : Finset ι) (c : ι → ℝ) (q : ι) :
    (∑ p ∈ S, c p • ks_ind p) q = if q ∈ S then c q else 0 := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, add_apply, ih]
    change c a * Set.indicator {a} (fun _ => (1 : ℝ)) q + _ = _
    rcases eq_or_ne q a with rfl | hqa
    · simp [ha]
    · simp [hqa]

/-- For a discrete space `ι` and a continuous linear functional `f` on `C₀(ι, ℝ)`, the weights
`f (ks_ind p)` are absolutely summable. -/
private lemma ks_summable_weights {ι : Type*} [TopologicalSpace ι] [DiscreteTopology ι]
    (f : C₀(ι, ℝ) →L[ℝ] ℝ) : Summable (fun p => |f (ks_ind p)|) := by
  classical
  choose c hc hcx using fun p => RCLike.exists_norm_eq_mul_self (f (ks_ind p))
  refine summable_of_sum_le (c := ‖f‖) (fun _ => abs_nonneg _) fun S => ?_
  calc ∑ p ∈ S, |f (ks_ind p)| = f (∑ p ∈ S, c p • ks_ind p) := by
        rw [map_sum]
        exact Finset.sum_congr rfl fun p _ => (hcx p).trans (map_smul f _ _).symm
    _ ≤ ‖f‖ * ‖∑ p ∈ S, c p • ks_ind p‖ := (le_abs_self _).trans (f.le_opNorm _)
    _ ≤ ‖f‖ := mul_le_of_le_one_right (norm_nonneg f) (ks_c0norm_le zero_le_one fun q => by
        rw [ks_sum_smul_ind_apply]
        split_ifs <;> simp [hc])

/-- For a discrete space `ι` and a continuous linear functional `f` on `C₀(ι, ℝ)`, the products
`f (ks_ind p) * y p` sum to `f y`. -/
private lemma ks_hasSum_weights {ι : Type*} [TopologicalSpace ι] [DiscreteTopology ι]
    (f : C₀(ι, ℝ) →L[ℝ] ℝ) (y : C₀(ι, ℝ)) :
    HasSum (fun p => f (ks_ind p) * y p) (f y) := by
  classical
  have hlim : HasSum (fun p => y p • ks_ind p) y := by
    refine Metric.tendsto_nhds.2 fun ε hε => ?_
    have h0 := y.2
    rw [Filter.cocompact_eq_cofinite] at h0
    have hfin := Filter.eventually_cofinite.1 (h0.eventually (Metric.ball_mem_nhds 0 (half_pos hε)))
    filter_upwards [Filter.eventually_ge_atTop hfin.toFinset] with S hS
    rw [dist_eq_norm]
    refine (ks_c0norm_le (half_pos hε).le fun q => ?_).trans_lt (half_lt_self hε)
    rw [sub_apply, ks_sum_smul_ind_apply]
    split_ifs with hq
    · rw [sub_self, norm_zero]
      positivity
    · rw [zero_sub, norm_neg, ← dist_zero_right]
      by_contra! h
      exact hq (hS (hfin.mem_toFinset.2 (not_lt.2 h.le)))
  simpa [mul_comm] using hlim.mapL f

/-- Hahn–Banach separation in `C₀(ι, ℝ)`. Let `E` be complete, let `K` be convex over `ℝ`, and let
`x : ι → E` be a family on a discrete space `ι` that tends to `0` along the cofinite filter, with
every `‖x p‖` at most `C`. If each `φ ∈ K` has `1 < re (φ (x p))` for some `p`, then some vector `z`
and some `u > 0` satisfy `u ≤ re (φ z)` for all `φ ∈ K`. -/
private lemma ks_separation_of_null_family {𝕜 : Type*} [RCLike 𝕜] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E] {K : Set (WeakDual 𝕜 E)}
    (hKconv : Convex ℝ K) {ι : Type*} [TopologicalSpace ι] [DiscreteTopology ι] {x : ι → E}
    (hx0 : Filter.Tendsto x Filter.cofinite (nhds 0)) {C : ℝ} (hxb : ∀ p, ‖x p‖ ≤ C)
    (hdet : ∀ φ : WeakDual 𝕜 E, φ ∈ K → ∃ p, 1 < RCLike.re (φ (x p))) :
    ∃ z : E, ∃ u : ℝ, 0 < u ∧ ∀ φ : WeakDual 𝕜 E, φ ∈ K → u ≤ RCLike.re (φ z) := by
  have hdisj : Disjoint (ball (0 : C₀(ι, ℝ)) 1) ((ks_c0lin hx0) '' K) := by
    rw [Set.disjoint_left]
    rintro _ hg ⟨φ, hφK, rfl⟩
    obtain ⟨p, hp⟩ := hdet φ hφK
    exact absurd (hp.trans_le ((le_abs_self _).trans (ks_c0norm (ks_c0lin hx0 φ) p)))
      (mem_ball_zero_iff.mp hg).not_gt
  have himgconv : Convex ℝ ((ks_c0lin hx0) '' K) := by
    refine Convex.linear_image ?_ (ks_c0lin hx0)
    exact hKconv
  obtain ⟨f, u, hfu_ball, hfu_K⟩ := geometric_hahn_banach_open
    (convex_ball (0 : C₀(ι, ℝ)) 1) isOpen_ball himgconv hdisj
  have hsumm : Summable (fun p => (↑(f (ks_ind p)) : 𝕜) • x p) :=
    Summable.of_norm_bounded ((ks_summable_weights f).mul_right C) fun p => by
      rw [norm_smul, RCLike.norm_ofReal]
      exact mul_le_mul_of_nonneg_left (hxb p) (abs_nonneg _)
  refine ⟨∑' p, (↑(f (ks_ind p)) : 𝕜) • x p, u, by simpa using hfu_ball 0 (by simp),
    fun φ hφ => (hfu_K _ ⟨φ, hφ, rfl⟩).trans_eq ?_⟩
  have h1 := (hsumm.hasSum.mapL (WeakDual.toStrongDual φ)).mapL (RCLike.reCLM (K := 𝕜))
  have h2 : ∀ p, f (ks_ind p) * ks_c0lin hx0 φ p = RCLike.reCLM (K := 𝕜)
      (WeakDual.toStrongDual φ ((↑(f (ks_ind p)) : 𝕜) • x p)) := fun p => by
    rw [map_smul, smul_eq_mul, RCLike.reCLM_apply, RCLike.re_ofReal_mul]
    rfl
  exact (ks_hasSum_weights f (ks_c0lin hx0 φ)).unique (h1.congr_fun h2)

/-- Separation: positive lower bound for real parts on `K`. -/
private lemma ks_separation {𝕜 : Type*} [RCLike 𝕜] {E : Type*} [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] [CompleteSpace E] {K : Set (WeakDual 𝕜 E)}
    (hKconv : Convex ℝ K) (h0 : (0 : WeakDual 𝕜 E) ∉ K)
    (hK : ∀ r : ℝ, 0 < r →
      IsClosed (K ∩ WeakDual.toStrongDual ⁻¹' closedBall (0 : StrongDual 𝕜 E) r)) :
    ∃ x : E, ∃ u : ℝ, 0 < u ∧ ∀ φ : WeakDual 𝕜 E, φ ∈ K → u ≤ RCLike.re (φ x) := by
  obtain ⟨δ, hδ, -, hgap⟩ := ks_norm_gap h0 (hK 1 zero_lt_one)
  obtain ⟨T, hTfin, hTb, hTdet⟩ := ks_null_family hK hδ (Set.eq_empty_iff_forall_notMem.2
    fun φ hφ => (hgap φ hφ.1).not_ge (mem_closedBall_zero_iff.mp hφ.2))
  -- Index the family by `T` itself, with the discrete topology.
  let _ : TopologicalSpace T := ⊥
  have : DiscreteTopology T := ⟨rfl⟩
  refine ks_separation_of_null_family hKconv (x := (Subtype.val : T → E)) ?_
    (fun p => hTb p p.2) fun φ hφ => (hTdet φ hφ).elim fun x hx => ⟨⟨x, hx.1⟩, hx.2⟩
  refine Metric.tendsto_nhds.2 fun ε hε => Filter.eventually_cofinite.2 ?_
  refine ((hTfin ε hε).preimage Subtype.val_injective.injOn).subset fun x hx => ⟨x.2, ?_⟩
  simpa using hx

/-- `0` is not in the weak-* closure of `K`. -/
private lemma ks_zero_notMem_closure {𝕜 : Type*} [RCLike 𝕜] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
    {K : Set (WeakDual 𝕜 E)} (hKconv : Convex ℝ K) (h0 : (0 : WeakDual 𝕜 E) ∉ K)
    (hK : ∀ r : ℝ, 0 < r →
      IsClosed (K ∩ WeakDual.toStrongDual ⁻¹' closedBall (0 : StrongDual 𝕜 E) r)) :
    (0 : WeakDual 𝕜 E) ∉ closure K := by
  obtain ⟨x, u, hu, hbound⟩ := ks_separation hKconv h0 hK
  intro hmem
  have h0le : u ≤ RCLike.re ((0 : StrongDual 𝕜 E) x) :=
    closure_minimal (fun φ hφ => hbound φ hφ) (ks_isClosed_le_re x u) hmem
  rw [zero_apply, map_zero] at h0le
  exact h0le.not_gt hu

/--
**Krein–Smulian theorem.** Let $E$ be a Banach space over $\mathbb{K} = \mathbb{R}$ or
$\mathbb{C}$, and let $C$ be a subset of its dual $E^*$ that is convex over $\mathbb{R}$. Then $C$
is weak-star closed if and only if, for every $r > 0$, the set
$\{\varphi \in C : \|\varphi\| \le r\}$ is weak-star closed.

Proves `Wanted` entry `krein_smulian`.

Source: M. Krein
and V. Smulian, Ann. of Math. 41 (1940) 556-583; Dunford-Schwartz I; Lean states `RCLike` Banach
case with `Convex ℝ s` and closedBall intersections. -/
theorem krein_smulian
    {𝕜 : Type*} [RCLike 𝕜]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
    {s : Set (WeakDual 𝕜 E)} (hs : Convex ℝ s) :
    IsClosed s ↔
      ∀ (r : ℝ) (_ : 0 < r),
        IsClosed
          (s ∩ WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual 𝕜 E) r) := by
  refine ⟨fun hclosed r _ => hclosed.inter (WeakDual.isClosed_closedBall 0 r), fun hball => ?_⟩
  rw [← closure_subset_iff_isClosed]
  intro φ₀ hφ₀
  by_contra hφ₀out
  refine ks_zero_notMem_closure (K := (Homeomorph.addRight φ₀) ⁻¹' s) ?_ ?_ (fun r hr => ?_) ?_
  · intro a ha b hb α β hα hβ hαβ
    have h := hs ha hb hα hβ hαβ
    rw [Homeomorph.coe_addRight, smul_add, smul_add, add_add_add_comm] at h
    rwa [Convex.combo_self hαβ φ₀] at h
  · simpa using hφ₀out
  · have hset : (Homeomorph.addRight φ₀) ⁻¹' s ∩
          WeakDual.toStrongDual ⁻¹' closedBall (0 : StrongDual 𝕜 E) r
        = (Homeomorph.addRight φ₀) ⁻¹' (s ∩ WeakDual.toStrongDual ⁻¹'
            closedBall (0 : StrongDual 𝕜 E) (r + ‖WeakDual.toStrongDual φ₀‖))
          ∩ WeakDual.toStrongDual ⁻¹' closedBall (0 : StrongDual 𝕜 E) r := by
      ext ψ
      refine ⟨fun ⟨hψs, hψr⟩ => ⟨⟨hψs, mem_closedBall_zero_iff.2 ?_⟩, hψr⟩,
        fun ⟨⟨hψs, _⟩, hψr⟩ => ⟨hψs, hψr⟩⟩
      exact (norm_add_le (WeakDual.toStrongDual ψ) (WeakDual.toStrongDual φ₀)).trans
        (add_le_add (mem_closedBall_zero_iff.mp hψr) le_rfl)
    rw [hset]
    exact ((hball _ (by positivity)).preimage (Homeomorph.addRight φ₀).continuous).inter
      (WeakDual.isClosed_closedBall 0 r)
  · rw [← (Homeomorph.addRight φ₀).preimage_closure]
    simpa using hφ₀

end MathlibExt.Analysis.FunctionalAnalysis.BanachSpaceWanted
