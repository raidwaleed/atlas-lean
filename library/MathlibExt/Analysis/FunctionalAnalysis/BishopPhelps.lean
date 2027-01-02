/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Normed.Module.DoubleDual
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Module.RCLike.Extend
import Mathlib.Order.CompletePartialOrder
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section

section
namespace MathlibExt.Analysis.FunctionalAnalysis.BanachSpaceWanted

open Set Metric
open Filter

/-- An Ekeland-type lemma for linear functions on the closed unit ball: for a continuous linear
functional `f` on a real Banach space and `ε > 0`, some point `x₁` of the closed unit ball satisfies
`f b - f x₁ ≤ ε * dist b x₁` for every `b` in the closed unit ball. -/
private theorem ekeland_linear_aux
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (f : F →L[ℝ] ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ x₁ ∈ closedBall (0 : F) 1, ∀ b ∈ closedBall (0 : F) 1, f b - f x₁ ≤ ε * dist b x₁ := by
  let S : F → Set F := fun x => {z ∈ closedBall 0 1 | f x + ε * dist z x ≤ f z}
  have hclosed (x : F) : IsClosed (S x) :=
    isClosed_closedBall.inter (isClosed_le (by fun_prop) f.continuous)
  have hself {x : F} (hx : x ∈ closedBall (0 : F) 1) : x ∈ S x := ⟨hx, by simp⟩
  have htrans {x y : F} (hy : y ∈ S x) : S y ⊆ S x := fun z hz =>
    ⟨hz.1, by linarith [hy.2, hz.2, mul_le_mul_of_nonneg_left (dist_triangle z y x) hε.le]⟩
  have hstep (n : ℕ) (x : closedBall (0 : F) 1) :
      ∃ y : closedBall (0 : F) 1, (y : F) ∈ S x ∧ ∀ z ∈ S x, f z ≤ f y + ε * (1 / 2) ^ n := by
    have hbdd : BddAbove (f '' S x) := ⟨‖f‖, by
      rintro _ ⟨z, hz, rfl⟩
      exact (le_abs_self _).trans (f.unit_le_opNorm z (mem_closedBall_zero_iff.1 hz.1))⟩
    obtain ⟨_, ⟨y, hy, rfl⟩, hlt⟩ := exists_lt_of_lt_csSup (Set.Nonempty.image f ⟨_, hself x.2⟩)
      (sub_lt_self (sSup (f '' S x)) (show 0 < ε * (1 / 2) ^ n by positivity))
    exact ⟨⟨y, hy.1⟩, hy, fun z hz => by linarith [le_csSup hbdd ⟨z, hz, rfl⟩]⟩
  choose g hgS hg using hstep
  let u : ℕ → closedBall (0 : F) 1 := Nat.rec ⟨0, by simp⟩ g
  have hanti : Antitone fun n => S (u n).1 :=
    antitone_nat_of_succ_le fun n => htrans (x := (u n).1) (hgS n (u n))
  have hdist {n : ℕ} {z : F} (hz : z ∈ S (u (n + 1)).1) : dist z (u (n + 1)).1 ≤ (1 / 2) ^ n := by
    have h := hg n (u n) z (hanti n.le_succ hz)
    exact le_of_mul_le_mul_left (by linarith [hz.2, show f (g n (u n)) = f (u (n + 1)) from rfl]) hε
  have hmem (m n : ℕ) (h : m ≤ n) : (u n).1 ∈ S (u m).1 := hanti h (hself (u n).2)
  obtain ⟨x₁, hx₁⟩ := cauchySeq_tendsto_of_complete <|
    cauchySeq_of_le_geometric (f := fun n => (u (n + 1)).1) (1 / 2) 1 (by norm_num) fun n => by
      rw [dist_comm, one_mul]
      exact hdist (hmem _ _ (n + 1).le_succ)
  have hx₁S (n : ℕ) : x₁ ∈ S (u (n + 1)).1 := (hclosed _).mem_of_tendsto hx₁ <|
    Filter.eventually_atTop.2 ⟨n, fun m hm => hmem _ _ (Nat.succ_le_succ hm)⟩
  refine ⟨x₁, (hx₁S 0).1, fun b hb => ?_⟩
  by_contra! h
  have hbS : b ∈ S x₁ := ⟨hb, by linarith⟩
  have hlim : Tendsto (fun n => (u (n + 1)).1) atTop (nhds b) := by
    refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg)
      (fun n => ?_) (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
        (by norm_num)))
    rw [dist_comm]
    exact hdist (htrans (hx₁S n) hbS)
  simp [tendsto_nhds_unique hlim hx₁] at h

/-- For a real Banach space `F`, the functionals that attain their norm on the closed unit ball are
dense in `StrongDual ℝ F`. Given `f` and a radius `r > 0`, take the point `x₁` of the closed unit
ball that `ekeland_linear_aux` gives for `ε = r / 2`. Then `geometric_hahn_banach_open` separates
the pairs `(w, t)` with `ε * dist w x₁ < t` from those with `w` in the closed unit ball and
`t ≤ f w - f x₁`. The slope `k` of the separating hyperplane has norm at most `ε`, and `f - k`
attains its norm at `x₁`. -/
private theorem bishop_phelps_real_dense
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] :
    Dense { f : StrongDual ℝ F | ∃ x ∈ Metric.closedBall (0 : F) 1, ‖f x‖ = ‖f‖ } := by
  refine Metric.dense_iff.2 fun f r hr => ?_
  obtain ⟨x₁, hx₁, hmax⟩ := ekeland_linear_aux f (half_pos hr)
  obtain ⟨φ, u, hA, hC⟩ := geometric_hahn_banach_open
    (((convexOn_univ_dist x₁).smul (half_pos hr).le).convex_strict_epigraph)
    (by simpa using isOpen_lt (by fun_prop) continuous_snd)
    (((f.toLinearMap.concaveOn (convex_closedBall 0 1)).add_const (-f x₁)).convex_hypograph)
    (Set.disjoint_left.2 fun p hp hq => (hp.2.trans_le hq.2).not_ge
      (by simpa [sub_eq_add_neg] using hmax _ hq.1))
  set α := φ (0, 1)
  let h : StrongDual ℝ F := φ.comp (.inl ℝ F ℝ)
  have hφ (w : F) (t : ℝ) : φ (w, t) = h w + t * α := by
    rw [← smul_eq_mul, ← map_smul]
    simp [h, ← map_add]
  replace hA (w : F) (t : ℝ) (ht : r / 2 * dist w x₁ < t) : h w + t * α < u :=
    hφ w t ▸ hA (w, t) ⟨mem_univ _, ht⟩
  replace hC (w : F) (hw : w ∈ closedBall (0 : F) 1) : u ≤ h w + (f w - f x₁) * α :=
    hφ w _ ▸ hC (w, f w - f x₁) ⟨hw, (sub_eq_add_neg _ _).le⟩
  have hx₁u : u ≤ h x₁ := by simpa using hC x₁ hx₁
  have hα : α < 0 := by linarith [hA x₁ 1 (by simp)]
  have hdiv (x : ℝ) : x / -α * α = -x := by
    rw [div_neg, neg_mul, div_mul_cancel₀ _ hα.ne]
  have hux₁ : h x₁ ≤ u := by
    by_contra! hlt
    have := hA x₁ ((h x₁ - u) / -α) (by simpa using div_pos (sub_pos.2 hlt) (neg_pos.2 hα))
    linarith [hdiv (h x₁ - u)]
  have hhz (z : F) : h z ≤ r / 2 * ‖z‖ * -α := by
    by_contra! hlt
    have := hA (x₁ + z) (h z / -α) (by simpa [lt_div_iff₀ (neg_pos.2 hα)] using hlt)
    linarith [hdiv (h z), map_add h x₁ z]
  set g : StrongDual ℝ F := f + α⁻¹ • h
  have hg (w : F) (hw : w ∈ closedBall (0 : F) 1) : g w ≤ g x₁ := by
    have := div_le_div_of_nonpos_of_le hα.le (hux₁.trans (hC w hw))
    rw [add_div, mul_div_cancel_right₀ _ hα.ne] at this
    simp only [g, add_apply, smul_apply, smul_eq_mul, inv_mul_eq_div]
    linarith
  refine ⟨g, ?_, x₁, hx₁, le_antisymm (g.unit_le_opNorm x₁ (mem_closedBall_zero_iff.1 hx₁)) ?_⟩
  · have hle : ‖α⁻¹ • h‖ ≤ r / 2 :=
      ContinuousLinearMap.opNorm_le_bound _ (half_pos hr).le fun z => by
        have h1 := hhz z
        have h2 := hhz (-z)
        rw [map_neg, norm_neg] at h2
        rw [smul_apply, norm_smul, norm_inv, Real.norm_eq_abs α,
          abs_of_neg hα, inv_mul_le_iff₀ (neg_pos.2 hα), Real.norm_eq_abs, abs_le]
        constructor <;> linarith
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
    linarith
  · refine ContinuousLinearMap.opNorm_le_of_unit_norm (norm_nonneg _) fun z hz => ?_
    refine (abs_le.2 ⟨?_, hg z (by simp [hz])⟩).trans (le_abs_self _)
    linarith [hg (-z) (by simp [hz]), map_neg g z]

/--
**Bishop–Phelps theorem.** Let $E$ be a Banach space over $\mathbb{K} = \mathbb{R}$ or
$\mathbb{C}$, with dual space $E^*$. The functionals that attain their norm on the closed unit
ball, that is, the $f \in E^*$ such that $|f(x)| = \|f\|$ for some $x \in E$ with
$\|x\| \le 1$, form a dense subset of $E^*$ in the norm topology.

Proves `Wanted` entry `bishop_phelps`.

Source: E. Bishop and R. R. Phelps, Bull. Amer. Math. Soc. 67 (1961)
97-98 and Pacific J. Math. 1961; Bollobas quantitative version; Lean states `RCLike` Banach case
as density of attaining functionals.
-/
theorem bishop_phelps
    {𝕜 : Type*} [RCLike 𝕜]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E] :
    Dense { f : StrongDual 𝕜 E | ∃ x ∈ Metric.closedBall (0 : E) 1, ‖f x‖ = ‖f‖ } := by
  let := NormedSpace.restrictScalars ℝ 𝕜 E
  let e := StrongDual.extendRCLikeₗᵢ (𝕜 := 𝕜) (F := E)
  refine (e.surjective.denseRange.dense_image e.continuous bishop_phelps_real_dense).mono ?_
  rintro _ ⟨g, ⟨x, hx, hgx⟩, rfl⟩
  refine ⟨x, hx, le_antisymm ((e g).unit_le_opNorm x (mem_closedBall_zero_iff.1 hx)) ?_⟩
  rw [e.norm_map, ← hgx, ← StrongDual.re_extendRCLike_apply (𝕜 := 𝕜) g x]
  exact RCLike.abs_re_le_norm _

end MathlibExt.Analysis.FunctionalAnalysis.BanachSpaceWanted
end
