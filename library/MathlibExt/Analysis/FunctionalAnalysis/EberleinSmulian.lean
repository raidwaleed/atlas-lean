/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Normed.Module.DoubleDual
import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
import Mathlib.Topology.MetricSpace.PiNat
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
import Mathlib.Analysis.LocallyConvex.WeakSpace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Compactness.CountablyCompact

@[expose] public section

open Set Metric Filter Topology

private theorem exists_finset_norming_of_span_finset
    {𝕜 : Type*} [RCLike 𝕜]
    {W : Type*} [NormedAddCommGroup W] [NormedSpace 𝕜 W]
    (T : Finset (StrongDual 𝕜 W)) :
    ∃ G : Finset W, (∀ g ∈ G, ‖g‖ ≤ 1) ∧
      ∀ ψ ∈ Submodule.span 𝕜 (T : Set (StrongDual 𝕜 W)),
        ∃ g ∈ G, ‖ψ‖ ≤ 2 * ‖ψ g‖ := by
  classical
  let V := Submodule.span 𝕜 (T : Set (StrongDual 𝕜 W))
  have hfin : FiniteDimensional 𝕜 V := FiniteDimensional.span_finset 𝕜 T
  have hprop : ProperSpace V := FiniteDimensional.proper_rclike 𝕜 V
  -- By compactness, finitely many points of the open unit ball half-norm the unit sphere of `V`.
  obtain ⟨t, ht⟩ := (isCompact_sphere (0 : V) 1).elim_finite_subcover
    (fun w : {w : W // ‖w‖ < 1} => {ψ : V | 1 < 2 * ‖(ψ : StrongDual 𝕜 W) w‖})
    (fun w => isOpen_lt continuous_const (continuous_const.mul
      (((ContinuousLinearMap.apply 𝕜 𝕜 (w : W)).continuous.comp continuous_subtype_val).norm)))
    fun ψ hψ => by
      have h1 : ‖(ψ : StrongDual 𝕜 W)‖ = 1 := mem_sphere_zero_iff_norm.mp hψ
      obtain ⟨w, hw, hw'⟩ := (ψ : StrongDual 𝕜 W).exists_lt_apply_of_lt_opNorm
        (show (1 / 2 : ℝ) < _ by rw [h1]; norm_num)
      exact Set.mem_iUnion.mpr ⟨⟨w, hw⟩, show 1 < 2 * ‖(ψ : StrongDual 𝕜 W) w‖ by linarith⟩
  refine ⟨insert 0 (t.image Subtype.val), fun g hg => ?_, fun ψ hψ => ?_⟩
  · rcases Finset.mem_insert.mp hg with rfl | hg
    · simp
    · obtain ⟨w, -, rfl⟩ := Finset.mem_image.mp hg
      exact w.property.le
  rcases eq_or_ne ψ 0 with rfl | h0
  · exact ⟨0, Finset.mem_insert_self _ _, by simp⟩
  have hc : 0 < ‖ψ‖ := norm_pos_iff.mpr h0
  let ψ' : V := ⟨((‖ψ‖⁻¹ : ℝ) : 𝕜) • ψ, V.smul_mem _ hψ⟩
  have hmem := ht (show ψ' ∈ sphere (0 : V) 1 by
    refine Metric.mem_sphere.mpr ((dist_zero_right ψ').trans ?_)
    change ‖((‖ψ‖⁻¹ : ℝ) : 𝕜) • ψ‖ = 1
    rw [norm_smul, RCLike.norm_ofReal, abs_of_pos (inv_pos.mpr hc), inv_mul_cancel₀ hc.ne'])
  simp only [Set.mem_iUnion] at hmem
  obtain ⟨w, hwt, hw⟩ := hmem
  refine ⟨w, Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hwt), ?_⟩
  change 1 < 2 * ‖(((‖ψ‖⁻¹ : ℝ) : 𝕜) • ψ) (w : W)‖ at hw
  rw [smul_apply, norm_smul, RCLike.norm_ofReal, abs_of_pos (inv_pos.mpr hc), mul_left_comm,
    lt_inv_mul_iff₀ hc, mul_one] at hw
  exact hw.le

private theorem whitley_sequence
    {𝕜 : Type*} [RCLike 𝕜]
    {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    {W : Type*} [NormedAddCommGroup W] [NormedSpace 𝕜 W]
    (j : X →L[𝕜] StrongDual 𝕜 W) (Φ : StrongDual 𝕜 W) (A : Set X)
    (happrox : ∀ S : Finset W, ∀ ε > 0, ∃ a ∈ A, ∀ g ∈ S, ‖Φ g - j a g‖ < ε) :
    ∃ x : ℕ → X, ∃ G : ℕ → Finset W,
      (∀ n, x n ∈ A) ∧
      (∀ n, ∀ g ∈ G n, ‖g‖ ≤ 1) ∧
      (∀ n, ∀ ψ ∈ Submodule.span 𝕜 (↑(insert Φ ((fun i => j (x i)) '' Set.Iio n)) : Set
          (StrongDual 𝕜 W)),
        ∃ g ∈ G n, ‖ψ‖ ≤ 2 * ‖ψ g‖) ∧
      (∀ k n, k ≤ n → ∀ g ∈ G k, ‖Φ g - j (x n) g‖ < 1 / ((n : ℝ) + 1)) := by
  classical
  choose nset hnset using exists_finset_norming_of_span_finset (𝕜 := 𝕜) (W := W)
  choose pick hpickA hpick using fun (S : Finset W) (n : ℕ) =>
    happrox S (1 / ((n : ℝ) + 1)) (by positivity)
  -- The state records the functionals found so far and the union of the norming sets so far.
  let st : ℕ → Finset (StrongDual 𝕜 W) × Finset W := fun n => Nat.rec (∅, ∅) (fun n s =>
    (insert (j (pick (s.2 ∪ nset (insert Φ s.1)) n)) s.1, s.2 ∪ nset (insert Φ s.1))) n
  have hmono1 : Monotone fun n => (st n).1 := monotone_nat_of_le_succ fun n =>
    Finset.subset_insert _ _
  have hmono2 : Monotone fun n => (st n).2 := monotone_nat_of_le_succ fun n =>
    Finset.subset_union_left
  refine ⟨fun n => pick (st (n + 1)).2 n, fun n => nset (insert Φ (st n).1), fun n => hpickA _ _,
    fun n => (hnset _).1, fun n ψ hψ => (hnset _).2 ψ (Submodule.span_mono ?_ hψ),
    fun k n hkn g hg => hpick _ n g (hmono2 (Nat.succ_le_succ hkn)
      (Finset.mem_union_right _ hg))⟩
  rw [Finset.coe_insert]
  refine Set.insert_subset_insert ?_
  rintro _ ⟨i, hi, rfl⟩
  exact hmono1 (Nat.succ_le_of_lt hi) (Finset.mem_insert_self _ _)

private theorem exists_countable_separating_dual_of_countable
    {𝕜 : Type*} [RCLike 𝕜]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    {D : Set E} (hD : D.Countable) :
    ∃ F : Set (StrongDual 𝕜 E), F.Countable ∧
      ∀ z ∈ closure (Submodule.span 𝕜 D : Set E), (∀ g ∈ F, g z = 0) → z = 0 := by
  obtain ⟨c, hc, hsub⟩ := (hD.isSeparable.span (R := 𝕜)).closure
  choose g hg hgy using fun y : E => exists_dual_vector'' 𝕜 y
  refine ⟨g '' c, hc.image _, fun z hz hvan => norm_le_zero_iff.mp
    (le_of_forall_pos_lt_add fun ε hε => ?_)⟩
  obtain ⟨y, hyc, hdist⟩ := Metric.mem_closure_iff.mp (hsub hz) (ε / 2) (by positivity)
  rw [dist_eq_norm] at hdist
  have hy := (g y).le_of_opNorm_le (hg y) (z - y)
  rw [map_sub, hvan _ (mem_image_of_mem _ hyc), hgy, zero_sub, norm_neg, RCLike.norm_ofReal,
    abs_norm, one_mul] at hy
  have := norm_add_le (z - y) y
  rw [sub_add_cancel] at this
  linarith

private theorem WeakSpace_exists_norm_le_of_isSeqCompact
    {𝕜 : Type*} [RCLike 𝕜]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    {s : Set (WeakSpace 𝕜 E)} (hs : IsSeqCompact s) :
    ∃ M : ℝ, ∀ w ∈ s, ‖(toWeakSpace 𝕜 E).symm w‖ ≤ M := by
  obtain ⟨M, hM⟩ := banach_steinhaus (g := fun i : s =>
    NormedSpace.inclusionInDoubleDual 𝕜 E ((toWeakSpace 𝕜 E).symm i)) fun g => by
      have hcont : Continuous fun w : WeakSpace 𝕜 E => g ((toWeakSpace 𝕜 E).symm w) :=
        WeakBilin.eval_continuous ((topDualPairing 𝕜 E).flip) g
      obtain ⟨C, hC⟩ := (hs.image hcont.seqContinuous).isCompact.isBounded.exists_norm_le
      exact ⟨C, fun i => hC _ ⟨i, i.property, rfl⟩⟩
  refine ⟨M, fun w hw => ?_⟩
  rw [← (NormedSpace.inclusionInDoubleDualLi 𝕜).norm_map]
  exact hM ⟨w, hw⟩

private theorem WeakSpace_exists_bidual_limit_of_ultrafilter
    {𝕜 : Type*} [RCLike 𝕜]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    {s : Set (WeakSpace 𝕜 E)} {M : ℝ} (hM : ∀ w ∈ s, ‖(toWeakSpace 𝕜 E).symm w‖ ≤ M)
    (U : Ultrafilter (WeakSpace 𝕜 E)) (hU : (U : Filter (WeakSpace 𝕜 E)) ≤ 𝓟 s) :
    ∃ Φ : StrongDual 𝕜 (StrongDual 𝕜 E),
      (∀ g : StrongDual 𝕜 E,
        Tendsto (fun w => g ((toWeakSpace 𝕜 E).symm w)) (↑U) (𝓝 (Φ g))) ∧
      (∀ S : Finset (StrongDual 𝕜 E), ∀ ε > 0, ∃ w ∈ s,
        ∀ g ∈ S, ‖Φ g - g ((toWeakSpace 𝕜 E).symm w)‖ < ε) := by
  let Jw := NormedSpace.inclusionInDoubleDualWeak 𝕜 E
  have hsU : s ∈ (U : Filter (WeakSpace 𝕜 E)) := le_principal_iff.mp hU
  obtain ⟨Φ, -, hlim⟩ := (WeakDual.isCompact_closedBall
    (0 : StrongDual 𝕜 (StrongDual 𝕜 E)) M).ultrafilter_le_nhds (U.map Jw) <| by
      rw [le_principal_iff, Ultrafilter.coe_map]
      refine Filter.mem_map.mpr (mem_of_superset hsU fun w hw => ?_)
      change WeakDual.toStrongDual (Jw w) ∈ closedBall 0 M
      exact Metric.mem_closedBall.mpr <|
        (dist_zero_right (WeakDual.toStrongDual (Jw w))).trans_le
        ((NormedSpace.double_dual_bound 𝕜 E ((toWeakSpace 𝕜 E).symm w)).trans (hM w hw))
  have hcoord (g : StrongDual 𝕜 E) : Tendsto (fun w => g ((toWeakSpace 𝕜 E).symm w))
      (U : Filter (WeakSpace 𝕜 E)) (𝓝 (WeakDual.toStrongDual Φ g)) :=
    ((WeakDual.eval_continuous g).tendsto Φ).comp hlim
  refine ⟨WeakDual.toStrongDual Φ, hcoord, fun S ε hε => ?_⟩
  obtain ⟨w, hw, hws⟩ := (((Filter.eventually_all_finset S).mpr fun g _ =>
    Metric.tendsto_nhds.mp (hcoord g) ε hε).and hsU).exists
  exact ⟨w, hws, fun g hg => by rw [← dist_eq_norm, dist_comm]; exact hw g hg⟩

private theorem eq_zero_of_approx_of_norming
    {𝕜 : Type*} [RCLike 𝕜]
    {W : Type*} [NormedAddCommGroup W] [NormedSpace 𝕜 W]
    {S : Set (StrongDual 𝕜 W)} {F : Set W}
    (hF : ∀ g ∈ F, ‖g‖ ≤ 1)
    (hnorm : ∀ ψ' ∈ S, ∃ g ∈ F, ‖ψ'‖ ≤ 2 * ‖ψ' g‖)
    {ψ : StrongDual 𝕜 W}
    (happrox : ∀ ε > 0, ∃ ψ' ∈ S, ‖ψ - ψ'‖ < ε)
    (hvan : ∀ g ∈ F, ψ g = 0) :
    ψ = 0 := by
  refine norm_le_zero_iff.mp (le_of_forall_pos_lt_add fun ε hε => ?_)
  obtain ⟨ψ', hψ', hclose⟩ := happrox (ε / 3) (by positivity)
  obtain ⟨g, hg, hnormg⟩ := hnorm ψ' hψ'
  have h := (ψ - ψ').le_of_opNorm_le_of_le le_rfl (hF g hg)
  rw [sub_apply, hvan g hg, zero_sub, norm_neg, mul_one] at h
  have := norm_add_le (ψ - ψ') ψ'
  rw [sub_add_cancel] at this
  linarith

private theorem mem_span_insert_image_Iio_of_mem_span_insert_range
    {R : Type*} [Semiring R] {M : Type*} [AddCommMonoid M] [Module R M]
    {Φ : M} {v : ℕ → M} {ψ : M}
    (hψ : ψ ∈ Submodule.span R (insert Φ (range v))) :
    ∃ n, ψ ∈ Submodule.span R (insert Φ (v '' Set.Iio n)) := by
  have hmono : Monotone fun n => Submodule.span R (insert Φ (v '' Set.Iio n)) := fun m n h =>
    Submodule.span_mono (insert_subset_insert (image_mono (Iio_subset_Iio h)))
  rw [← Submodule.mem_iSup_of_directed _ hmono.directed_le, ← Submodule.span_iUnion]
  refine Submodule.span_mono
    (insert_subset (mem_iUnion.mpr ⟨(0 : ℕ), mem_insert Φ (v '' Iio 0)⟩) ?_) hψ
  rintro _ ⟨n, rfl⟩
  exact mem_iUnion.mpr ⟨n + 1, mem_insert_of_mem _ ⟨n, n.lt_succ_self, rfl⟩⟩

private theorem eq_of_tendsto_subseq_of_tolerance
    {𝕜 : Type*} [RCLike 𝕜]
    {c L : 𝕜} {a : ℕ → 𝕜} {k : ℕ} {φ : ℕ → ℕ} (hφ : StrictMono φ)
    (hbound : ∀ n ≥ k, ‖c - a n‖ < 1 / ((n : ℝ) + 1))
    (hlim : Tendsto (fun j => a (φ j)) atTop (𝓝 L)) :
    c = L := by
  refine tendsto_nhds_unique (tendsto_iff_norm_sub_tendsto_zero.mpr ?_) hlim
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
    ((hφ.tendsto_atTop.eventually_ge_atTop k).mono fun n hn => ?_)
    (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop)
  rw [norm_sub_rev]
  exact (hbound _ hn).le

private theorem whitley_limit_eq
    {𝕜 : Type*} [RCLike 𝕜]
    {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    {W : Type*} [NormedAddCommGroup W] [NormedSpace 𝕜 W]
    (j : X →L[𝕜] StrongDual 𝕜 W) (hj : ∀ v, ‖j v‖ ≤ ‖v‖)
    (Φ : StrongDual 𝕜 W) (x : ℕ → X) (G : ℕ → Finset W) (xbar : X)
    (hR2 : ∀ n, ∀ g ∈ G n, ‖g‖ ≤ 1)
    (hR3 : ∀ n, ∀ ψ ∈ Submodule.span 𝕜
      (↑(insert Φ ((fun i => j (x i)) '' Set.Iio n)) : Set (StrongDual 𝕜 W)),
      ∃ g ∈ G n, ‖ψ‖ ≤ 2 * ‖ψ g‖)
    (hagree : ∀ n, ∀ g ∈ G n, Φ g = j xbar g)
    (hmem : xbar ∈ closure (Submodule.span 𝕜 (Set.range x) : Set X)) :
    Φ = j xbar := by
  refine sub_eq_zero.mp (eq_zero_of_approx_of_norming (F := ⋃ n, ↑(G n))
    (S := Submodule.span 𝕜 (insert Φ (Set.range fun i => j (x i)))) (fun g hg => ?_)
    (fun ψ hψ => ?_) (fun ε hε => ?_) fun g hg => ?_)
  · obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hg
    exact hR2 n g hn
  · obtain ⟨n, hn⟩ := mem_span_insert_image_Iio_of_mem_span_insert_range hψ
    obtain ⟨g, hg, h⟩ := hR3 n ψ hn
    exact ⟨g, Set.mem_iUnion.mpr ⟨n, hg⟩, h⟩
  · obtain ⟨z, hz, hdist⟩ := Metric.mem_closure_iff.mp hmem ε hε
    refine ⟨Φ - j z, sub_mem (Submodule.subset_span (Set.mem_insert _ _))
      (Submodule.span_mono (Set.subset_insert _ _) ?_), ?_⟩
    · have h := Submodule.apply_mem_span_image_of_mem_span j.toLinearMap hz
      rwa [← Set.range_comp] at h
    · rw [sub_sub_sub_cancel_left, ← map_sub]
      exact (hj _).trans_lt (by rwa [← dist_eq_norm, dist_comm])
  · obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hg
    rw [sub_apply, hagree n g hn, sub_self]

/-- Let `𝕜` be an `RCLike` field, `E` a normed space over `𝕜`, and `D` any subset of `E`. The set
of points `w` in `WeakSpace 𝕜 E` whose underlying vectors belong to the norm closure of the
`𝕜`-linear span of `D` is closed in the weak topology. -/
private theorem WeakSpace_isClosed_preimage_closure_span
    {𝕜 : Type*} [RCLike 𝕜]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] (D : Set E) :
    IsClosed (⇑(toWeakSpace 𝕜 E).symm ⁻¹' closure (Submodule.span 𝕜 D : Set E)) := by
  let : NormedSpace ℝ E := NormedSpace.restrictScalars ℝ 𝕜 E
  have h := Convex.toWeakSpace_closure 𝕜 (Submodule.convex ((Submodule.span 𝕜 D).restrictScalars ℝ))
  rw [LinearEquiv.image_eq_preimage_symm] at h
  exact h ▸ isClosed_closure

private theorem WeakSpace_isSeqCompact_of_isCompact
    {𝕜 : Type*} [RCLike 𝕜]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    {s : Set (WeakSpace 𝕜 E)} (hs : IsCompact s) :
    IsSeqCompact s := by
  intro u hu
  set ι := toWeakSpace 𝕜 E
  set D : Set E := Set.range fun n => ι.symm (u n)
  set K : Set (WeakSpace 𝕜 E) := s ∩ ⇑ι.symm ⁻¹' closure (Submodule.span 𝕜 D : Set E)
  have hK : CompactSpace K := isCompact_iff_compactSpace.mp
    (hs.inter_right (WeakSpace_isClosed_preimage_closure_span (𝕜 := 𝕜) D))
  obtain ⟨F, hF, hFsep⟩ :=
    exists_countable_separating_dual_of_countable (𝕜 := 𝕜) (Set.countable_range _ : D.Countable)
  have : Encodable F := hF.toEncodable
  -- Countably many functionals separate the points of `K`, so `K` is metrizable.
  have hmet : TopologicalSpace.MetrizableSpace K :=
    Metric.PiNatEmbed.TopologicalSpace.MetrizableSpace.of_countable_separating
      (fun (i : F) (p : K) => (i : StrongDual 𝕜 E) (ι.symm (p : WeakSpace 𝕜 E)))
      (fun i => (WeakBilin.eval_continuous ((topDualPairing 𝕜 E).flip) (i : StrongDual 𝕜 E)).comp
        continuous_subtype_val) fun p q hpq => by
        by_contra! h
        have hpq' : ι.symm p.val - ι.symm q.val ∈ closure (Submodule.span 𝕜 D : Set E) :=
          (Submodule.span 𝕜 D).topologicalClosure.sub_mem p.property.2 q.property.2
        have h0 := hFsep _ hpq' fun g hg => by rw [map_sub, h ⟨g, hg⟩, sub_self]
        exact hpq (Subtype.ext (ι.symm.injective (sub_eq_zero.mp h0)))
  have huD (n) : ι.symm (u n) ∈ closure (Submodule.span 𝕜 D : Set E) :=
    subset_closure (Submodule.subset_span (Set.mem_range_self n))
  obtain ⟨a, φ, hφ, hlim⟩ :=
    SeqCompactSpace.tendsto_subseq fun n => (⟨u n, hu n, huD n⟩ : K)
  exact ⟨a, a.property.1, φ, hφ, (continuous_subtype_val.tendsto a).comp hlim⟩

private theorem WeakSpace_exists_mem_eval_eq_of_isSeqCompact
    {𝕜 : Type*} [RCLike 𝕜]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    {s : Set (WeakSpace 𝕜 E)} (hs : IsSeqCompact s)
    (Φ : StrongDual 𝕜 (StrongDual 𝕜 E))
    (happrox : ∀ S : Finset (StrongDual 𝕜 E), ∀ ε > 0, ∃ w ∈ s,
      ∀ g ∈ S, ‖Φ g - g ((toWeakSpace 𝕜 E).symm w)‖ < ε) :
    ∃ a ∈ s, ∀ g : StrongDual 𝕜 E, Φ g = g ((toWeakSpace 𝕜 E).symm a) := by
  set ι := toWeakSpace 𝕜 E
  set J := NormedSpace.inclusionInDoubleDual 𝕜 E
  obtain ⟨x, G, hxs, hG1, hGn, hGx⟩ := whitley_sequence J Φ (ι ⁻¹' s) fun S ε hε => by
    obtain ⟨w, hw, h⟩ := happrox S ε hε
    exact ⟨ι.symm w, by rwa [Set.mem_preimage, LinearEquiv.apply_symm_apply], h⟩
  obtain ⟨a, ha, φ, hφ, hlim⟩ := hs hxs
  have hxD (n) : x n ∈ closure (Submodule.span 𝕜 (Set.range x) : Set E) :=
    subset_closure (Submodule.subset_span (Set.mem_range_self n))
  have hmem : ι.symm a ∈ closure (Submodule.span 𝕜 (Set.range x) : Set E) :=
    (WeakSpace_isClosed_preimage_closure_span (𝕜 := 𝕜) (Set.range x)).mem_of_tendsto hlim
      (Eventually.of_forall fun n => hxD (φ n))
  have h := whitley_limit_eq J (NormedSpace.double_dual_bound 𝕜 E) Φ x G _ hG1 hGn
    (fun k g hg => eq_of_tendsto_subseq_of_tolerance hφ (fun n hn => hGx k n hn g hg)
      (((WeakBilin.eval_continuous ((topDualPairing 𝕜 E).flip) g).tendsto a).comp hlim)) hmem
  exact ⟨a, ha, fun g => DFunLike.congr_fun h g⟩

private theorem WeakSpace_isCompact_of_isSeqCompact
    {𝕜 : Type*} [RCLike 𝕜]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    {s : Set (WeakSpace 𝕜 E)} (hs : IsSeqCompact s) :
    IsCompact s := by
  rw [isCompact_iff_ultrafilter_le_nhds]
  intro U hU
  obtain ⟨M, hM⟩ := WeakSpace_exists_norm_le_of_isSeqCompact hs
  obtain ⟨Φ, hΦlim, hΦ⟩ := WeakSpace_exists_bidual_limit_of_ultrafilter hM U hU
  obtain ⟨a, ha, haΦ⟩ := WeakSpace_exists_mem_eval_eq_of_isSeqCompact hs Φ hΦ
  exact ⟨a, ha, ((NormedSpace.isEmbedding_inclusionInDoubleDualWeak 𝕜 E).tendsto_nhds_iff
    (f := id)).mpr (tendsto_iff_forall_eval_tendsto_topDualPairing.mpr fun g =>
      haΦ g ▸ hΦlim g)⟩

section
namespace MathlibExt.Analysis.FunctionalAnalysis.BanachSpaceWanted

open Set Metric

/--
**Eberlein–Šmulian theorem.** Let $E$ be a Banach space over $\mathbb{K} = \mathbb{R}$ or
$\mathbb{C}$. A subset of $E$ is compact in the weak topology if and only if it is sequentially
compact in the weak topology, that is, every sequence in it has a subsequence that converges
weakly to a point of the subset.

Proves `Wanted` entry `eberlein_smulian`.

Source: W. F. Eberlein, Weak Compactness in Banach Spaces,
PNAS 33 (1947), 51–53, DOI 10.1073/pnas.33.3.51, and V. Smulian (1947); Dunford-Schwartz,
Linear Operators I, 1958, V.5-6; Lean states `RCLike` Banach case with
`IsCompact ↔ IsSeqCompact` in `WeakSpace`.
-/
theorem eberlein_smulian
    {𝕜 : Type*} [RCLike 𝕜]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
    {s : Set (WeakSpace 𝕜 E)} :
    IsCompact s ↔ IsSeqCompact s := by
  constructor
  · exact WeakSpace_isSeqCompact_of_isCompact
  · exact WeakSpace_isCompact_of_isSeqCompact

end MathlibExt.Analysis.FunctionalAnalysis.BanachSpaceWanted
end
