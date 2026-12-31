/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Normed.Module.DoubleDual
import MathlibExt.Analysis.FunctionalAnalysis.BanachSpace
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Normed.Module.RCLike.Extend
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.Module.LocallyConvex
import Mathlib.Tactic.Linarith

/-!
# James' reflexivity theorem

This file characterizes reflexive Banach spaces over `ℝ` or `ℂ` by norm attainment of every
continuous linear functional on the closed unit ball.
-/

@[expose] public section

namespace MathlibExt.Analysis.FunctionalAnalysis.BanachSpaceWanted

open Set Metric
open Filter

private def jamesClusterHull {X : Type*} [TopologicalSpace X]
    [AddCommGroup X] [Module ℝ X] (u : ℕ → X) : Set X :=
  closedConvexHull ℝ {x | MapClusterPt x atTop u}

private theorem james_exists_cluster
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℕ → StrongDual ℝ E) (hf : ∀ n, ‖f n‖ ≤ 1) :
    ∃ w, MapClusterPt w atTop (StrongDual.toWeakDual ∘ f) ∧ ‖WeakDual.toStrongDual w‖ ≤ 1 := by
  obtain ⟨w, hw, h⟩ := (WeakDual.isCompact_closedBall (0 : StrongDual ℝ E) 1)
    |>.exists_mapClusterPt_of_frequently (l := atTop) (f := StrongDual.toWeakDual ∘ f)
      (Frequently.of_forall fun n ↦ mem_closedBall_zero_iff.mpr (hf n))
  exact ⟨w, h, mem_closedBall_zero_iff.mp hw⟩

private theorem james_refine_clusterHull
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (u : ℕ → WeakDual ℝ E) {C : Set (WeakDual ℝ E)}
    (hclosed : IsClosed C) (hconvex : Convex ℝ C) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧
      (jamesClusterHull (u ∘ σ) ⊆ C ∨ Disjoint (jamesClusterHull (u ∘ σ)) C) := by
  by_cases h : {x | MapClusterPt x atTop u} ⊆ C
  · exact ⟨id, strictMono_id, .inl (closedConvexHull_min h hconvex hclosed)⟩
  obtain ⟨c, hc, hcC⟩ := not_subset.mp h
  let _ : LocallyConvexSpace ℝ (WeakDual ℝ E) :=
    WithSeminorms.toLocallyConvexSpace (WeakDual.withSeminorms ℝ E)
  obtain ⟨U, V, hUo, hVo, hUc, _, hcU, hCV, hUV⟩ :=
    exists_open_convex_of_notMem hcC hconvex hclosed
  obtain ⟨σ, hσ, hσU⟩ := extraction_of_frequently_atTop
    (MapClusterPt.frequently hc (hUo.mem_nhds hcU))
  have hsub : jamesClusterHull (u ∘ σ) ⊆ closure U :=
    closedConvexHull_min (fun x hx ↦ isClosed_closure.mem_of_mapClusterPt hx
      (Eventually.of_forall fun n ↦ subset_closure (hσU n))) hUc.closure isClosed_closure
  exact ⟨σ, hσ, .inr ((hUV.closure_left hVo).mono hsub hCV)⟩

private theorem james_diagonal_clusterHull
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (u : ℕ → WeakDual ℝ E) (C : ℕ → Set (WeakDual ℝ E))
    (hclosed : ∀ m, IsClosed (C m)) (hconvex : ∀ m, Convex ℝ (C m)) :
    ∃ δ : ℕ → ℕ, StrictMono δ ∧
      ∀ m, jamesClusterHull (u ∘ δ) ⊆ C m ∨ Disjoint (jamesClusterHull (u ∘ δ)) (C m) := by
  choose ρ hρ hC using fun (n : ℕ) (s : ℕ → ℕ) ↦
    james_refine_clusterHull (u ∘ s) (hclosed n) (hconvex n)
  -- `s n` is the subsequence left after `n` refinements. For every `n`, the sequence `δ` is
  -- eventually in each tail of `s n`; `κ` makes it strictly increasing.
  obtain ⟨s, hs0, hs⟩ : ∃ s : ℕ → ℕ → ℕ, s 0 = id ∧ ∀ n, s (n + 1) = s n ∘ ρ n (s n) :=
    ⟨fun n ↦ Nat.rec id (fun n s ↦ s ∘ ρ n s) n, rfl, fun _ ↦ rfl⟩
  have hanti : Antitone fun n ↦ map (s n) atTop := antitone_nat_of_succ_le fun n ↦ by
    rw [hs, ← map_map]
    exact map_mono (hρ n _).tendsto_atTop
  have := iInf_neBot_of_directed' hanti.directed_ge fun _ ↦ map_neBot
  obtain ⟨δ, hδ⟩ := exists_seq_tendsto (⨅ n, map (s n) atTop)
  rw [tendsto_iInf] at hδ
  obtain ⟨κ, hκ, hδκ⟩ := strictMono_subseq_of_tendsto_atTop (by simpa [hs0] using hδ 0)
  refine ⟨δ ∘ κ, hδκ, fun m ↦ ?_⟩
  have hsub : jamesClusterHull (u ∘ δ ∘ κ) ⊆ jamesClusterHull (u ∘ s (m + 1)) :=
    (closedConvexHull ℝ).monotone fun z hz ↦
      MapClusterPt.of_comp (u := u) ((hδ _).comp hκ.tendsto_atTop) hz
  rw [hs] at hsub
  exact (hC m (s m)).imp hsub.trans (Disjoint.mono_left hsub)

private theorem james_clusterHull_norm_eq
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : ℕ → StrongDual ℝ E) :
    ∃ δ : ℕ → ℕ, StrictMono δ ∧
      ∀ x ∈ jamesClusterHull (StrongDual.toWeakDual ∘ f ∘ δ),
        ∀ z ∈ jamesClusterHull (StrongDual.toWeakDual ∘ f ∘ δ),
          ∀ y ∈ Submodule.span ℝ (Set.range f),
            ∀ a : ℝ, ‖y - a • WeakDual.toStrongDual x‖ =
              ‖y - a • WeakDual.toStrongDual z‖ := by
  -- Use the sets `{x | ‖y - a • x‖ ≤ r}` for `(y, a, r)` in a countable dense set. If two points of
  -- the hull gave different norms, one of these sets would contain exactly one of the two points.
  have := ((Set.countable_range f).isSeparable.span (R := ℝ)).separableSpace
  let d := TopologicalSpace.denseSeq (Submodule.span ℝ (Set.range f) × ℝ × ℝ)
  obtain ⟨δ, hδ, hC⟩ := james_diagonal_clusterHull (StrongDual.toWeakDual ∘ f)
    (fun n ↦ {x | (d n).2.1 • WeakDual.toStrongDual x ∈ closedBall (d n).1.1 (d n).2.2})
    (fun n ↦ (WeakDual.isClosed_closedBall _ _).preimage
      (continuous_const_smul _ : Continuous fun x : WeakDual ℝ E ↦ (d n).2.1 • x))
    (fun n ↦ ((convex_closedBall (d n).1.1 (d n).2.2).smul_preimage (d n).2.1).linear_preimage
      WeakDual.toStrongDual.toLinearMap)
  refine ⟨δ, hδ, fun x hx z hz y hy a ↦ ?_⟩
  by_contra hne
  wlog h : ‖y - a • WeakDual.toStrongDual z‖ < ‖y - a • WeakDual.toStrongDual x‖ generalizing x z
  · exact this z hz x hx (Ne.symm hne) ((not_lt.mp h).lt_of_ne hne)
  obtain ⟨r, hr⟩ := exists_between h
  have hcont (w : WeakDual ℝ E) : Continuous fun p : Submodule.span ℝ (Set.range f) × ℝ × ℝ ↦
      ‖(p.1 : StrongDual ℝ E) - p.2.1 • WeakDual.toStrongDual w‖ := by fun_prop
  obtain ⟨n, hz', hx'⟩ := (TopologicalSpace.denseRange_denseSeq _).exists_mem_open
    ((isOpen_lt (hcont z) continuous_snd.snd).inter (isOpen_lt continuous_snd.snd (hcont x)))
    ⟨(⟨y, hy⟩, a, r), hr⟩
  rcases hC n with h | h
  · exact hx'.not_ge (mem_closedBall_iff_norm'.1 (h hx))
  · exact disjoint_left.1 h hz (mem_closedBall_iff_norm'.2 hz'.le)

private theorem james_cluster_convexBlocks_mem
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f g : ℕ → StrongDual ℝ E) (hf : ∀ n, ‖f n‖ ≤ 1)
    (hg : ∀ n, g n ∈ convexHull ℝ (f '' Set.Ici n)) {z : WeakDual ℝ E}
    (hz : MapClusterPt z atTop (StrongDual.toWeakDual ∘ g)) :
    z ∈ jamesClusterHull (StrongDual.toWeakDual ∘ f) := by
  let _ : LocallyConvexSpace ℝ (WeakDual ℝ E) :=
    WithSeminorms.toLocallyConvexSpace (WeakDual.withSeminorms ℝ E)
  by_contra hzK
  obtain ⟨U, V, hUo, hVo, _, hVc, hzU, hKV, hUV⟩ :=
    exists_open_convex_of_notMem (𝕜 := ℝ) (x := z) hzK convex_closedConvexHull
      isClosed_closedConvexHull
  have hevent : ∀ᶠ n in atTop, StrongDual.toWeakDual (f n) ∈ V := by
    by_contra h
    obtain ⟨w, hw, hwf⟩ := ((WeakDual.isCompact_closedBall (0 : StrongDual ℝ E) 1).diff hVo)
      |>.exists_mapClusterPt_of_frequently ((not_eventually.mp h).mono fun n hn ↦
        ⟨mem_closedBall_zero_iff.mpr (hf n), hn⟩)
    exact hw.2 (hKV (subset_closedConvexHull hwf))
  obtain ⟨N, hN⟩ := eventually_atTop.1 hevent
  obtain ⟨n, hnU, hn⟩ :=
    ((hz.frequently (hUo.mem_nhds hzU)).and_eventually (eventually_ge_atTop N)).exists
  exact disjoint_left.1 hUV hnU (convexHull_min (image_subset_iff.mpr fun m hm ↦
    hN m (hn.trans hm)) (hVc.is_linear_preimage ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩) (hg n))

private theorem james_selection_step
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (A : Set V) (hAne : A.Nonempty) (hAconv : Convex ℝ A)
    (u : V) {β q r : ℝ} (hq : 0 < q)
    (hgap : ∃ m, ‖u‖ + β * r < m ∧ ∀ a ∈ A, m ≤ ‖u + β • a‖) :
    ∃ a₀ ∈ A, ∃ m, ‖u + β • a₀‖ + β * q * r < m ∧ ∀ a ∈ A, m ≤ ‖u + β • a₀ + (β * q) • a‖ := by
  obtain ⟨m, hgap, hm⟩ := hgap
  set M : ℝ := sInf ((fun a : V ↦ ‖u + β • a‖) '' A)
  have hmM : m ≤ M := le_csInf (hAne.image _) (forall_mem_image.mpr hm)
  obtain ⟨_, ⟨a₀, ha₀, rfl⟩, h₀⟩ := exists_lt_of_csInf_lt (hAne.image fun a : V ↦ ‖u + β • a‖)
    (lt_add_of_pos_right M (mul_pos hq (by linarith : 0 < M - ‖u‖ - β * r)))
  refine ⟨a₀, ha₀, M + q * (M - ‖u‖), by linarith, fun a ha ↦ ?_⟩
  -- For the convex combination `v` of `a₀` and `a` below, `u + β v` lies between `u` and
  -- `u + β a₀ + β q a`, so a lower bound for its norm gives one for `‖u + β a₀ + β q a‖`.
  have hq' : 0 < 1 + q := by linarith
  obtain ⟨v, hv, hva⟩ : ∃ v ∈ A, (1 + q) • v = a₀ + q • a :=
    ⟨_, convex_iff_div.1 hAconv ha₀ ha zero_le_one hq.le hq', by match_scalars <;> field_simp⟩
  have hM : M ≤ ‖u + β • v‖ :=
    csInf_le ⟨0, forall_mem_image.mpr fun _ _ ↦ norm_nonneg _⟩ ⟨v, hv, rfl⟩
  have hcomb : q • u + (u + β • a₀ + (β * q) • a) = (1 + q) • (u + β • v) := by
    linear_combination (norm := module) -β • hva
  have hle := norm_add_le (q • u) (u + β • a₀ + (β * q) • a)
  rw [hcomb, norm_smul, norm_smul, Real.norm_of_nonneg hq'.le, Real.norm_of_nonneg hq.le] at hle
  linarith [mul_le_mul_of_nonneg_left hM hq'.le]

private theorem james_selection_sequence
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (A : ℕ → Set V) (hAne : ∀ n, (A n).Nonempty)
    (hAconv : ∀ n, Convex ℝ (A n)) (hAanti : ∀ n, A (n + 1) ⊆ A n)
    {r R q : ℝ} (hr : r < R) (hq : 0 < q)
    (hlower : ∀ a ∈ A 0, R ≤ ‖a‖) :
    ∃ a : ℕ → V, (∀ n, a n ∈ A n) ∧
      ∀ n, ‖∑ i ∈ Finset.range n, q ^ i • a i‖ + q ^ n * r <
        ‖∑ i ∈ Finset.range (n + 1), q ^ i • a i‖ := by
  have hstep (n : ℕ) (u : V) :=
    james_selection_step (A n) (hAne n) (hAconv n) u (β := q ^ n) (r := r) hq
  simp only [← pow_succ] at hstep
  choose! a ha m hm hA using hstep
  let u : ℕ → V := fun n ↦ Nat.rec 0 (fun n u ↦ u + q ^ n • a n u) n
  have hu (n : ℕ) : ∃ m, ‖u n‖ + q ^ n * r < m ∧ ∀ a ∈ A n, m ≤ ‖u n + q ^ n • a‖ := by
    induction n with
    | zero => exact ⟨R, by simpa [u] using hr, by simpa [u] using hlower⟩
    | succ n ih => exact ⟨_, hm n _ ih, fun b hb ↦ hA n _ ih b (hAanti n hb)⟩
  have hsum (n : ℕ) : u n = ∑ i ∈ Finset.range n, q ^ i • a i (u i) := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Finset.sum_range_succ, ← ih]
  refine ⟨fun n ↦ a n (u n), fun n ↦ ha n _ (hu n), fun n ↦ ?_⟩
  obtain ⟨m, hm, h⟩ := hu n
  rw [← hsum, ← hsum]
  exact hm.trans_le (h _ (ha n _ (hu n)))

private theorem james_convexHull_norm_lower
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x : ℕ → E) (f : ℕ → StrongDual ℝ E) (fLim : StrongDual ℝ E) (θ : ℝ)
    (hx : ∀ n, ‖x n‖ ≤ 1)
    (htri : ∀ j n, j < n → 2 * θ < f j (x n))
    (hLim : ∀ n, fLim (x n) ≤ θ) :
    ∀ h ∈ convexHull ℝ (Set.range f), θ < ‖h - fLim‖ := by
  intro h hh
  have hconv : Convex ℝ {g : StrongDual ℝ E | ∀ᶠ m in atTop, 2 * θ < g (x m)} := by
    intro a ha b hb r s hr hs hrs
    filter_upwards [ha, hb] with m ha hb
    exact convex_Ioi (2 * θ) ha hb hr hs hrs
  obtain ⟨m, hm⟩ := (hconv.convexHull_subset_iff.mpr (range_subset_iff.mpr fun j ↦
    (eventually_gt_atTop j).mono (htri j)) hh).exists
  have hle := (Real.le_norm_self _).trans ((h - fLim).unit_le_opNorm _ (hx m))
  rw [sub_apply] at hle
  linarith [hLim m]

/-- A finite-coordinate form of Goldstine's theorem for the real bidual unit ball. -/
theorem _root_.NormedSpace.goldstine_finite
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (T : StrongDual ℝ (StrongDual ℝ X)) (hT : ‖T‖ ≤ 1)
    (s : Finset (StrongDual ℝ X)) {ε : ℝ} (hε : 0 < ε) :
    ∃ x : X, ‖x‖ ≤ 1 ∧ ∀ z ∈ s, |z x - T z| < ε := by
  have hT' : StrongDual.toWeakDual T ∈ WeakDual.toStrongDual ⁻¹'
      closedBall (0 : StrongDual ℝ (StrongDual ℝ X)) 1 := by
    rw [Set.mem_preimage, StrongDual.toStrongDual_toWeakDual]
    exact Metric.mem_closedBall.mpr ((dist_zero_right T).trans_le hT)
  rw [← MetaMathlibExt.goldstine, mem_closure_iff_frequently] at hT'
  obtain ⟨_, ⟨x, hx, rfl⟩, h⟩ := (hT'.and_eventually ((eventually_all_finset s).2 fun z _ ↦
    (WeakDual.eval_continuous z).tendsto _ |>.eventually (ball_mem_nhds _ hε))).exists
  exact ⟨x, mem_closedBall_zero_iff.mp hx, h⟩

private theorem james_normalize_functional
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (L : StrongDual ℝ X) : ∃ c : ℝ, 0 < c ∧ ‖c • L‖ ≤ 1 := by
  obtain ⟨c, hc, h⟩ := exists_pos_mul_lt one_pos ‖L‖
  exact ⟨c, hc, by rw [norm_smul, Real.norm_of_nonneg hc.le, mul_comm]; exact h.le⟩

private theorem james_exists_separator
    {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    (J : E →L[ℝ] StrongDual ℝ X) (hclosed : IsClosed (Set.range J))
    (hJ : ¬ Function.Surjective J) :
    ∃ (Φ : StrongDual ℝ X) (T : StrongDual ℝ (StrongDual ℝ X)),
      ‖Φ‖ ≤ 1 ∧ ‖T‖ ≤ 1 ∧ 0 < T Φ ∧ ∀ x, T (J x) = 0 := by
  obtain ⟨Φ, hΦ⟩ := not_forall.mp hJ
  obtain ⟨L, s, hLs, hsΦ⟩ := geometric_hahn_banach_closed_point
    (Submodule.convex J.toLinearMap.range) hclosed hΦ
  have hs : 0 < s := by simpa using hLs 0 (Submodule.zero_mem _)
  have hLJ (x : E) : L (J x) = 0 := by
    by_contra h
    have := hLs _ (Submodule.smul_mem _ (s / L (J x)) ⟨x, rfl⟩)
    rw [map_smul, smul_eq_mul] at this
    exact this.ne (div_mul_cancel₀ s h)
  obtain ⟨c, hc, hcΦ⟩ := james_normalize_functional Φ
  obtain ⟨b, hb, hbL⟩ := james_normalize_functional L
  refine ⟨c • Φ, b • L, hcΦ, hbL, ?_, fun x ↦ by rw [smul_apply, hLJ, smul_zero]⟩
  rw [smul_apply, map_smul]
  exact smul_pos hb (smul_pos hc (hs.trans hsΦ))

private theorem james_triangular_sequences_of_not_surjective
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (hJ : ¬ Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ E)) :
    ∃ x : ℕ → E, ∃ f : ℕ → StrongDual ℝ E, ∃ θ : ℝ, 0 < θ ∧
      (∀ n, ‖x n‖ ≤ 1) ∧ (∀ n, ‖f n‖ ≤ 1) ∧
      ∀ j n, j < n → 2 * θ < f j (x n) ∧ f n (x j) < θ := by
  classical
  obtain ⟨Φ, T, hΦ, hT, hTΦ, hTJ⟩ := james_exists_separator _
    (NormedSpace.inclusionInDoubleDualLi ℝ (E := E)).isometry.isClosedEmbedding.isClosed_range hJ
  have hθ : 0 < T Φ / 4 := by linarith
  -- Choose pairs `(x, f)` one at a time; each new `x` is adapted to the finitely many earlier `f`,
  -- and each new `f` to the finitely many earlier `x`.
  obtain ⟨s, hs, hs'⟩ := exists_seq_of_forall_finset_exists
    (fun p : E × StrongDual ℝ E ↦ ‖p.1‖ ≤ 1 ∧ ‖p.2‖ ≤ 1 ∧ 3 * (T Φ / 4) < Φ p.2)
    (fun p q ↦ 2 * (T Φ / 4) < p.2 q.1 ∧ q.2 p.1 < T Φ / 4) fun l hl ↦ by
      obtain ⟨x, hx, hxl⟩ := NormedSpace.goldstine_finite Φ hΦ (l.image Prod.snd) hθ
      obtain ⟨f, hf, hfl⟩ := NormedSpace.goldstine_finite T hT
        (insert Φ (l.image fun p ↦ NormedSpace.inclusionInDoubleDual ℝ E p.1)) hθ
      refine ⟨(x, f), ⟨hx, hf, ?_⟩, fun p hp ↦ ⟨?_, ?_⟩⟩
      · linarith [(abs_lt.mp (hfl Φ (Finset.mem_insert_self _ _))).1]
      · linarith [(abs_lt.mp (hxl p.2 (Finset.mem_image_of_mem _ hp))).1, (hl p hp).2.2]
      · have h := (abs_lt.mp (hfl _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hp)))).2
        rwa [hTJ, sub_zero, NormedSpace.dual_def] at h
  exact ⟨fun n ↦ (s n).1, fun n ↦ (s n).2, T Φ / 4, hθ, fun n ↦ (hs n).1, fun n ↦ (hs n).2.1, hs'⟩

private theorem james_select_convex_blocks
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x : ℕ → E) (f : ℕ → StrongDual ℝ E) (fLim : StrongDual ℝ E) (θ : ℝ)
    (hθ : 0 < θ) (hx : ∀ n, ‖x n‖ ≤ 1)
    (htri : ∀ j n, j < n → 2 * θ < f j (x n))
    (hLim : ∀ n, fLim (x n) ≤ θ) :
    ∃ g : ℕ → StrongDual ℝ E,
      (∀ n, g n ∈ convexHull ℝ (f '' Set.Ici n)) ∧
      ∀ n,
        ‖∑ i ∈ Finset.range n, (θ / 32) ^ i • (g i - fLim)‖ +
            (θ / 32) ^ n * (θ / 2) <
          ‖∑ i ∈ Finset.range (n + 1), (θ / 32) ^ i • (g i - fLim)‖ := by
  obtain ⟨a, ha, hsel⟩ := james_selection_sequence
    (fun n ↦ (fun h ↦ h + fLim) ⁻¹' convexHull ℝ (f '' Set.Ici n))
    (fun n ↦ ⟨f n - fLim, by
      simpa using subset_convexHull ℝ _ (mem_image_of_mem f (self_mem_Ici (a := n)))⟩)
    (fun n ↦ (convex_convexHull ℝ _).translate_preimage_left _)
    (fun n ↦ preimage_mono (convexHull_mono (image_mono (Ici_subset_Ici.mpr n.le_succ))))
    (r := θ / 2) (R := θ) (q := θ / 32) (by linarith) (by positivity)
    (fun a ha ↦ by simpa using (james_convexHull_norm_lower x f fLim θ hx htri hLim _
      (convexHull_mono (image_subset_range _ _) ha)).le)
  exact ⟨fun n ↦ a n + fLim, ha, by simpa only [add_sub_cancel_right] using hsel⟩

private theorem james_geometric_series_contradiction
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hattain : ∀ f : StrongDual ℝ E, ∃ x : E, ‖x‖ ≤ 1 ∧ f x = ‖f‖)
    (g : ℕ → StrongDual ℝ E) (gLimW : WeakDual ℝ E) (θ : ℝ) (hθ : 0 < θ)
    (hgNorm : ∀ n, ‖g n‖ ≤ 1) (hgLimNorm : ‖WeakDual.toStrongDual gLimW‖ ≤ 1)
    (hinc : ∀ n,
      ‖∑ i ∈ Finset.range n,
          (θ / 32) ^ i • (g i - WeakDual.toStrongDual gLimW)‖ +
          (θ / 32) ^ n * (θ / 2) <
        ‖∑ i ∈ Finset.range (n + 1),
          (θ / 32) ^ i • (g i - WeakDual.toStrongDual gLimW)‖)
    (hcluster : MapClusterPt gLimW atTop (StrongDual.toWeakDual ∘ g)) : False := by
  set gLim : StrongDual ℝ E := WeakDual.toStrongDual gLimW
  set q : ℝ := θ / 32 with hq
  have hq0 : 0 < q := by positivity
  have h0 : θ / 2 < ‖g 0 - gLim‖ := by simpa using hinc 0
  have hq1 : q ≤ 1 / 2 := by linarith [norm_sub_le (g 0) gLim, hgNorm 0]
  let P : ℕ → StrongDual ℝ E := fun n ↦ ∑ i ∈ Finset.range n, q ^ i • (g i - gLim)
  have hstep (n : ℕ) : dist (P n) (P (n + 1)) ≤ 2 * q ^ n := by
    rw [dist_comm, dist_eq_norm, Finset.sum_range_succ_sub_sum, norm_smul,
      Real.norm_of_nonneg (by positivity), mul_comm]
    gcongr
    linarith [norm_sub_le (g n) gLim, hgNorm n]
  obtain ⟨G, hG⟩ := cauchySeq_tendsto_of_complete
    (cauchySeq_of_le_geometric q 2 (by linarith) hstep)
  obtain ⟨c, hc, hGc⟩ := hattain G
  have hle (H : StrongDual ℝ E) : |H c| ≤ ‖H‖ := H.unit_le_opNorm c hc
  have huniform (n : ℕ) : θ / 4 + gLim c < g n c := by
    have hR : ‖P (n + 1) - G‖ ≤ q ^ n * (θ / 8) := by
      rw [← dist_eq_norm]
      refine (dist_le_of_le_geometric_of_tendsto q 2 (by linarith) hstep hG (n + 1)).trans ?_
      rw [div_le_iff₀ (by linarith), pow_succ, show θ / 8 = 4 * q by rw [hq]; ring]
      nlinarith [pow_pos hq0 n, mul_pos (pow_pos hq0 n) hq0]
    have h1 := norm_sub_norm_le (P (n + 1)) G
    have h2 := (abs_le.mp (hle (P (n + 1) - G))).1
    have h3 : P (n + 1) c = P n c + q ^ n * (g n c - gLim c) := by
      simp only [P, Finset.sum_range_succ, add_apply, smul_apply, sub_apply, smul_eq_mul]
    rw [sub_apply] at h2
    refine lt_sub_iff_add_lt.mp (lt_of_mul_lt_mul_left ?_ (pow_pos hq0 n).le)
    linarith [hinc n, (abs_le.mp (hle (P n))).2]
  have h : θ / 4 + gLimW c ≤ gLimW c :=
    (isClosed_le continuous_const (WeakDual.eval_continuous c)).mem_of_mapClusterPt hcluster
      (Eventually.of_forall fun n ↦ (huniform n).le)
  linarith

/-- If every continuous `𝕜`-linear functional on a normed space over an `RCLike` field `𝕜` attains
its norm on the closed unit ball, then, after restricting scalars to `ℝ`, every continuous
real-linear functional `f` takes the value `‖f‖` at some point of that ball. -/
private theorem james_norm_attainment_restrictScalars
    {𝕜 : Type*} [RCLike 𝕜]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    (h : ∀ f : StrongDual 𝕜 E,
      ∃ x ∈ Metric.closedBall (0 : E) 1, ‖f x‖ = ‖f‖) :
    let _ := NormedSpace.restrictScalars ℝ 𝕜 E
    ∀ f : StrongDual ℝ E, ∃ x : E, ‖x‖ ≤ 1 ∧ f x = ‖f‖ := by
  intro _ f
  obtain ⟨y, hy, hfy⟩ := h f.extendRCLike
  obtain ⟨u, hu, huy⟩ := RCLike.exists_norm_eq_mul_self (f.extendRCLike y : 𝕜)
  refine ⟨u • y, ?_, ?_⟩
  · rwa [norm_smul, hu, one_mul, ← mem_closedBall_zero_iff]
  · rw [← StrongDual.re_extendRCLike_apply (𝕜 := 𝕜) f (u • y), map_smul, smul_eq_mul, ← huy,
      RCLike.ofReal_re, hfy, StrongDual.norm_extendRCLike (𝕜 := 𝕜) f]

/-- Surjectivity of the canonical map into the real bidual implies surjectivity over an
`RCLike` field after restricting scalars. -/
private theorem james_surjective_inclusionInDoubleDual_of_restrictScalars
    {𝕜 : Type*} [RCLike 𝕜]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    (hreal :
      let _ := NormedSpace.restrictScalars ℝ 𝕜 E
      Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ E)) :
    Function.Surjective (NormedSpace.inclusionInDoubleDual 𝕜 E) := by
  let _ := NormedSpace.restrictScalars ℝ 𝕜 E
  intro Φ
  let e := StrongDual.extendRCLikeL (𝕜 := 𝕜) (F := E)
  obtain ⟨x, hx⟩ := hreal
    (RCLike.reCLM.comp ((Φ.restrictScalars ℝ).comp e.toContinuousLinearMap))
  -- A `𝕜`-linear functional is determined by its real part.
  refine ⟨x, (StrongDual.extendRCLikeL (𝕜 := 𝕜) (F := StrongDual 𝕜 E)).symm.injective
    (ContinuousLinearMap.ext fun f ↦ ?_)⟩
  obtain ⟨g, rfl⟩ := e.surjective f
  exact (StrongDual.re_extendRCLike_apply g x).trans (DFunLike.congr_fun hx g)

private theorem james_norm_attainment_of_surjective
    {𝕜 : Type*} [RCLike 𝕜]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    (hJ : Function.Surjective (NormedSpace.inclusionInDoubleDual 𝕜 E))
    (f : StrongDual 𝕜 E) :
    ∃ x ∈ Metric.closedBall (0 : E) 1, ‖f x‖ = ‖f‖ := by
  obtain ⟨Φ, hΦ, hΦf⟩ := exists_dual_vector'' 𝕜 f
  obtain ⟨x, rfl⟩ := hJ Φ
  refine ⟨x, mem_closedBall_zero_iff.mpr ?_, ?_⟩
  · exact ((NormedSpace.inclusionInDoubleDualLi 𝕜).norm_map x).ge.trans hΦ
  · rw [← NormedSpace.dual_def, hΦf, RCLike.norm_ofReal, abs_norm]

/--
**James' reflexivity theorem.** Let $\mathbb{K}$ be $\mathbb{R}$ or $\mathbb{C}$ and let $E$ be a
Banach space over $\mathbb{K}$. The canonical embedding of $E$ into its bidual $E^{**}$ is
surjective if and only if every continuous linear functional $f \colon E \to \mathbb{K}$ attains
its norm on the closed unit ball, that is, there is $x \in E$ with $\|x\| \le 1$ and
$|f(x)| = \|f\|$.

Proof: The reverse implication uses the general real James convex-block argument, with Goldstine
approximation and weak-star cluster hulls. Restriction of scalars transfers the result from real
scalars to $\mathbb{K}$.

Proves `Wanted` entry `james_reflexivity`.

Source:
R. C. James, Reflexivity and the Supremum of Linear Functionals, Ann. of Math. 66 (1957),
DOI 10.2307/1970122; Bourbaki form; Lean states `RCLike` Banach case with norm-attainment
equivalence for reflexivity.
-/
theorem james_reflexivity
    {𝕜 : Type*} [RCLike 𝕜]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E] :
    Function.Surjective (NormedSpace.inclusionInDoubleDual 𝕜 E)
      ↔ ∀ f : StrongDual 𝕜 E, ∃ x ∈ Metric.closedBall (0 : E) 1, ‖f x‖ = ‖f‖ := by
  refine ⟨james_norm_attainment_of_surjective, fun hattain ↦ ?_⟩
  apply james_surjective_inclusionInDoubleDual_of_restrictScalars
  let _ := NormedSpace.restrictScalars ℝ 𝕜 E
  by_contra hJ
  obtain ⟨x, f, θ, hθ, hx, hf, htri⟩ := james_triangular_sequences_of_not_surjective hJ
  obtain ⟨δ, hδ, hnorm⟩ := james_clusterHull_norm_eq f
  obtain ⟨fLimW, hfLimW, -⟩ := james_exists_cluster (f ∘ δ) fun n ↦ hf _
  have hfLim (j : ℕ) : WeakDual.toStrongDual fLimW (x (δ j)) ≤ θ :=
    (isClosed_le (WeakDual.eval_continuous (x (δ j))) continuous_const).mem_of_mapClusterPt hfLimW
      ((eventually_gt_atTop j).mono fun n hn ↦ (htri _ _ (hδ hn)).2.le)
  obtain ⟨g, hg, hselect⟩ := james_select_convex_blocks (x ∘ δ) (f ∘ δ)
    (WeakDual.toStrongDual fLimW) θ hθ (fun n ↦ hx _) (fun j n hjn ↦ (htri _ _ (hδ hjn)).1) hfLim
  have hgNorm (n : ℕ) : ‖g n‖ ≤ 1 := mem_closedBall_zero_iff.mp <| convexHull_min (by
    rintro _ ⟨k, -, rfl⟩
    exact mem_closedBall_zero_iff.mpr (hf (δ k))) (convex_closedBall 0 1) (hg n)
  obtain ⟨gLimW, hgLim, hgLimNorm⟩ := james_exists_cluster g hgNorm
  have hgLimK := james_cluster_convexBlocks_mem (f ∘ δ) g (fun n ↦ hf _) hg hgLim
  have hgSpan (n : ℕ) : g n ∈ Submodule.span ℝ (Set.range f) :=
    Submodule.span_mono ((image_subset_range _ _).trans (range_comp_subset_range δ f))
      (affineSpan_subset_span (convexHull_subset_affineSpan _ (hg n)))
  have hpartialNorm (n : ℕ) :
      ‖∑ i ∈ Finset.range n, (θ / 32) ^ i • (g i - WeakDual.toStrongDual fLimW)‖ =
        ‖∑ i ∈ Finset.range n, (θ / 32) ^ i • (g i - WeakDual.toStrongDual gLimW)‖ := by
    simp_rw [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul]
    exact hnorm fLimW (subset_closedConvexHull hfLimW) gLimW hgLimK _
      (Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (hgSpan i)) _
  exact james_geometric_series_contradiction (james_norm_attainment_restrictScalars hattain) g gLimW
    θ hθ hgNorm hgLimNorm (fun n ↦ by simpa only [← hpartialNorm] using hselect n) hgLim

end MathlibExt.Analysis.FunctionalAnalysis.BanachSpaceWanted
