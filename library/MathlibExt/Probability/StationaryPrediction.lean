/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.Topology.Algebra.Module.FiniteDimension
import MathlibExt.LinearAlgebra.Matrix.GramIsometry

/-!
# One-step innovations of a stationary process

The inner product is linear in the second argument. The past includes the present observation,
so prediction at time $t$ uses the past through $t-1$. All equalities are in $L^2$.
-/

public section

open MeasureTheory Set Submodule
open scoped InnerProductSpace

namespace StationaryPrediction

variable {Ω 𝕜 : Type*} [MeasurableSpace Ω] [RCLike 𝕜] {μ : Measure Ω}
  (X : ℤ → Lp 𝕜 2 μ)

/-- The closed linear span in $L^2$ of the observations at all integer times at most $t$,
indexed by their nonnegative lags from $t$. -/
noncomputable abbrev past (t : ℤ) : Submodule 𝕜 (Lp 𝕜 2 μ) :=
  (span 𝕜 (Set.range fun j : ℕ => X (t - j))).topologicalClosure

/-- The one-step innovation: the observation at $t$ minus its orthogonal projection onto
the closed linear span of the observations through $t-1$. -/
@[expose]
noncomputable def innovation (t : ℤ) : Lp 𝕜 2 μ :=
  X t - (past X (t - 1)).starProjection (X t)

private lemma obs_mem {s t : ℤ} (h : s ≤ t) : X s ∈ past X t :=
  le_topologicalClosure _ (subset_span ⟨(t - s).toNat, congrArg X (by omega)⟩)

private lemma past_le {t : ℤ} {S : Submodule 𝕜 (Lp 𝕜 2 μ)} (hc : IsClosed (S : Set (Lp 𝕜 2 μ)))
    (h : ∀ s ≤ t, X s ∈ S) : past X t ≤ S := by
  refine topologicalClosure_minimal _ (span_le.mpr ?_) hc
  rintro _ ⟨j, rfl⟩
  exact h _ (by omega)

private lemma past_mono : Monotone (past X) := fun _ _ h =>
  past_le X (isClosed_topologicalClosure _) fun _ hs => obs_mem X (hs.trans h)

private lemma innovation_mem (t : ℤ) : innovation X t ∈ past X t :=
  (past X t).sub_mem (obs_mem X le_rfl)
    (past_mono X (show t - 1 ≤ t by omega) (starProjection_apply_mem _ _))

private lemma shift_exists
    (h : ∀ t s t' s' : ℤ, t - s = t' - s' → ⟪X s, X t⟫_𝕜 = ⟪X s', X t'⟫_𝕜) (t u : ℤ) :
    ∃ B : past X t ≃ₗᵢ[𝕜] past X u, ∀ s : ℤ, ∀ hs : s ≤ t,
      (B ⟨X s, obs_mem X hs⟩).val = X (u - (t - s)) := by
  let v (a : ℤ) (j : ℕ) := X (a - j)
  let V (a : ℤ) := span 𝕜 (Set.range (v a))
  let i (a : ℤ) : V a →ₗ[𝕜] past X a := inclusion (V a).le_topologicalClosure
  have hd (a : ℤ) : DenseRange (i a) :=
    (denseRange_inclusion_iff (s := (V a : Set (Lp 𝕜 2 μ))) subset_closure).2 Subset.rfl
  have hg : Matrix.gram 𝕜 (v t) = Matrix.gram 𝕜 (v u) := by
    ext j k
    exact h (t - k) (t - j) (u - k) (u - j) (by omega)
  obtain ⟨e, he⟩ := (Matrix.gram_eq_iff_exists_linearIsometryEquiv_span _ _).mp hg
  have hn (x : V t) : ‖i u (e.toLinearEquiv x)‖ = ‖i t x‖ := e.norm_map x
  let B := e.toLinearEquiv.extendOfIsometry (i t) (i u) (hd t) (hd u) hn
  refine ⟨B, fun s hs => ?_⟩
  let j := (t - s).toNat
  let x : V t := ⟨v t j, subset_span (Set.mem_range_self j)⟩
  have hx : (⟨X s, obs_mem X hs⟩ : past X t) = i t x := by
    apply Subtype.ext
    exact congrArg X (show s = t - j by omega)
  rw [hx, show B (i t x) = i u (e x) from
    LinearEquiv.extendOfIsometry_eq _ _ _ _ _ _ _]
  exact (he j).trans (congrArg X (show u - j = u - (t - s) by omega))

private noncomputable def onPast {t u : ℤ} (B : past X t ≃ₗᵢ[𝕜] past X u) :
    Lp 𝕜 2 μ →L[𝕜] Lp 𝕜 2 μ :=
  (past X u).subtypeL.comp
    (B.toLinearIsometry.toContinuousLinearMap.comp (past X t).orthogonalProjectionOnto)

private lemma onPast_apply {t u : ℤ} (B : past X t ≃ₗᵢ[𝕜] past X u)
    {x : Lp 𝕜 2 μ} (hx : x ∈ past X t) : onPast X B x = (B ⟨x, hx⟩).val := by
  change (B ((past X t).orthogonalProjectionOnto (⟨x, hx⟩ : past X t))).val = _
  rw [orthogonalProjectionOnto_mem_subspace_eq_self]

private lemma shift_innovation {t u : ℤ} (B : past X t ≃ₗᵢ[𝕜] past X u)
    (hB : ∀ s : ℤ, ∀ hs : s ≤ t, (B ⟨X s, obs_mem X hs⟩).val = X (u - (t - s)))
    {s : ℤ} (hs : s ≤ t) :
    (B ⟨innovation X s, past_mono X hs (innovation_mem X s)⟩).val =
      innovation X (u - (t - s)) := by
  let b := onPast X B
  let r := u - (t - s)
  have hb (k : ℤ) (hk : k ≤ t) : b (X k) = X (u - (t - k)) :=
    (onPast_apply X B (obs_mem X hk)).trans (hB k hk)
  have hm : past X (s - 1) ≤ (past X (r - 1)).comap b.toLinearMap := by
    refine past_le X ((isClosed_topologicalClosure _).preimage b.continuous) ?_
    intro k hk
    change b (X k) ∈ past X (r - 1)
    rw [hb k (by omega)]
    exact obs_mem X (by omega)
  have ho : past X (r - 1) ≤ (𝕜 ∙ b (innovation X s))ᗮ := by
    refine past_le X (isClosed_orthogonal _) ?_
    intro k hk
    let j := t - (u - k)
    have hj : j ≤ s - 1 := by omega
    have hjt : j ≤ t := by omega
    have he : b (X j) = X k := (hb j hjt).trans (congrArg X (by omega))
    rw [mem_orthogonal_singleton_iff_inner_right, ← he]
    rw [show b (X j) = _ from onPast_apply X B (obs_mem X hjt),
      show b (innovation X s) = _ from onPast_apply X B (past_mono X hs (innovation_mem X s))]
    exact (B.inner_map_map _ _).trans
      (show ⟪innovation X s, X j⟫_𝕜 = 0 from starProjection_inner_eq_zero _ _ (obs_mem X hj))
  have hz : b (innovation X s) ∈ (past X (r - 1))ᗮ := by
    rw [mem_orthogonal]
    exact fun _ hx => mem_orthogonal_singleton_iff_inner_left.mp (ho hx)
  have hp : (past X (r - 1)).starProjection (X r) =
      b ((past X (s - 1)).starProjection (X s)) := by
    refine eq_starProjection_of_mem_orthogonal (hm (starProjection_apply_mem _ _)) ?_
    rw [innovation, map_sub, hb s hs] at hz
    exact hz
  rw [← onPast_apply, innovation, innovation, map_sub, hb s hs, hp]

private theorem shift_and_wandering_of_gram
    (h : ∀ t s t' s' : ℤ, t - s = t' - s' → ⟪X s, X t⟫_𝕜 = ⟪X s', X t'⟫_𝕜) (t : ℤ) :
    let M := past X t
    let N := past X (t - 1)
    let Z := innovation X t
    let W := 𝕜 ∙ Z
    (∃! B : M ≃ₗᵢ[𝕜] N,
      (∀ s ≤ t, ∃ hs : X s ∈ M, (B ⟨X s, hs⟩).val = X (s - 1)) ∧
      ∃ hz : Z ∈ M, (B ⟨Z, hz⟩).val = innovation X (t - 1)) ∧
    M ⊓ Nᗮ = W ∧ M = N ⊔ W ∧ Disjoint N W ∧
    Z ∈ M ∧ Z ∈ Nᗮ ∧ (X t ∈ N → W = ⊥) := by
  intro M N Z W
  have hM : N ≤ M := past_mono X (by omega)
  have hz : Z ∈ M := innovation_mem X t
  have ho : Z ∈ Nᗮ := sub_starProjection_mem_orthogonal _
  have hw : W ≤ Nᗮ := (span_singleton_le_iff_mem _ _).mpr ho
  have hsup : M = N ⊔ W := by
    refine le_antisymm ?_ (sup_le hM ((span_singleton_le_iff_mem _ _).mpr hz))
    refine past_le X (isClosed_sup_finiteDimensional N W (isClosed_topologicalClosure _)) ?_
    intro s hs
    rcases hs.eq_or_lt with rfl | hst
    · exact mem_sup.mpr ⟨N.starProjection (X s), N.starProjection_apply_mem _, Z,
        mem_span_singleton_self _, add_sub_cancel _ _⟩
    · exact (show N ≤ N ⊔ W from le_sup_left) (obs_mem X (show s ≤ t - 1 by omega))
  have hinf : M ⊓ Nᗮ = W := by
    rw [hsup, sup_comm, sup_inf_assoc_of_le _ hw, inf_orthogonal_eq_bot, sup_bot_eq]
  refine ⟨?_, hinf, hsup, N.orthogonal_disjoint.mono_right hw, hz, ho, ?_⟩
  · obtain ⟨B, hB⟩ := shift_exists X h t (t - 1)
    have hb (s : ℤ) (hs : s ≤ t) : (B ⟨X s, obs_mem X hs⟩).val = X (s - 1) :=
      (hB s hs).trans (congrArg X (by omega))
    refine ⟨B, ⟨fun s hs => ⟨_, hb s hs⟩, hz, ?_⟩, ?_⟩
    · exact (shift_innovation X B hB le_rfl).trans (congrArg (innovation X) (by omega))
    · rintro C ⟨hC, -⟩
      have he : Set.EqOn (onPast X C) (onPast X B) (M : Set (Lp 𝕜 2 μ)) := by
        apply ContinuousLinearMap.eqOn_closure_span
        rintro _ ⟨j, rfl⟩
        have hj : t - (j : ℤ) ≤ t := by omega
        obtain ⟨hx, hc⟩ := hC _ hj
        rw [onPast_apply X C hx, onPast_apply X B hx, hc, hb _ hj]
      exact LinearIsometryEquiv.ext fun x => Subtype.ext (by
        simpa only [onPast_apply X C x.property, onPast_apply X B x.property] using he x.property)
  · intro hx
    apply span_singleton_eq_bot.mpr
    exact sub_eq_zero.mpr (N.starProjection_eq_self_iff.mpr hx).symm

/-- **One-step innovations as a wandering subspace.** For a centered weakly stationary real or
complex process on a probability space, the backward shift on the closed past through $t$ is the
unique linear isometry onto the past through $t-1$ taking each observation to its predecessor.
It also takes the innovation at $t$ to its predecessor. The innovation belongs to the current
past and is orthogonal to the earlier past in $L^2$. Its span is the wandering subspace and
complements the earlier past in the current one. The span is zero if the current observation
already belongs to the earlier past. The probability and centering assumptions are retained for
the process interpretation; the geometric conclusions need only stationarity of inner products.

Derived here. The reference is contextual and concerns the white-noise property when the
innovation variance is positive.

Source: [P. J. Brockwell and R. A. Davis, *Time Series: Theory and Methods*
(1991, Theorem 5.7.1)][brockwell1991timeseries] (not read; unverified). -/
theorem existsUnique_shift_and_wandering [_hμ : IsProbabilityMeasure μ]
    (_hmean : ∀ t, (∫ ω, X t ω ∂μ) = 0)
    (h : ∀ t s t' s' : ℤ, t - s = t' - s' → ⟪X s, X t⟫_𝕜 = ⟪X s', X t'⟫_𝕜) (t : ℤ) :
    let M := past X t
    let N := past X (t - 1)
    let Z := innovation X t
    let W := 𝕜 ∙ Z
    (∃! B : M ≃ₗᵢ[𝕜] N,
      (∀ s ≤ t, ∃ hs : X s ∈ M, (B ⟨X s, hs⟩).val = X (s - 1)) ∧
      ∃ hz : Z ∈ M, (B ⟨Z, hz⟩).val = innovation X (t - 1)) ∧
    M ⊓ Nᗮ = W ∧ M = N ⊔ W ∧ Disjoint N W ∧
    Z ∈ M ∧ Z ∈ Nᗮ ∧ (X t ∈ N → W = ⊥) :=
  shift_and_wandering_of_gram X h t

private lemma mean_innovation [IsFiniteMeasure μ]
    (hmean : ∀ t, (∫ ω, X t ω ∂μ) = 0) (t : ℤ) : (∫ ω, innovation X t ω ∂μ) = 0 := by
  let c := indicatorConstLp 2 MeasurableSet.univ (measure_ne_top μ univ) (1 : 𝕜)
  have hc (x : Lp 𝕜 2 μ) : ⟪c, x⟫_𝕜 = ∫ ω, x ω ∂μ := by
    unfold c
    rw [L2.inner_indicatorConstLp_one, setIntegral_univ]
  have hm : past X t ≤ (𝕜 ∙ c)ᗮ := by
    refine past_le X (isClosed_orthogonal _) fun s _ => ?_
    exact mem_orthogonal_singleton_iff_inner_right.mpr ((hc _).trans (hmean s))
  rw [← hc]
  exact mem_orthogonal_singleton_iff_inner_right.mp (hm (innovation_mem X t))

private lemma lag_pairing
    (h : ∀ t s t' s' : ℤ, t - s = t' - s' → ⟪X s, X t⟫_𝕜 = ⟪X s', X t'⟫_𝕜)
    (j : ℕ) (s t : ℤ) : ⟪innovation X (t - j), X t⟫_𝕜 = ⟪innovation X (s - j), X s⟫_𝕜 := by
  obtain ⟨B, hB⟩ := shift_exists X h t s
  have hj : t - (j : ℤ) ≤ t := by omega
  let x : past X t := ⟨innovation X (t - j), past_mono X hj (innovation_mem X _)⟩
  let y : past X t := ⟨X t, obs_mem X le_rfl⟩
  have hx : (B x).val = innovation X (s - j) :=
    (shift_innovation X B hB hj).trans (congrArg (innovation X) (by omega))
  have hy : (B y).val = X s := (hB t le_rfl).trans (congrArg X (by omega))
  rw [← hx, ← hy]
  exact (B.inner_map_map x y).symm

/-- **Innovation covariance and constant lag pairings.** For a centered weakly stationary real
or complex process on a probability space, put $Z_t=X_t-P_{M_{t-1}}X_t$ and
$\sigma^2=\mathbb E|Z_0|^2$. Each innovation is centered, and $\mathbb E[Z_t\overline{Z_s}]$
is $\sigma^2$ at equal times and zero otherwise. When $\sigma^2=0$ all innovations vanish in
$L^2$. When it is positive they have positive squared norms and form white noise in the
second-moment sense, without any assertion of independence. For each nonnegative integer $j$,
$\mathbb E[X_t\overline{Z_{t-j}}]$ is independent of $t$, with value $\sigma^2$ at lag zero.
The inner product is linear in its second argument. The lag and zero-variance claims are derived
here. The reference concerns only the positive-variance white-noise property.

Source: [P. J. Brockwell and R. A. Davis, *Time Series: Theory and Methods*
(1991, Theorem 5.7.1)][brockwell1991timeseries] (not read; unverified). -/
theorem innovation_covariance_and_lags [IsProbabilityMeasure μ]
    (hmean : ∀ t, (∫ ω, X t ω ∂μ) = 0)
    (h : ∀ t s t' s' : ℤ, t - s = t' - s' → ⟪X s, X t⟫_𝕜 = ⟪X s', X t'⟫_𝕜) :
    let Z := innovation X
    let variance0 := ∫ ω, ‖Z 0 ω‖ ^ 2 ∂μ
    (∀ t, (∫ ω, Z t ω ∂μ) = 0) ∧
    (∀ s t, ⟪Z s, Z t⟫_𝕜 = if s = t then (variance0 : 𝕜) else 0) ∧
    (variance0 = 0 → ∀ t, Z t = 0) ∧
    (0 < variance0 → ∀ t, 0 < ‖Z t‖ ^ 2) ∧
    (∀ (j : ℕ) (s t : ℤ), ⟪Z (t - j), X t⟫_𝕜 = ⟪Z (s - j), X s⟫_𝕜) ∧
    (∀ t, ⟪Z t, X t⟫_𝕜 = (variance0 : 𝕜)) := by
  intro Z variance0
  have ho (t : ℤ) : Z t ∈ (past X (t - 1))ᗮ := sub_starProjection_mem_orthogonal _
  have hdiag (t : ℤ) : ⟪Z t, Z t⟫_𝕜 = ⟪Z t, X t⟫_𝕜 := by
    change ⟪Z t, X t - (past X (t - 1)).starProjection (X t)⟫_𝕜 = _
    rw [inner_sub_right, inner_left_of_mem_orthogonal (starProjection_apply_mem _ _) (ho t),
      sub_zero]
  have hzero (t : ℤ) : ⟪Z t, X t⟫_𝕜 = (variance0 : 𝕜) := by
    have hp : ⟪Z t, X t⟫_𝕜 = ⟪Z 0, X 0⟫_𝕜 := by simpa using lag_pairing X h 0 0 t
    rw [hp, ← hdiag, L2.inner_def]
    unfold variance0
    rw [← integral_ofReal]
    simp only [inner_self_eq_norm_sq_to_K, RCLike.ofReal_pow]
  have hvar (t : ℤ) := (hdiag t).trans (hzero t)
  refine ⟨mean_innovation X hmean, ?_, ?_, ?_, lag_pairing X h, hzero⟩
  · intro s t
    split_ifs with hst
    · subst s; exact hvar t
    rcases lt_or_gt_of_ne hst with hlt | hgt
    · exact inner_right_of_mem_orthogonal
        (past_mono X (show s ≤ t - 1 by omega) (innovation_mem X s)) (ho t)
    · exact inner_left_of_mem_orthogonal
        (past_mono X (show t ≤ s - 1 by omega) (innovation_mem X t)) (ho s)
  · intro hv t
    exact inner_self_eq_zero.mp (by simpa [hv] using hvar t : ⟪Z t, Z t⟫_𝕜 = 0)
  · intro hv t
    rwa [← inner_self_eq_norm_sq (𝕜 := 𝕜), hvar, RCLike.ofReal_re]

end StationaryPrediction
