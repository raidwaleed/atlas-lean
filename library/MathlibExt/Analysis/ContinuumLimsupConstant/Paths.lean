/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Topology.Connected.LocallyPathConnected

/-!
# Reaching levels in logarithmic coordinates

Project the open set of points reachable from the left half-plane, allowing every sheet of
the exponential. Connectedness gives paths to arbitrarily high levels in this open set; no
path in the given continuum is assumed. Stop at the first visit to the highest level and mark
the last visit to each lower one.
-/

open Set Metric Topology
open Complex (exp continuous_exp norm_exp continuous_re isOpenMap_exp exp_log)
open scoped unitInterval
noncomputable section
namespace MathlibExt.Analysis.ContinuumLimsupConstantWanted.Band

variable {Q : ℝ} {W Γ : Set ℂ} {X : ℕ → ℝ} {N : ℕ}

private def reached (W : Set ℂ) (Q : ℝ) := {z | ∃ p : ℂ, p.re < Q ∧ JoinedIn W p z}

private lemma reached_open (hW : IsOpen W) (Q : ℝ) :
    IsOpen (reached W Q) ∧ IsOpen (W \ reached W Q) := by
  constructor
  · refine isOpen_iff_mem_nhds.mpr fun z hz => ?_
    obtain ⟨p, hp, hj⟩ := hz
    exact Filter.mem_of_superset ((hW.pathComponentIn p).mem_nhds hj) fun w hw => ⟨p, hp, hw⟩
  · refine isOpen_iff_mem_nhds.mpr fun z hz => ?_
    refine Filter.mem_of_superset ((hW.pathComponentIn z).mem_nhds (JoinedIn.refl hz.1)) ?_
    intro w hw
    change JoinedIn W z w at hw
    refine ⟨hw.target_mem, ?_⟩
    rintro ⟨p, hp, hj⟩
    exact hz.2 ⟨p, hp, hj.trans hw.symm⟩

private lemma same_sheet (hp : ∀ z w : ℂ, exp z = exp w → z ∈ W → w ∈ W) {z w : ℂ}
    (hz : z ∈ reached W Q) (he : exp z = exp w) : w ∈ reached W Q := by
  obtain ⟨p, hp', hj⟩ := hz
  have hr : z.re = w.re := Real.exp_injective (by rw [← norm_exp, ← norm_exp, he])
  let f := fun y : ℂ => y + (w - z)
  have hs : f '' W ⊆ W := by
    rintro _ ⟨y, hy, rfl⟩
    refine hp y _ ?_ hy
    simp [f, Complex.exp_add, Complex.exp_sub, he, Complex.exp_ne_zero]
  have h := (hj.map (f := f) (by fun_prop)).mono hs
  rw [show f z = w by unfold f; ring] at h
  exact ⟨f p, by simp [f, hr, hp'], h⟩

private lemma reach_far (hΓ : IsPreconnected Γ) (hu : ¬Bornology.IsBounded Γ)
    (hp : ∃ z ∈ Γ, ‖z‖ < Real.exp Q) (hW : IsOpen W)
    (hleft : ∀ z : ℂ, z.re < Q → z ∈ W) (hin : ∀ z : ℂ, exp z ∈ Γ → z ∈ W)
    (hper : ∀ z w : ℂ, exp z = exp w → z ∈ W → w ∈ W) {R : ℝ} (hR : Q < R) :
    ∃ p z : ℂ, p.re < Q ∧ R < z.re ∧ JoinedIn W p z := by
  let U := ball (0 : ℂ) (Real.exp Q) ∪ exp '' reached W Q
  let V := exp '' (W \ reached W Q)
  obtain ⟨h₁, h₂⟩ := reached_open hW Q
  have hU : IsOpen U := isOpen_ball.union (isOpenMap_exp _ h₁)
  have hV : IsOpen V := isOpenMap_exp _ h₂
  have hdis : Disjoint U V := by
    rw [disjoint_left]
    rintro _ hy ⟨w, ⟨_, hn⟩, rfl⟩
    rcases hy with h | ⟨z, hz, he⟩
    · rw [mem_ball, dist_zero_right, norm_exp, Real.exp_lt_exp] at h
      exact hn ⟨w, h, JoinedIn.refl (hleft _ h)⟩
    exact hn (same_sheet hper hz he)
  have hcover : Γ ⊆ U ∪ V := by
    intro z hz
    by_cases h : z = 0
    · exact Or.inl (Or.inl (by simp [h, Real.exp_pos]))
    have hw : Complex.log z ∈ W := hin _ (by rwa [exp_log h])
    by_cases hr : Complex.log z ∈ reached W Q
    · exact Or.inl (Or.inr ⟨_, hr, exp_log h⟩)
    exact Or.inr ⟨_, ⟨hw, hr⟩, exp_log h⟩
  obtain ⟨p, hp, hp'⟩ := hp
  have hsub : Γ ⊆ U := hΓ.subset_left_of_subset_union hU hV hdis hcover
    ⟨p, hp, Or.inl (by rwa [mem_ball, dist_zero_right])⟩
  have he : ¬ Γ ⊆ closedBall (0 : ℂ) (Real.exp R) := fun h =>
    hu ((isBounded_iff_subset_closedBall 0).mpr ⟨_, h⟩)
  obtain ⟨z, hz, hz'⟩ := Set.not_subset.mp he
  rw [mem_closedBall, dist_zero_right, not_le] at hz'
  rcases hsub hz with h | ⟨w, ⟨q, hq, hj⟩, rfl⟩
  · rw [mem_ball, dist_zero_right] at h
    exact (h.not_ge ((Real.exp_lt_exp.mpr hR).trans hz').le).elim
  rw [norm_exp, Real.exp_lt_exp] at hz'
  exact ⟨q, w, hq, hz', hj⟩

private lemma first_hit {f : I → ℝ} (hf : Continuous f) {a : ℝ} (h₀ : f 0 ≤ a) (h₁ : a ≤ f 1) :
    ∃ t : I, f t = a ∧ ∀ u ≤ t, f u ≤ a := by
  have ha : a ∈ f '' Icc 0 1 := intermediate_value_Icc zero_le_one hf.continuousOn ⟨h₀, h₁⟩
  have hc : IsCompact {u : I | f u = a} := (isClosed_eq hf continuous_const).isCompact
  obtain ⟨v, _, hv⟩ := ha
  obtain ⟨t, ht, hmin⟩ := hc.exists_isMinOn ⟨v, hv⟩ continuous_id.continuousOn
  refine ⟨t, ht, fun u hu => ?_⟩
  by_contra! h
  obtain ⟨v, hv, he⟩ := intermediate_value_Icc (show (0 : I) ≤ u from bot_le)
    hf.continuousOn (show a ∈ Icc (f 0) (f u) from ⟨h₀, h.le⟩)
  have htv : t ≤ v := hmin he
  have hut := le_antisymm hu (htv.trans hv.2)
  exact h.ne (hut ▸ (show f t = a from ht).symm)

private lemma last_hit {f : I → ℝ} (hf : Continuous f) {a : ℝ} {t : I}
    (h₀ : f 0 ≤ a) (h₁ : a ≤ f t) :
    ∃ s ≤ t, f s = a ∧ (∀ u ≤ t, f u = a → u ≤ s) ∧ ∀ u ∈ Icc s t, a ≤ f u := by
  obtain ⟨v, hv, he⟩ := intermediate_value_Icc (show (0 : I) ≤ t from bot_le)
    hf.continuousOn (show a ∈ Icc (f 0) (f t) from ⟨h₀, h₁⟩)
  have hc : IsCompact (Iic t ∩ {u | f u = a}) :=
    (isClosed_Iic.inter (isClosed_eq hf continuous_const)).isCompact
  obtain ⟨s, ⟨hst, hs⟩, hmax⟩ := hc.exists_isMaxOn ⟨v, hv.2, he⟩ continuous_id.continuousOn
  refine ⟨s, hst, hs, fun u hu hu' => hmax ⟨hu, hu'⟩, fun u hu => ?_⟩
  by_contra! h
  obtain ⟨v, hv, he⟩ := intermediate_value_Icc hu.2 hf.continuousOn
    (show a ∈ Icc (f u) (f t) from ⟨h.le, h₁⟩)
  have hvs : v ≤ s := hmax ⟨hv.2, he⟩
  have hus := le_antisymm (hv.1.trans hvs) hu.1
  exact h.ne (hus ▸ (show f s = a from hs))

private lemma mark_levels (hX : StrictMono X) {p z : ℂ} (hp : p.re < X 0) (hz : X N < z.re)
    (hj : JoinedIn W p z) :
    ∃ (S : Set ℂ) (w : ℕ → ℂ), S ⊆ W ∧ IsPreconnected S ∧ p ∈ S ∧
      (∀ i ≤ N, w i ∈ S ∧ (w i).re = X i) ∧
      ∀ i < N, ∃ P ⊆ S, IsPreconnected P ∧ w i ∈ P ∧ w (i + 1) ∈ P ∧
        ∀ u ∈ P, u.re ∈ Icc (X i) (X N) := by
  obtain ⟨γ, hγ⟩ := hj
  let f := fun u => (γ u).re
  have hf : Continuous f := continuous_re.comp γ.continuous
  have h₀ (i) : f 0 ≤ X i := by simpa [f] using hp.le.trans (hX.monotone (Nat.zero_le i))
  obtain ⟨t, ht, hmax⟩ := first_hit hf (h₀ N) (by simpa [f] using hz.le)
  have hle (i : ℕ) (hi : i ≤ N) : X i ≤ f t := ht.symm ▸ hX.monotone hi
  choose! s hs he hlast hmin using fun i hi => last_hit hf (h₀ i) (hle i hi)
  refine ⟨γ '' Icc 0 t, fun i => γ (s i), image_subset_iff.mpr (fun u _ => hγ u),
    isPreconnected_Icc.image γ γ.continuous.continuousOn, ⟨0, ⟨le_rfl, bot_le⟩, γ.source⟩,
    fun i hi => ⟨⟨s i, ⟨bot_le, hs i hi⟩, rfl⟩, he i hi⟩, ?_⟩
  intro i hi
  have hi' : i + 1 ≤ N := hi
  have hab : s i ≤ s (i + 1) := by
    obtain ⟨u, hu, hu'⟩ := intermediate_value_Icc (hs i hi.le) hf.continuousOn
      (show X (i + 1) ∈ Icc (f (s i)) (f t) from
        ⟨by rw [he i hi.le]; exact hX.monotone (Nat.le_succ _), hle _ hi'⟩)
    exact hu.1.trans (hlast _ hi' _ hu.2 hu')
  refine ⟨γ '' Icc (s i) t, image_mono (Icc_subset_Icc bot_le le_rfl),
    isPreconnected_Icc.image γ γ.continuous.continuousOn, ⟨_, ⟨le_rfl, hs i hi.le⟩, rfl⟩,
    ⟨_, ⟨hab, hs _ hi'⟩, rfl⟩, ?_⟩
  rintro _ ⟨u, hu, rfl⟩
  exact ⟨hmin i hi.le u hu, hmax u hu.2⟩

/-- Suppose `Γ` is preconnected and unbounded, meets the open disk of radius `exp Q`, and the
continuous function `F` satisfies `‖F z‖ < exp (-K L (log ‖z‖))` on `Γ` from that radius on, for
continuous `L`. For any strictly increasing levels `X i > Q` and index `N`, there is a
preconnected set in logarithmic coordinates meeting `Re ≤ Q` and the first `N + 1` levels,
with the corresponding weak bound when `Re > Q`. Each consecutive pair of marked points lies
in a preconnected subset between the lower level and `X N`. -/
public theorem level_paths (hΓ : IsPreconnected Γ) (hu : ¬Bornology.IsBounded Γ)
    (hp : ∃ z ∈ Γ, ‖z‖ < Real.exp Q) {F : ℂ → ℂ} (hF : Continuous F) {L : ℝ → ℝ}
    (hL : Continuous L) {K : ℝ}
    (hlow : ∀ z ∈ Γ, Real.exp Q ≤ ‖z‖ → ‖F z‖ < Real.exp (-K * L (Real.log ‖z‖)))
    (hX : StrictMono X) (hQ : Q < X 0) (N : ℕ) :
    ∃ (S : Set ℂ) (w : ℕ → ℂ), IsPreconnected S ∧ (∃ p ∈ S, p.re ≤ Q) ∧
      (∀ z ∈ S, Q < z.re → ‖F (exp z)‖ ≤ Real.exp (-K * L z.re)) ∧
      (∀ i ≤ N, w i ∈ S ∧ (w i).re = X i) ∧
      ∀ i < N, ∃ P ⊆ S, IsPreconnected P ∧ w i ∈ P ∧ w (i + 1) ∈ P ∧
        ∀ u ∈ P, u.re ∈ Icc (X i) (X N) := by
  let W := {z : ℂ | z.re < Q ∨ ‖F (exp z)‖ < Real.exp (-K * L z.re)}
  have hW : IsOpen W := (isOpen_lt continuous_re continuous_const).union
    (isOpen_lt (hF.comp continuous_exp).norm (by fun_prop))
  have hin (z : ℂ) (hz : exp z ∈ Γ) : z ∈ W := by
    rcases lt_or_ge z.re Q with h | h
    · exact Or.inl h
    · right
      have h' : Real.exp Q ≤ ‖exp z‖ := by rw [norm_exp]; exact Real.exp_le_exp.mpr h
      simpa only [norm_exp, Real.log_exp] using hlow _ hz h'
  have hper (z w : ℂ) (he : exp z = exp w) (hz : z ∈ W) : w ∈ W := by
    have h : z.re = w.re := Real.exp_injective (by rw [← norm_exp, ← norm_exp, he])
    simpa only [W, mem_ofPred_eq, h, he] using hz
  obtain ⟨p, z, hp', hz, hj⟩ := reach_far hΓ hu hp hW (fun _ h => Or.inl h) hin hper
    (hQ.trans_le (hX.monotone (Nat.zero_le N)))
  obtain ⟨S, w, hs, hc, hmem, hw, hh⟩ := mark_levels hX (hp'.trans hQ) hz hj
  refine ⟨S, w, hc, ⟨p, hmem, hp'.le⟩, ?_, hw, hh⟩
  intro u hu h
  exact ((hs hu).resolve_left h.not_gt).le

end MathlibExt.Analysis.ContinuumLimsupConstantWanted.Band
