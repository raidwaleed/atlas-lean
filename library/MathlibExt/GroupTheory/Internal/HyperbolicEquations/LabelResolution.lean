/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.Internal.HyperbolicEquations.LabelAxis

/-!
# Labelled deformations from a simplicial resolution
-/

@[expose] public section

open MathlibExt.GroupTheory.TreeAction

universe u v

open Set Filter Metric MulAction

namespace MathlibExt.GroupTheory.Shortening.Internal.Labels

open BestvinaPaulin.Internal StableKernel.Internal

variable {G : Type v} [Group G] {T : Type u} [MetricSpace T] [MulAction G T]
  {U Z : Type*} [Group U] [MulAction G Z] {f : G →* U} (l : Labels f Z)

-- The size condition on carriers of the labels.
def Thick : Prop := ∀ A z, l.carries A z → ∃ L : Subgroup G, L ≤ A ∧ ¬ L.FG

private theorem Thick.restrict {l : Labels f Z} (h : l.Thick) (A : Subgroup G) :
    (l.restrict A).Thick := by
  intro B z hz
  obtain ⟨L, hL, hn⟩ := h _ _ hz
  have hle : L ≤ A := hL.trans (Subgroup.map_subtype_le B)
  refine ⟨L.subgroupOf A, fun x hx => ?_, fun hf => hn ?_⟩
  · obtain ⟨y, hy, he⟩ := hL hx
    exact (show y = x from A.subtype_injective he) ▸ hy
  · change (L.subgroupOf A).FG at hf
    obtain ⟨s, he, hfin⟩ := (Subgroup.fg_iff _).mp hf
    refine (Subgroup.fg_iff _).mpr ⟨A.subtype '' s, ?_, hfin.image _⟩
    rw [← MonoidHom.map_closure, he, Subgroup.map_subgroupOf_eq_of_le hle]

private theorem deforms_of_no_carrier {H : Set (Subgroup G)} {S : Subgroup U} (h : Shrinks S f H)
    (hn : ∀ A ∈ H, ∀ z, ¬ l.carries A z) : l.Deforms S H := by
  obtain ⟨ψ, hψ⟩ := h
  refine ⟨ψ, fun _ => 1, fun _ _ => by simp, fun A ha => ?_⟩
  obtain ⟨c, hc⟩ := hψ A ha
  exact ⟨c, hc, fun z hz => False.elim (hn A ha z hz)⟩

variable {Γ ι : Type*} [Group Γ] [Finite ι] {P : Group.Generators Γ ι} {δ : ℝ}
  {μ : ℕ → ℝ} {ω : Ultrafilter ℕ} {f : G →* Germ (ω : Filter ℕ) Γ} {l : Labels f Z}
  {H : Set (Subgroup G)} [Countable G] [IsIsometricSMul G T]

private theorem basic (hl : l.Thick) (hP : @IsDeltaHyperbolic Γ P.normedGroup.toPseudoMetricSpace δ)
    (hμ : Tendsto μ ω atTop) (ht : Tame G T)
    (hp : ∀ t : T, ∃ b : Germ (ω : Filter ℕ) Γ, ∀ g : G,
      LengthLimit P ω μ (b⁻¹ * f g * b) (dist t (g • t)))
    (hc : H.Countable) (he : H ⊆ Elliptic G T) (ha : BasicAction G T) :
    l.Deforms (sublinear P ω μ) H := by
  rcases ha with ⟨t, h⟩ | ⟨L, hL, D, r, hm, hi, hd, hfix⟩ | ⟨hrec, hfg⟩
  · obtain ⟨b, hb⟩ := hp t
    refine l.deforms_fixed (c := b⁻¹) (fun g => ?_) H
    obtain ⟨x, hx, hd⟩ := hb g
    rw [h g, dist_self] at hd
    rw [inv_inv]; exact ⟨x, hx, hd⟩
  · obtain ⟨b, hb⟩ := hp (r 0)
    obtain ⟨N, M, hctrl⟩ := ht.2.2
    have := hm.finite_commutatorSet hi hctrl
    refine l.deforms_on_line D hP hμ hd b (fun x => ?_) hc fun A hA => ?_
    · simpa [hm x 0, hi.dist_eq, Real.dist_eq] using hb x
    · obtain ⟨t, ht⟩ := hfix A (he hA)
      exact ⟨t, hm.fixes hi ht⟩
  · refine l.deforms_of_no_carrier ?_ ?_
    · obtain ⟨F, Q, hF, hQ, hfg, q, hq, p, D, y, S, I, J, hI, hJ, a, w, hπ, hD,
        hpres, hy, hS, hdisp, hw, hconj, ha⟩ := hrec.mono he
      exact shrinks_of_recurrent_mod_kernel hμ f hp q p hπ hD hpres y hy hS hdisp a w hw hconj hc ha
    · intro A ha z hz
      obtain ⟨L, hL, hn⟩ := hl A z hz
      obtain ⟨x, hx⟩ := he ha
      exact hn (hfg L ⟨x, hL.trans hx⟩)

omit [IsIsometricSMul G T] [MetricSpace T] in
private theorem reduce_tree {X : Type v} [MulAction G X] [Countable X]
    (l : Labels f Z) (hP : @IsDeltaHyperbolic Γ P.normedGroup.toPseudoMetricSpace δ)
    (hμ : Tendsto μ ω atTop) (hc : H.Countable) (he : H ⊆ Elliptic G T)
    (A : SimpleGraph X) (ht : A.IsTree)
    (hact : ∀ g : G, ∀ x y, A.Adj x y → A.Adj (g • x) (g • y))
    (hni : ∀ g : G, ∀ x y, A.Adj x y → g • x = y → g • y ≠ x)
    (hfix : H ⊆ Elliptic G X) (hedge : edgeStabilizers G A ⊆ Elliptic G T)
    (h : ∀ x : X, ∀ M : Set (Subgroup (stabilizer G x)), M.Countable →
      M ⊆ Elliptic (stabilizer G x) T → (l.restrict (stabilizer G x)).Deforms (sublinear P ω μ) M) :
    l.Deforms (sublinear P ω μ) H := by
  obtain ⟨M, hM, hm, hmt, hmx, hconj, hem⟩ := mark_edges A hc hfix he hedge
  suffices hh : l.Deforms (sublinear P ω μ) M by
    obtain ⟨ψ, v, hv, hψ⟩ := hh
    exact ⟨ψ, v, hv, fun _ ha => hψ _ (hm ha)⟩
  refine l.deforms_tree hP hμ ht hact hni hconj (fun _ h => hmx h)
    (fun x y hxy => hem ⟨x, y, hxy, rfl⟩) fun x => h x _ ?_ ?_
  · refine (hM.image (fun B => B.subgroupOf (stabilizer G x))).mono ?_
    rintro _ ⟨B, hB, -, rfl⟩
    exact ⟨B, hB, rfl⟩
  · rintro _ ⟨B, hb, -, rfl⟩; exact elliptic_subgroupOf (hmt hb) _

private theorem of_skeleton (hl : l.Thick)
    (hP : @IsDeltaHyperbolic Γ P.normedGroup.toPseudoMetricSpace δ)
    (hμ : Tendsto μ ω atTop) (ht : Tame G T)
    (hp : ∀ t : T, ∃ b : Germ (ω : Filter ℕ) Γ, ∀ g : G,
      LengthLimit P ω μ (b⁻¹ * f g * b) (dist t (g • t)))
    (hc : H.Countable) (he : H ⊆ Elliptic G T) (hs : Skeleton G T) :
    l.Deforms (sublinear P ω μ) H := by
  obtain ⟨X, hx, ha, A, hA, hact, hni, hedge, hfix, hb⟩ := hs
  refine l.reduce_tree hP hμ hc he A hA hact hni (he.trans hfix) hedge fun x M hM he' => ?_
  have : IsIsometricSMul (stabilizer G x) T :=
    ⟨fun g => Isometry.of_dist_eq fun a b => dist_smul (g : G) a b⟩
  exact basic (hl.restrict _) hP hμ (ht.subgroup _) (fun t => by
    obtain ⟨b, hh⟩ := hp t
    exact ⟨b, fun g => hh g⟩) hM he' (hb x)

-- A two-level decomposition gives a deformation respecting thick labels.
theorem of_decomposed (hl : l.Thick) (hP : @IsDeltaHyperbolic Γ P.normedGroup.toPseudoMetricSpace δ)
    (hμ : Tendsto μ ω atTop) (ht : Tame G T)
    (hp : ∀ t : T, ∃ b : Germ (ω : Filter ℕ) Γ, ∀ g : G,
      LengthLimit P ω μ (b⁻¹ * f g * b) (dist t (g • t)))
    (hs : Decomposed G T H) : l.Deforms (sublinear P ω μ) H := by
  obtain ⟨hc, he, X, hX, A, ⟨hx, hA, hact, hni, hedge⟩, hfix, hb⟩ := hs
  refine l.reduce_tree hP hμ hc he A hA hact hni hfix
    (fun E hE => by have := hedge E hE; exact ht.fixed_finite) fun x M hM he' => ?_
  have : IsIsometricSMul (stabilizer G x) T :=
    ⟨fun g => Isometry.of_dist_eq fun a b => dist_smul (g : G) a b⟩
  exact of_skeleton (hl.restrict _) hP hμ (ht.subgroup _) (fun t => by
    obtain ⟨b, hh⟩ := hp t
    exact ⟨b, fun g => hh g⟩) hM he' (hb x)

end MathlibExt.GroupTheory.Shortening.Internal.Labels
