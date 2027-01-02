/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.Internal.HyperbolicEquations.CoherentShrink

/-!
# Local shortening for supported links
-/

@[expose] public section

open Group (stableKernel mem_stableKernel)
open Group.Generators (minDisp)

open Set Filter Metric

namespace MathlibExt.GroupTheory.Shortening.Internal

open StableKernel.Internal BestvinaPaulin.Internal Words

variable {F Γ ι κ : Type*} [Group F] [Group Γ] {ω : Ultrafilter ℕ} {P : Group.Generators Γ ι}
  {δ : ℝ} {K : Subgroup F} {H : Set (Subgroup F)}

-- A presentation whose additional links carry the required guards.
def Supported (K : Subgroup F) [K.Normal] (H : Set (Subgroup F)) : Prop :=
  ∃ (D : Linked K H) (a : D.links → F),
    (∀ e : D.links, ∀ p ∈ e.val.pairs, (p.1 : F) * a e * (a e * p.1)⁻¹ ∈ K) ∧
    ∀ e : D.links, ∃ L : Subgroup (F ⧸ K), ¬ L.FG ∧
      L ≤ e.val.source.val.map (QuotientGroup.mk' K) ∧
      L.map (MulAut.conj (QuotientGroup.mk' K (Words.read H e.val.connector))).toMonoidHom ≤
        e.val.target.val.map (QuotientGroup.mk' K) ∧
      QuotientGroup.mk' K (a e) ∈ L ∧ ¬ IsOfFinOrder (QuotientGroup.mk' K (a e))

private theorem infinite_in_limit {φ : ℕ → F →* Γ} {a : F}
    (h : ¬ IsOfFinOrder (QuotientGroup.mk' (stableKernel ω φ) a)) :
    ¬ IsOfFinOrder (germHom ω φ a) := by
  intro ha
  obtain ⟨n, hn, he⟩ := isOfFinOrder_iff_pow_eq_one.mp ha
  apply h
  refine isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn, ?_⟩
  rw [← map_pow]
  apply (QuotientGroup.eq_one_iff _).mpr
  rw [← ker_germHom, MonoidHom.mem_ker, map_pow, he]

variable {H : Set (Subgroup (FreeGroup κ))} {K : Subgroup (FreeGroup κ)}
  {φ : ℕ → FreeGroup κ →* Γ} {D : Set (Set (Subgroup (FreeGroup κ)))}

private theorem Supported.shorter [K.Normal] [Finite κ] (hs : Supported K H) (hd : H ∈ D)
    (he : stableKernel ω φ = K)
    (hdiv : ∀ R : ℕ, ∀ᶠ k in ω, ∀ c : Γ, ∃ i, R < P.wordLength (c * φ k (.of i) * c⁻¹))
    (hc : Coherent (sublinear P ω (fun k => minDisp P FreeGroup.of (φ k))) (limitHom ω φ)
      (images (stableKernel ω φ) H)) : LocallyShorter K D P ω φ := by
  subst K
  have : Nonempty κ := by
    obtain ⟨k, hk⟩ := (hdiv 0).exists
    exact ⟨(hk 1).choose⟩
  let q := QuotientGroup.mk' (stableKernel ω φ)
  let S := sublinear P ω (fun k => minDisp P FreeGroup.of (φ k))
  obtain ⟨B, a, ha, hb⟩ := hs
  obtain ⟨u, c, hu, hguard⟩ := hc
  obtain ⟨ψ, hψ⟩ := lifts_free ((S.subtype.comp u).comp q)
  have he (x) : germHom ω ψ x = (u (q x) : Germ (ω : Filter ℕ) Γ) := DFunLike.congr_fun hψ x
  let j (A : H) : images (stableKernel ω φ) H := ⟨A.val.map q, A.val, A.property, rfl⟩
  let b : H → Germ (ω : Filter ℕ) Γ := fun A => c (j A)
  have ht : Words.eval (germHom ω φ) (germHom ω ψ) b = (germHom ω ψ).comp (Words.read H) := by
    refine eval_eq_comp (fun A x hx => ?_)
    rw [he]; exact hu (j A) (q x) (Subgroup.mem_map_of_mem q hx)
  have hlt := eventually_minDisp_lt (P := P) (ψ := ψ) (s := FreeGroup.of) (tendsto_minDisp hdiv)
    (fun i => by rw [he]; exact (u _).property)
  refine ⟨H, hd, B.exists_shortRule a ha ⟨b, ?_, ?_⟩ hlt⟩
  · intro w hw
    have hq : q (Words.read H w) = 1 := (QuotientGroup.eq_one_iff _).mpr (B.sub_rel hw)
    rw [SetLike.mem_coe, MonoidHom.mem_ker, ht, MonoidHom.comp_apply, he, hq, map_one]; rfl
  · intro e
    obtain ⟨L, hl, hA, hB, hm, hi⟩ := hb e
    unfold Link.correction Link.conjugator
    rw [ht, MonoidHom.comp_apply, he]
    exact hguard (j e.val.source) (j e.val.target) (q (Words.read H e.val.connector))
      L hl hA hB (q (a e)) hm (infinite_in_limit hi)

-- A supported presentation shortens under the decomposition hypotheses.
theorem Supported.shorter_of_decomposed [K.Normal] [Finite ι] [Finite κ] (hs : Supported K H)
    (hd : H ∈ D) (hP : @IsDeltaHyperbolic Γ P.normedGroup.toPseudoMetricSpace δ)
    (he : stableKernel ω φ = K)
    (hdiv : ∀ R : ℕ, ∀ᶠ k in ω, ∀ c : Γ, ∃ i, R < P.wordLength (c * φ k (.of i) * c⁻¹))
    {T : Type*} [MetricSpace T] [MulAction (FreeGroup κ ⧸ stableKernel ω φ) T]
    [IsIsometricSMul (FreeGroup κ ⧸ stableKernel ω φ) T] (ht : LimitAction P FreeGroup.of ω φ T)
    (hr : Decomposed (FreeGroup κ ⧸ stableKernel ω φ) T (images (stableKernel ω φ) H)) :
    LocallyShorter K D P ω φ := by
  have : Countable (FreeGroup κ) := countable_of_fg inferInstance
  obtain ⟨r, hre⟩ := ht.reps
  refine hs.shorter hd he hdiv (coherent_of_flags (Labels.of_decomposed (Flag.thick _)
    hP (tendsto_minDisp hdiv) ⟨⟨ht.base.choose⟩, ht.tree, ht.control⟩ ?_ hr))
  intro t
  refine ⟨Germ.ofFun (r t), fun g => ?_⟩
  obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective g
  exact ⟨fun k => (r t k)⁻¹ * φ k a * r t k, rfl, hre t t a⟩

end MathlibExt.GroupTheory.Shortening.Internal
