/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.Internal.HyperbolicEquations.CriticalKernel
public import MathlibExt.GroupTheory.Internal.HyperbolicEquations.LineLimitAction

/-!
# Excluding bounded and line actions for large kernels
-/

@[expose] public section

open Group (stableKernel mem_stableKernel)

open Filter Set Metric Metric.TreeAction.Internal
open scoped commutatorElement

namespace MathlibExt.GroupTheory.Shortening.Internal

open StableKernel.Internal BestvinaPaulin.Internal

variable {G Γ : Type*} [Group G] [Group Γ]

-- Finite generation passes from a finite-index subgroup to the whole group.
theorem fg_of_finiteIndex (A : Subgroup G) [A.FiniteIndex] [Group.FG A] : Group.FG G := by
  obtain ⟨S, hS, hf⟩ := (Subgroup.fg_iff A).mp ((Group.fg_iff_subgroup_fg A).mp inferInstance)
  let r : (G ⧸ A) → G := Quotient.out
  refine Group.fg_iff.mpr ⟨S ∪ range r, ?_, hf.union (Set.finite_range _)⟩
  rw [Subgroup.closure_union, hS, eq_top_iff]
  intro g _
  let x := r (QuotientGroup.mk (s := A) g)
  have hx : x⁻¹ * g ∈ A := QuotientGroup.eq.mp (Quotient.out_eq (QuotientGroup.mk (s := A) g))
  have hr : x ∈ Subgroup.closure (range r) := Subgroup.subset_closure (mem_range_self _)
  have h₁ : Subgroup.closure (range r) ≤ A ⊔ Subgroup.closure (range r) := le_sup_right
  have h₂ : A ≤ A ⊔ Subgroup.closure (range r) := le_sup_left
  simpa only [mul_inv_cancel_left] using (A ⊔ Subgroup.closure (range r)).mul_mem (h₁ hr) (h₂ hx)

-- Transfer finite generation of subgroups across finite index.
theorem all_fg_of_finiteIndex (B : Subgroup G) [B.FiniteIndex]
    (h : ∀ A : Subgroup B, A.FG) (A : Subgroup G) : A.FG := by
  let D := B.comap A.subtype
  let ι : D →* B := (A.subtype.comp D.subtype).codRestrict B (fun x => x.2)
  have hi : Function.Injective ι := by
    intro x y he
    exact Subtype.ext (Subtype.ext (congrArg (fun z : B => (z : G)) he))
  have : Group.FG ι.range := (Group.fg_iff_subgroup_fg _).mpr (h _)
  let e := (MonoidHom.ofInjective hi).symm
  have : Group.FG D := Group.fg_of_surjective (f := e.toMonoidHom) e.surjective
  have : D.FiniteIndex := inferInstanceAs (B.comap A.subtype).FiniteIndex
  exact (Group.fg_iff_subgroup_fg _).mp (fg_of_finiteIndex D)

open scoped IsMulCommutative in
private theorem all_fg_of_finite_commutatorSet [Group.FG G] [Finite (commutatorSet G)]
    (A : Subgroup G) : A.FG :=
  all_fg_of_finiteIndex (Subgroup.center G) fg_subgroup_of_comm A

-- Every abelian subgroup of the group is finitely generated.
def SmallAbelian (Γ : Type*) [Group Γ] : Prop :=
  ∀ A : Subgroup Γ, (∀ x ∈ A, ∀ y ∈ A, Commute x y) → A.FG

-- If every abelian subgroup of the target is finitely generated, the kernel of a homomorphism is
-- not large.
theorem not_large_of_ker (hΓ : SmallAbelian Γ) (f : G →* Γ) : ¬ Large f.ker := by
  rintro ⟨A, hab, hh⟩
  have hfg : (A.map f).FG := by
    apply hΓ
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    have h := MonoidHom.mem_ker.mp (hab x hx y hy)
    rw [map_commutatorElement, commutatorElement_eq_one_iff_mul_comm] at h
    exact h
  obtain ⟨D, hD, hf⟩ := (Subgroup.fg_iff _).mp hfg
  have hle : D ⊆ f '' A := by
    change D ⊆ A.map f
    rw [← hD]; exact Subgroup.subset_closure
  obtain ⟨S, hs, hsf, he⟩ := hf.exists_subset_finite_image_eq hle
  refine hh ⟨S, hsf, hs, fun x hx => ?_⟩
  have hm : f x ∈ (Subgroup.closure S).map f := by
    rw [MonoidHom.map_closure, he, hD]; exact Subgroup.mem_map_of_mem f hx
  obtain ⟨y, hy, hxy⟩ := hm
  exact ⟨y, hy, by rw [MonoidHom.mem_ker, map_mul, map_inv, hxy, inv_mul_cancel]⟩

-- For a finitely generated source, if a `LimitAction` of the stable quotient preserves an
-- isometrically embedded line, its stable kernel is not `Large`.
theorem not_large_of_line [Group.FG G] {ι κ : Type*} {P : Group.Generators Γ ι} {s : κ → G}
    {ω : Ultrafilter ℕ} {φ : ℕ → G →* Γ} {T : Type*} [MetricSpace T]
    [MulAction (G ⧸ stableKernel ω φ) T] [IsIsometricSMul (G ⧸ stableKernel ω φ) T]
    (h : LimitAction P s ω φ T) {l : ℝ → T} (hl : Isometry l)
    (hinv : ∀ g : G ⧸ stableKernel ω φ, ∀ t : ℝ, g • l t ∈ range l) :
    ¬ Large (stableKernel ω φ) := by
  obtain ⟨N, M, hc⟩ := h.control
  have := hc.finite_commutatorSet_translators hl
  have := finiteIndex_translators hl hinv
  rintro ⟨A, ha⟩
  exact ((largeOn_iff_map _ A).mp ha).2
    (all_fg_of_finiteIndex (translators _ l) all_fg_of_finite_commutatorSet _)

-- A sequence with large stable kernel necessarily diverges modulo conjugacy for any finite
-- source and target markings if every abelian subgroup of the target is finitely generated.
theorem divergent_of_large {ι κ : Type*} [Finite ι] [Finite κ] (P : Group.Generators Γ ι)
    (hΓ : SmallAbelian Γ) {s : κ → G} (hs : Subgroup.closure (range s) = ⊤)
    {ω : Ultrafilter ℕ} {φ : ℕ → G →* Γ} (h : Large (stableKernel ω φ)) :
    ∀ R : ℕ, ∀ᶠ k in ω, ∀ c : Γ, ∃ i, R < P.wordLength (c * φ k (s i) * c⁻¹) := by
  classical
  intro R
  by_contra hcon
  have hb : ∀ᶠ k in ω, ∃ c : Γ, ∀ i, P.wordLength (c * φ k (s i) * c⁻¹) ≤ R := by
    have ht := Ultrafilter.eventually_not.mpr hcon
    push Not at ht
    exact ht
  let B := {x : Γ | P.wordLength x ≤ R}
  have hf : (Set.pi univ fun _ : κ => B).Finite := Set.Finite.pi fun _ =>
    Set.finite_coe_iff.mp (P.finite_wordLength_le R)
  have ha : ∀ᶠ k in ω, ∃ v ∈ Set.pi univ (fun _ : κ => B),
      ∃ c : Γ, ∀ i, c * φ k (s i) * c⁻¹ = v i := by
    filter_upwards [hb] with k hk
    obtain ⟨c, hc⟩ := hk
    exact ⟨_, fun i _ => hc i, c, fun i => rfl⟩
  obtain ⟨v, -, hv⟩ := (Ultrafilter.eventually_exists_mem_iff hf).mp ha
  obtain ⟨k, c, hk⟩ := hv.exists
  have he : ∀ᶠ j in ω, (φ j).ker = (φ k).ker := by
    filter_upwards [hv] with j hj
    obtain ⟨d, hd⟩ := hj
    have hh : (MulAut.conj d).toMonoidHom.comp (φ j) = (MulAut.conj c).toMonoidHom.comp (φ k) := by
      refine MonoidHom.eq_of_eqOn_dense hs ?_
      rintro _ ⟨i, rfl⟩; exact (hd i).trans (hk i).symm
    have hker (a : Γ) (f : G →* Γ) : ((MulAut.conj a).toMonoidHom.comp f).ker = f.ker := by
      ext x
      rw [MonoidHom.mem_ker, MonoidHom.mem_ker, MonoidHom.comp_apply]
      exact (MulAut.conj a).map_eq_one_iff
    rw [← hker d (φ j), hh, hker]
  have hK : stableKernel ω φ = (φ k).ker := by
    ext x
    constructor
    · intro hx
      obtain ⟨j, hj, hj'⟩ := (he.and (mem_stableKernel.mp hx)).exists
      rw [← hj]; exact hj'
    · intro hx
      exact mem_stableKernel.mpr (he.mono fun j hj => MonoidHom.mem_ker.mp (hj.symm ▸ hx))
  exact not_large_of_ker hΓ (φ k) (hK ▸ h)

end MathlibExt.GroupTheory.Shortening.Internal
