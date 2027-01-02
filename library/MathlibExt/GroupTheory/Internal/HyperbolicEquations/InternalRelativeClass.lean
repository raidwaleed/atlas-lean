/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.Internal.HyperbolicEquations.RelativePresentation

/-!
# Internal classes defined by presentations with conjugacy relations
-/

@[expose] public section

open Group (stableKernel mem_stableKernel)

open Filter Set Metric

namespace MathlibExt.GroupTheory.Shortening.Internal

open Words StableKernel.Internal

variable {G Γ U : Type*} [Group G] [Group Γ] [Group U] {H : Set (Subgroup G)}
  {K : Subgroup G} {ω : Ultrafilter ℕ} {ι : Type*} {P : Group.Generators Γ ι} {δ : ℝ}

-- A presentation of `G` modulo `K` using the marked subgroups. The relations consist of the
-- base and marked group tables, finitely many words and finitely many (possibly infinite) families
-- of conjugacy relations between the marked groups.
structure Linked (K : Subgroup G) (H : Set (Subgroup G)) where
  -- The finitely many additional relations.
  rel : Set (Words H)
  -- The finitely many families of conjugacy relations.
  links : Set (Link H)
  finite_rel : rel.Finite
  finite_links : links.Finite
  presents : K.comap (Words.read H) = Subgroup.normalClosure (tables K H ∪ rel ∪
    ⋃ e ∈ links, e.rel '' e.pairs)

-- Express the relative condition using conjugators on marked subgroups.
theorem relative_iff {f g : G →* U} : Relative K H f g ↔
    ∃ c : H → U, K.comap (Words.read H) ≤ (Words.eval f g c).ker := by
  constructor
  · intro h
    choose c hc using fun A : H => h.2 A A.2
    refine ⟨c, ?_⟩
    rw [eval_eq_comp hc]
    exact fun _ hw => h.1 hw
  · rintro ⟨c, hc⟩
    constructor
    · intro x hx
      have ht : base H x ∈ K.comap (Words.read H) := by rw [Subgroup.mem_comap, read_base]; exact hx
      exact (eval_base f g c x).symm.trans (MonoidHom.mem_ker.mp (hc ht))
    · intro A hA
      refine ⟨c ⟨A, hA⟩, fun x hx => ?_⟩
      let y := letter (⟨A, hA⟩ : H) ⟨x, hx⟩
      have hy : Words.read H y = x := read_letter _ _
      have ht : base H x * y⁻¹ ∈ K.comap (Words.read H) := by
        rw [Subgroup.mem_comap, map_mul, map_inv, read_base, hy, mul_inv_cancel]
        exact K.one_mem
      have he := MonoidHom.mem_ker.mp (hc ht)
      rw [map_mul, map_inv, mul_inv_eq_one, eval_base] at he
      exact he.trans (eval_letter f g c _ _)

namespace Linked

variable (D : Linked K H)

-- The additional relators vanish after reading in the quotient.
theorem sub_rel : D.rel ⊆ K.comap (Words.read H) := by
  rw [D.presents]
  exact fun _ hx => Subgroup.subset_normalClosure (Or.inl (Or.inr hx))

-- The equations of a selected link hold after reading in the quotient.
theorem sub_links (e : Link H) (he : e ∈ D.links) : e.rel '' e.pairs ⊆ K.comap (Words.read H) := by
  rw [D.presents]
  exact fun _ hx => Subgroup.subset_normalClosure (Or.inr (mem_iUnion₂.mpr ⟨e, he, hx⟩))

include D in
private theorem finite_equations [Finite ι]
    (hP : @IsDeltaHyperbolic Γ P.normedGroup.toPseudoMetricSpace δ)
    (f : G →* Germ (ω : Filter ℕ) Γ) (hf : K ≤ f.ker) :
    ∃ E : Set (Words H), E.Finite ∧ ∀ g : G →* Germ (ω : Filter ℕ) Γ,
      Relative K H f g ↔ ∃ c : H → Germ (ω : Filter ℕ) Γ, E ⊆ (Words.eval f g c).ker := by
  classical
  obtain ⟨c, hc⟩ := relative_iff.mp (Relative.refl (H := H) hf)
  have : Finite D.links := D.finite_links.to_subtype
  choose E hE hsub he using fun e : D.links => e.val.finite_test hP f (g := f) (c := c)
    (fun p hp => hc (D.sub_links _ e.2 ⟨p, hp, rfl⟩))
  refine ⟨D.rel ∪ ⋃ i, E i, D.finite_rel.union (Set.finite_iUnion hE), fun g => ?_⟩
  rw [relative_iff]
  constructor
  · rintro ⟨b, hb⟩
    refine ⟨b, Set.union_subset (fun x hx => hb (D.sub_rel hx)) ?_⟩
    intro x hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    exact hb (D.sub_links _ i.2 (hsub i hi))
  · rintro ⟨b, hb⟩
    refine ⟨b, ?_⟩
    rw [D.presents]
    refine Subgroup.normalClosure_le_normal (Set.union_subset (Set.union_subset (tables_le hf g b)
      (fun _ hx => hb (Or.inl hx))) ?_)
    intro x hx
    obtain ⟨e, he', hxe⟩ := mem_iUnion₂.mp hx
    exact he ⟨e, he'⟩ g b (fun y hy => hb (Or.inr (mem_iUnion.mpr ⟨⟨e, he'⟩, hy⟩))) hxe

end Linked

-- Evaluation in the ultrapower agrees with evaluation at each coordinate.
theorem eval_germs (φ ψ : ℕ → G →* Γ) (c : ℕ → H → Γ) :
    Words.eval (germHom ω φ) (germHom ω ψ) (fun A => Germ.ofFun (fun k => c k A)) =
      germHom ω (fun k => Words.eval (φ k) (ψ k) (c k)) := by
  apply FreeGroup.ext_hom
  rintro (x | ⟨A, x⟩)
  · change Words.eval _ _ _ (base H x) = _
    rw [eval_base]
    exact Germ.coe_eq.mpr (Eventually.of_forall fun k => (eval_base _ _ _ _).symm)
  · change Words.eval _ _ _ (letter A x) = _
    rw [eval_letter]
    exact Germ.coe_eq.mpr (Eventually.of_forall fun k => (eval_letter _ _ _ _ _).symm)

-- A finite list of equations holds in germs exactly when it holds eventually.
theorem eval_finite_iff {φ ψ : ℕ → G →* Γ} {E : Set (Words H)} (hE : E.Finite) :
    (∃ c : H → Germ (ω : Filter ℕ) Γ,
      E ⊆ (Words.eval (germHom ω φ) (germHom ω ψ) c).ker) ↔
      ∀ᶠ k in ω, ∃ c : H → Γ, E ⊆ (Words.eval (φ k) (ψ k) c).ker := by
  classical
  constructor
  · rintro ⟨c, hc⟩
    choose a ha using fun i => show ∃ a : ℕ → Γ, Germ.ofFun a = c i from
      Germ.inductionOn (c i) fun a => ⟨a, rfl⟩
    let b k i := a i k
    have he : c = fun i => Germ.ofFun (fun k => b k i) := funext fun i => (ha i).symm
    rw [he, eval_germs, ker_germHom] at hc
    have h : ∀ᶠ k in ω, ∀ x ∈ E, Words.eval (φ k) (ψ k) (b k) x = 1 :=
      hE.eventually_all.mpr fun x hx => hc hx
    exact h.mono fun k hk => ⟨b k, fun x hx => hk x hx⟩
  · intro h
    let good (k : ℕ) (c : H → Γ) := E ⊆ (Words.eval (φ k) (ψ k) c).ker
    let c (k : ℕ) := if hg : ∃ v, good k v then hg.choose else fun _ => 1
    have hc : ∀ᶠ k in ω, good k (c k) := by
      filter_upwards [h] with k hk
      have hg : ∃ v, good k v := hk
      rw [show c k = hg.choose from dite_eq_left hg]
      exact hg.choose_spec
    refine ⟨fun i => Germ.ofFun (fun k => c k i), ?_⟩
    rw [eval_germs, ker_germHom]
    exact fun _ hx => mem_stableKernel.mpr (hc.mono fun k hk => hk hx)

-- Any presentation by group tables, finitely many words and finitely many families of
-- conjugacy relations defines an internal relative class for every sequence to a group with a
-- hyperbolic word metric on a finite generating family, provided the stable kernel contains `K`.
theorem Linked.internalClass (D : Linked K H) [Finite ι]
    (hP : @IsDeltaHyperbolic Γ P.normedGroup.toPseudoMetricSpace δ)
    {φ : ℕ → G →* Γ} (hf : K ≤ stableKernel ω φ) : InternalClass K H ω (germHom ω φ) := by
  obtain ⟨E, hE, h⟩ := D.finite_equations hP (germHom ω φ) (by rwa [ker_germHom])
  exact ⟨fun k => {g | ∃ c : H → Γ, E ⊆ (Words.eval (φ k) g c).ker},
    fun ψ => (h (germHom ω ψ)).trans (eval_finite_iff hE)⟩

end MathlibExt.GroupTheory.Shortening.Internal
