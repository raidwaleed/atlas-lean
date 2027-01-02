/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Order.Zorn
public import MathlibExt.GroupTheory.Internal.HyperbolicEquations.StableKernel
public import MathlibExt.Topology.MetricSpace.Internal.HyperbolicEquations.RealTree

/-!
# Maximal obstructions to finite determination of equations

The target group need not be hyperbolic for the reduction to shortest homomorphisms.
-/

@[expose] public section

open Group (stableKernel mem_stableKernel)
open Group.Generators (minDisp)

open Filter Set

namespace MathlibExt.GroupTheory.Shortening.Internal

open StableKernel.Internal

variable {G Γ : Type*} [Group G] [Group Γ]

-- A subgroup is an obstruction for `Γ` if every finite subset vanishes under some homomorphism
-- into `Γ` that does not kill the whole subgroup.
def Bad (Γ : Type*) [Group Γ] (K : Subgroup G) : Prop :=
  ∀ D : Set G, D.Finite → D ⊆ K → ∃ f : G →* Γ, D ⊆ f.ker ∧ ¬ K ≤ f.ker

-- Any sequence not factoring through its limit has a bad stable kernel.
theorem bad_of_not_factors {ω : Ultrafilter ℕ} {φ : ℕ → G →* Γ}
    (h : ¬ FactorsThroughLimit ω φ) : Bad Γ (stableKernel ω φ) := by
  intro D hD hDK
  have hd : ∀ᶠ k in ω, ∀ x ∈ D, φ k x = 1 :=
    hD.eventually_all.2 fun _ hx => mem_stableKernel.1 (hDK hx)
  obtain ⟨k, hk, hk'⟩ := (hd.and (Ultrafilter.eventually_not.2 h)).exists
  exact ⟨φ k, fun x hx => hk x hx, hk'⟩

-- Suppose `K` is a maximal obstruction and each of its elements vanishes under almost every
-- term of a sequence, but almost no term kills all of `K`. The stable kernel equals `K`.
theorem stableKernel_eq_of_maximal {K : Subgroup G} (hm : Maximal (Bad Γ) K)
    {ω : Ultrafilter ℕ} {φ : ℕ → G →* Γ} (hle : K ≤ stableKernel ω φ)
    (hbad : ∀ᶠ k in ω, ¬ K ≤ (φ k).ker) : stableKernel ω φ = K := by
  refine le_antisymm (hm.2 (bad_of_not_factors ?_) hle) hle
  intro hf
  obtain ⟨k, hk, hk'⟩ := (hbad.and hf).exists
  exact hk (hle.trans hk')

-- For a countable source and a bad subgroup `K` there is a sequence killing any prescribed
-- finite subset of `K` at every index and every given element of `K` eventually, but never all of
-- `K` at once.
theorem Bad.exists_sequence [Countable G] {K : Subgroup G} (h : Bad Γ K) {F : Set G}
    (hF : F.Finite) (hFK : F ⊆ K) :
    ∃ φ : ℕ → G →* Γ, (∀ k, F ⊆ (φ k).ker) ∧ (∀ k, ¬ K ≤ (φ k).ker) ∧
      ∀ x ∈ K, ∀ᶠ k in atTop, φ k x = 1 := by
  obtain ⟨e, he⟩ := exists_surjective_nat K
  let D (n : ℕ) := (fun i => (e i : G)) '' Set.Iic n
  choose φ hφ hn using fun n => h (F ∪ D n) (hF.union ((Set.finite_Iic n).image _))
    (Set.union_subset hFK (by rintro _ ⟨i, -, rfl⟩; exact (e i).2))
  refine ⟨φ, fun k _ hx => hφ k (Or.inl hx), hn, fun x hx => ?_⟩
  obtain ⟨i, hi⟩ := he ⟨x, hx⟩
  filter_upwards [eventually_ge_atTop i] with k hk
  exact hφ k (Or.inr ⟨i, hk, congrArg Subtype.val hi⟩)

-- A presentation of a subgroup by finitely many relations and relations within a family of
-- subgroups. There is no finiteness assumption on the family.
structure Frame (K : Subgroup G) where
  -- Additional relations.
  rels : Set G
  -- Only finitely many additional relations are needed.
  finite : rels.Finite
  -- Each additional relation is in `K`.
  sub : rels ⊆ K
  -- The subgroups supplying the remaining relations.
  pieces : Set (Subgroup G)
  -- The combined relations normally generate at least `K`.
  spans : K ≤ Subgroup.normalClosure (rels ∪ ⋃ A ∈ pieces, ((K ⊓ A : Subgroup G) : Set G))

namespace Frame

variable {K : Subgroup G} (B : Frame K)

-- A homomorphism respects the additional relations and has the same kernel as `f` on each
-- piece of the frame, restricted to the relations in `K`.
def Matches (f g : G →* Γ) : Prop :=
  B.rels ⊆ g.ker ∧ ∀ A ∈ B.pieces, ∀ x ∈ K, x ∈ A → (f x = 1 ↔ g x = 1)

-- If `f` kills the additional relations and `g` matches `f`, then `f` kills `K` if and only
-- if `g` kills `K`.
theorem matches_iff {f g : G →* Γ} (hf : B.rels ⊆ f.ker) (hg : B.Matches f g) :
    K ≤ f.ker ↔ K ≤ g.ker := by
  have h : ∀ f : G →* Γ, B.rels ⊆ f.ker → (K ≤ f.ker ↔
      ∀ A ∈ B.pieces, ∀ x ∈ K, x ∈ A → f x = 1) := by
    intro u hu
    refine ⟨fun h _ _ _ hx _ => h hx, fun h => B.spans.trans
      (Subgroup.normalClosure_le_normal (Set.union_subset hu ?_))⟩
    intro x hx
    obtain ⟨A, hA, hKA⟩ := Set.mem_iUnion₂.mp hx
    exact h A hA x hKA.1 hKA.2
  rw [h f hf, h g hg.1]
  exact ⟨fun H A hA x hx hAx => (hg.2 A hA x hx hAx).mp (H A hA x hx hAx),
    fun H A hA x hx hAx => (hg.2 A hA x hx hAx).mpr (H A hA x hx hAx)⟩

-- If almost every term of `ψ` matches the corresponding term of `φ` and `φ` kills `K` element
-- by element in the limit, then so does `ψ`.
theorem le_stableKernel {ω : Ultrafilter ℕ} {φ ψ : ℕ → G →* Γ}
    (hφ : K ≤ stableKernel ω φ) (hψ : ∀ᶠ k in ω, B.Matches (φ k) (ψ k)) :
    K ≤ stableKernel ω ψ := by
  refine B.spans.trans (Subgroup.normalClosure_le_normal ?_)
  rintro x (hx | hx)
  · exact mem_stableKernel.2 (hψ.mono fun _ hk => hk.1 hx)
  · obtain ⟨A, hA, hKA⟩ := Set.mem_iUnion₂.mp hx
    filter_upwards [hψ, mem_stableKernel.1 (hφ hKA.1)] with k hk hk'
    exact (hk.2 A hA x hKA.1 hKA.2).mp hk'

-- If `f` kills the additional relations, a homomorphism matching `f` can be chosen to have
-- least cost among all its own matches, for any natural-number cost.
private theorem exists_minimizer (cost : (G →* Γ) → ℕ) {f : G →* Γ} (hf : B.rels ⊆ f.ker) :
    ∃ g : G →* Γ, B.Matches f g ∧ ∀ u : G →* Γ, B.Matches g u → cost g ≤ cost u := by
  classical
  have h : ∃ n : ℕ, ∃ g : G →* Γ, B.Matches f g ∧ cost g = n :=
    ⟨cost f, f, ⟨hf, fun _ _ _ _ _ => Iff.rfl⟩, rfl⟩
  obtain ⟨g, hg, he⟩ := Nat.find_spec h
  refine ⟨g, hg, fun u hu => he.trans_le (Nat.find_min' h ⟨u, ⟨hu.1, ?_⟩, rfl⟩)⟩
  exact fun A hA x hx hAx => (hg.2 A hA x hx hAx).trans (hu.2 A hA x hx hAx)

variable {ι κ : Type*} (P : Group.Generators Γ ι) (s : κ → G)

-- At a maximal obstruction in a countable source, any frame admits a divergent sequence with
-- that stable kernel, avoiding factorisation at every term and almost always of least displacement
-- among matching homomorphisms. Both generating families are finite.
theorem exists_short [Finite ι] [Finite κ] [Countable G] (hs : Subgroup.closure (range s) = ⊤)
    (hm : Maximal (Bad Γ) K) :
    ∃ (ω : Ultrafilter ℕ) (φ : ℕ → G →* Γ), stableKernel ω φ = K ∧
      (∀ k, ¬ K ≤ (φ k).ker) ∧
      (∀ R : ℕ, ∀ᶠ k in ω, ∀ c : Γ, ∃ i, R < P.wordLength (c * φ k (s i) * c⁻¹)) ∧
      ∀ᶠ k in ω, ∀ g : G →* Γ, B.Matches (φ k) g → minDisp P s (φ k) ≤ minDisp P s g := by
  obtain ⟨φ, hf, hn, he⟩ := hm.1.exists_sequence B.finite B.sub
  choose ψ hψ hmin using fun k => B.exists_minimizer (minDisp P s) (hf k)
  let ω := hyperfilter ℕ
  have hφ : K ≤ stableKernel ω φ := fun x hx => (he x hx).filter_mono (by
    rw [← Nat.cofinite_eq_atTop]; exact hyperfilter_le_cofinite)
  have hle := B.le_stableKernel hφ (Eventually.of_forall hψ)
  have hbad : ∀ k, ¬ K ≤ (ψ k).ker := fun k h =>
    hn k ((B.matches_iff (hf k) (hψ k)).mpr h)
  have heq := stableKernel_eq_of_maximal hm hle (Eventually.of_forall hbad)
  refine ⟨ω, ψ, heq, hbad, fun R => ?_, Eventually.of_forall hmin⟩
  by_contra hcon
  have hb : ∀ᶠ k in ω, ∃ c : Γ, ∀ i, P.wordLength (c * ψ k (s i) * c⁻¹) ≤ R := by
    have ht := Ultrafilter.eventually_not.2 hcon
    push Not at ht
    exact ht
  obtain ⟨k, hk⟩ := (factorsThroughLimit_of_eventually_conj_mem hs
    (show {g : Γ | P.wordLength g ≤ R}.Finite from
      Set.finite_coe_iff.mp (P.finite_wordLength_le R)) hb).exists
  exact hbad k (hle.trans hk)

end Frame

-- A sequence of homomorphisms from a quotient factors through its limit if the sequence pulled
-- back along a surjection does.
theorem factorsThroughLimit_of_comp {F : Type*} [Group F] {ω : Ultrafilter ℕ}
    {φ : ℕ → G →* Γ} {π : F →* G} (hπ : Function.Surjective π)
    (h : FactorsThroughLimit ω (fun k => (φ k).comp π)) : FactorsThroughLimit ω φ := by
  filter_upwards [h] with k hk
  intro x hx
  obtain ⟨y, rfl⟩ := hπ x
  exact hk (show y ∈ stableKernel ω (fun j => (φ j).comp π) from hx)

end MathlibExt.GroupTheory.Shortening.Internal
