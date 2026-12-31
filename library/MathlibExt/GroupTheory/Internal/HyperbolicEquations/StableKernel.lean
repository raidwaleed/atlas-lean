/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Group.Subgroup.Ker
public import Mathlib.Basic.Countable.Basic
public import Mathlib.Data.Set.Finite.List
public import Mathlib.Geometry.Group.WordMetric
public import Mathlib.GroupTheory.Finiteness
public import Mathlib.GroupTheory.Schreier
public import Mathlib.Order.Filter.Cofinite
public import Mathlib.Order.Filter.Ultrafilter.Basic
public import MathlibExt.GroupTheory.GroupGrowthGenerators
public import MathlibExt.GroupTheory.HyperbolicGroup.LimitTree

/-!
# Stable kernels of sequences of homomorphisms

For a sequence of group homomorphisms `φ k : G →* H` and an ultrafilter `ω` on `ℕ`, the stable
kernel is the normal subgroup of the `g ∈ G` with `φ k g = 1` for `ω`-almost every `k`. The
sequence factors through its limit along `ω` when `ω`-almost every `φ k` vanishes on the stable
kernel.

## Main definitions

* `MathlibExt.GroupTheory.StableKernel.Internal.FactorsThroughLimit ω φ`: `ω`-almost every `φ k`
  vanishes on the stable kernel.

## Main results

* `exists_finite_subset_of_forall_seq`: if, along every ultrafilter, almost every term of every
  sequence satisfies what almost every term satisfies, then every system has a finite subsystem
  with the same solutions.
* `factorsThroughLimit_of_eventually_conj_mem`: a sequence that, up to conjugation, maps a finite
  generating family into a fixed finite set factors through its limit.
-/

@[expose] public section

open Group (stableKernel mem_stableKernel)

open Filter Set
open scoped commutatorElement

namespace MathlibExt.GroupTheory.StableKernel.Internal

variable {G H : Type*} [Group G] [Group H]

-- **Factoring through the limit.** A sequence of homomorphisms `φ k : G →* H` factors through
-- its limit along an ultrafilter `ω` on `ℕ` if, for `ω`-almost every `k`, `φ k` kills every element
-- of the stable kernel.
def FactorsThroughLimit (ω : Ultrafilter ℕ) (φ : ℕ → G →* H) : Prop :=
  ∀ᶠ k in ω, stableKernel ω φ ≤ (φ k).ker

-- **Eventually conjugate to one homomorphism.** If, for `ω`-almost every `k`, conjugating
-- `φ k` by `c k` gives one fixed homomorphism `ψ`, then the sequence `φ` factors through its limit
-- along `ω`.
private theorem factorsThroughLimit_of_eventually_conj_eq {ω : Ultrafilter ℕ} {φ : ℕ → G →* H}
    {ψ : G →* H} {c : ℕ → H} (h : ∀ᶠ k in ω, ∀ g, c k * φ k g * (c k)⁻¹ = ψ g) :
    FactorsThroughLimit ω φ := by
  filter_upwards [h] with k hk
  intro g hg
  obtain ⟨j, hj, hjg⟩ := (h.and (mem_stableKernel.1 hg)).exists
  have hψ : ψ g = 1 := by rw [← hj g, hjg, mul_one, mul_inv_cancel]
  have hkg := hk g
  rw [hψ] at hkg
  rw [MonoidHom.mem_ker]
  have h2 : φ k g = (c k)⁻¹ * (c k * φ k g * (c k)⁻¹) * c k := by group
  rw [h2, hkg, mul_one, inv_mul_cancel]

-- **Finitely many values up to conjugation.** Let `s : κ → G` be a finite family generating
-- `G` and let `B ⊆ H` be finite. If, for `ω`-almost every `k`, some conjugate of `φ k` maps every
-- `s i` into `B`, then the sequence `φ` factors through its limit along `ω`.
theorem factorsThroughLimit_of_eventually_conj_mem {κ : Type*} [Finite κ] {s : κ → G}
    (hs : Subgroup.closure (range s) = ⊤) {B : Set H} (hB : B.Finite) {ω : Ultrafilter ℕ}
    {φ : ℕ → G →* H} (h : ∀ᶠ k in ω, ∃ c : H, ∀ i, c * φ k (s i) * c⁻¹ ∈ B) :
    FactorsThroughLimit ω φ := by
  have hc' : ∀ k, ∃ c : H, (∃ c : H, ∀ i, c * φ k (s i) * c⁻¹ ∈ B) →
      ∀ i, c * φ k (s i) * c⁻¹ ∈ B := fun k => by
    by_cases hk : ∃ c : H, ∀ i, c * φ k (s i) * c⁻¹ ∈ B
    · exact ⟨hk.choose, fun _ => hk.choose_spec⟩
    · exact ⟨1, fun h' => absurd h' hk⟩
  choose c hc' using hc'
  have hc : ∀ᶠ k in ω, ∀ i, c k * φ k (s i) * (c k)⁻¹ ∈ B := h.mono fun k hk => hc' k hk
  let ψ : ℕ → G →* H := fun k => (MulAut.conj (c k)).toMonoidHom.comp (φ k)
  have hψ : ∀ k g, ψ k g = c k * φ k g * (c k)⁻¹ := fun k g => by
    simp [ψ, MulAut.conj_apply]
  have hfin : (Set.pi univ fun _ : κ => B).Finite := Set.Finite.pi fun _ => hB
  have hev : ∀ᶠ k in ω, ∃ v ∈ Set.pi univ (fun _ : κ => B), ∀ i, ψ k (s i) = v i := by
    filter_upwards [hc] with k hk
    exact ⟨fun i => ψ k (s i), fun i _ => by change ψ k (s i) ∈ B; rw [hψ]; exact hk i,
      fun i => rfl⟩
  obtain ⟨v, -, hv⟩ := (Ultrafilter.eventually_exists_mem_iff hfin).1 hev
  obtain ⟨k₀, hk₀⟩ := hv.exists
  refine factorsThroughLimit_of_eventually_conj_eq (ψ := ψ k₀) (c := c) ?_
  filter_upwards [hv] with k hk g
  have hkk : ψ k = ψ k₀ :=
    MonoidHom.eq_of_eqOn_dense hs (by rintro _ ⟨i, rfl⟩; rw [hk i, hk₀ i])
  rw [← hkk, hψ]

-- **Finite subsystems from sequences.** Let `sat : X → E → Prop` and, for `S ⊆ E`, call
-- solutions of `S` the `x` with `sat x w` for every `w ∈ S`. Suppose that for every sequence `x` in
-- `X` and every ultrafilter `ω` on `ℕ`, for `ω`-almost every `k`, the point `x k` satisfies every
-- `w` that `ω`-almost every `x j` satisfies. Then every `S ⊆ E` has a finite subset with the same
-- solutions.
theorem exists_finite_subset_of_forall_seq {X E : Type*} (sat : X → E → Prop)
    (h : ∀ (x : ℕ → X) (ω : Ultrafilter ℕ),
      ∀ᶠ k in ω, ∀ w, (∀ᶠ j in ω, sat (x j) w) → sat (x k) w)
    (S : Set E) :
    ∃ S₀ ⊆ S, S₀.Finite ∧ {x | ∀ w ∈ S₀, sat x w} = {x | ∀ w ∈ S, sat x w} := by
  classical
  by_contra hS
  push Not at hS
  have key : ∀ T : {T : Finset E // (T : Set E) ⊆ S},
      ∃ x : X, ∃ w : E, (∀ v ∈ T.1, sat x v) ∧ w ∈ S ∧ ¬ sat x w := by
    rintro ⟨T, hT⟩
    by_contra hcon
    push Not at hcon
    refine hS T hT T.finite_toSet ?_
    ext x
    simp only [mem_ofPred_eq, Finset.mem_coe]
    exact ⟨fun hx w hw => hcon x w hx hw, fun hx w hw => hx w (hT hw)⟩
  choose xf wf hxT hwS hwnot using key
  let succT : {T : Finset E // (T : Set E) ⊆ S} → {T : Finset E // (T : Set E) ⊆ S} :=
    fun T => ⟨insert (wf T) T.1, by
      rw [Finset.coe_insert]; exact Set.insert_subset (hwS T) T.2⟩
  let T : ℕ → {T : Finset E // (T : Set E) ⊆ S} := fun k =>
    Nat.rec ⟨∅, by simp⟩ (fun _ Tk => succT Tk) k
  have hTs : ∀ k, T (k + 1) = succT (T k) := fun k => rfl
  have hmono : ∀ j k, j < k → wf (T j) ∈ (T k).1 := by
    intro j k hjk
    induction k with
    | zero => omega
    | succ k ih =>
      rw [hTs]
      rcases Nat.lt_succ_iff_lt_or_eq.1 hjk with h' | h'
      · exact Finset.mem_insert_of_mem (ih h')
      · subst h'; exact Finset.mem_insert_self _ _
  let x : ℕ → X := fun k => xf (T k)
  have hsat : ∀ j k, j < k → sat (x k) (wf (T j)) := fun j k hjk =>
    hxT (T k) _ (hmono j k hjk)
  obtain ⟨k, hk⟩ := (h x (hyperfilter ℕ)).exists
  apply hwnot (T k)
  apply hk
  have hgt : ∀ᶠ j in (hyperfilter ℕ : Filter ℕ), k < j := by
    refine Eventually.filter_mono hyperfilter_le_cofinite ?_
    rw [Nat.cofinite_eq_atTop]
    exact eventually_gt_atTop k
  filter_upwards [hgt] with j hj
  exact hsat k j hj

-- **Restrictions to subgroups.** The stable kernel of the restrictions of `φ` to a subgroup
-- `K` consists of the elements of `K` in the stable kernel of `φ`.
theorem mem_stableKernel_comp_subtype {ω : Ultrafilter ℕ} {φ : ℕ → G →* H} {K : Subgroup G}
    {x : K} : x ∈ stableKernel ω (fun k => (φ k).comp K.subtype) ↔
      (x : G) ∈ stableKernel ω φ :=
  Iff.rfl

-- **Finitely many elements modulo a normal subgroup.** Let `S` be a subgroup and `K` a normal
-- subgroup of `G`. If among any `N + 1` elements of `S` two agree modulo `K`, then the image of `S`
-- in `G ⧸ K` is finite.
theorem finite_map_of_forall (K : Subgroup G) [K.Normal] (S : Subgroup G) (N : ℕ)
    (h : ∀ g : Fin (N + 1) → G, (∀ j, g j ∈ S) → ∃ i j, i ≠ j ∧ (g i)⁻¹ * g j ∈ K) :
    Finite (S.map (QuotientGroup.mk' K)) := by
  set Q := S.map (QuotientGroup.mk' K)
  suffices hfin : (Q : Set (G ⧸ K)).Finite from hfin.to_subtype
  by_contra hinf
  obtain ⟨t, ht, hcard⟩ := Set.Infinite.exists_subset_card_eq hinf (N + 1)
  let e : Fin (N + 1) ≃ t := (t.equivFinOfCardEq hcard).symm
  have hlift : ∀ j, ∃ g ∈ S, QuotientGroup.mk' K g = ((e j : t) : G ⧸ K) := fun j =>
    Subgroup.mem_map.1 (ht (Finset.mem_coe.2 (e j).2))
  choose g hgS hg using hlift
  obtain ⟨i, j, hij, hK⟩ := h g hgS
  apply hij
  apply e.injective
  apply Subtype.ext
  rw [← hg i, ← hg j, QuotientGroup.mk'_apply, QuotientGroup.mk'_apply]
  exact QuotientGroup.eq.2 hK

-- **Finitely generated groups are countable.**
theorem countable_of_fg (h : Group.FG G) : Countable G := by
  obtain ⟨_, ⟨P⟩⟩ := Group.fg_iff_nonempty_finite_generators.mp h
  exact P.wordProd_surjective.countable

end MathlibExt.GroupTheory.StableKernel.Internal
