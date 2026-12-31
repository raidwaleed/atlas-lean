/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.Internal.HyperbolicEquations.FiniteIndexTransport
public import MathlibExt.GroupTheory.Internal.HyperbolicEquations.GuardedLink

/-!
# Centralizers preserving the centralizers of infinite-order entries
-/

@[expose] public section

open Group.Generators (CentralBounds)

open Set Filter

namespace MathlibExt.GroupTheory.Shortening.Internal

variable {G J : Type*} [Group G] {B : ℕ} {ω : Ultrafilter ℕ}

-- The entries of a tuple and all elements commuting with an entry of infinite order.
def guardedSet (f : J → G) : Set G :=
  range f ∪ {x | ∃ i, ¬ IsOfFinOrder (f i) ∧ Commute x (f i)}

-- Centralizer imposing the guard conditions for a tuple.
def guardedCentralizer (f : J → G) : Subgroup G := Subgroup.centralizer (guardedSet f)

-- Characterize membership in the guarded centralizer.
theorem mem_guardedCentralizer {f : J → G} {g : G} : g ∈ guardedCentralizer f ↔
    (∀ i, Commute g (f i)) ∧ ∀ i, ¬ IsOfFinOrder (f i) → Guard (f i) g := by
  rw [guardedCentralizer, Subgroup.mem_centralizer_iff]
  constructor
  · intro h
    exact ⟨fun i => (h _ (Or.inl (mem_range_self i))).symm,
      fun i hi x hx => (h x (Or.inr ⟨i, hi, hx⟩)).symm⟩
  · rintro ⟨h, hg⟩ x (⟨i, rfl⟩ | ⟨i, hi, hx⟩)
    · exact (h i).symm.eq
    · exact (hg i hi x hx).symm.eq

-- Bound the number of classes determined by the centralizer conditions.
theorem _root_.Group.Generators.CentralBounds.colours (h : CentralBounds G B) (a : G) :
    ∃ c : G → Fin (B * B.factorial + 1), ∀ x y, Commute x a → Commute y a →
      c x = c y → ¬ IsOfFinOrder a → Guard a (x⁻¹ * y) := by
  classical
  by_cases ha : IsOfFinOrder a
  · exact ⟨fun _ => 0, fun _ _ _ _ _ hn => (hn ha).elim⟩
  let L := Subgroup.centralizer ({a} : Set G)
  let Q := L ⧸ Subgroup.center L
  obtain ⟨hf, hc⟩ := encard_le_coe_iff_finite_ncard_le.mp (h.central_index ha)
  have : Finite Q := finite_univ_iff.mp hf
  let _ := Fintype.ofFinite Q
  have hle : Fintype.card Q ≤ Fintype.card (Fin (B * B.factorial + 1)) := by
    rw [Fintype.card_fin, ← Nat.card_eq_fintype_card, ← ncard_univ]
    exact hc.trans (Nat.le_succ _)
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hle
  let q := QuotientGroup.mk' (Subgroup.center L)
  refine ⟨fun x => if hx : x ∈ L then e (q ⟨x, hx⟩) else 0, ?_⟩
  intro x y hx hy he _ z hz
  have hx' : x ∈ L := Subgroup.mem_centralizer_singleton_iff.mpr hx
  have hy' : y ∈ L := Subgroup.mem_centralizer_singleton_iff.mpr hy
  simp only [dite_eq_left hx', dite_eq_left hy'] at he
  have hc' := Subgroup.mem_center_iff.mp (QuotientGroup.eq.mp (e.injective he))
    ⟨z, Subgroup.mem_centralizer_singleton_iff.mpr hz⟩
  exact congrArg (fun x : L => (x : G)) hc'.symm

-- The guarded centralizer satisfies a uniform narrowness bound.
theorem _root_.Group.Generators.CentralBounds.narrow [Finite J]
    (h : CentralBounds G B) (f : J → G) :
    Narrow f (guardedCentralizer f) (Nat.card (J → Fin (B * B.factorial + 1))) := by
  choose c hc using fun j => h.colours (f j)
  refine ⟨fun x hx => (mem_guardedCentralizer.mp hx).1, fun a ha => ?_⟩
  obtain ⟨i, k, hik, he⟩ := Group.Generators.collision rfl (fun i j => c j (a i))
  refine ⟨i, k, hik, mem_guardedCentralizer.mpr ⟨?_, ?_⟩⟩
  · exact fun j => (ha i j).inv_left.mul_left (ha k j)
  · exact fun j => hc j _ _ (ha i j) (ha k j) (congrFun he j)

-- Under the centralizer bounds, infinite order in the limit forces infinite order almost
-- everywhere.
theorem _root_.Group.Generators.CentralBounds.eventually_infinite
    (h : CentralBounds G B) {a : ℕ → G}
    (ha : ¬ IsOfFinOrder (Germ.ofFun a : Germ (ω : Filter ℕ) G)) :
    ∀ᶠ k in ω, ¬ IsOfFinOrder (a k) := by
  apply Ultrafilter.eventually_not.mpr
  intro hf
  refine ha (isOfFinOrder_iff_pow_eq_one.mpr ⟨B.factorial, Nat.factorial_pos B, ?_⟩)
  have hh : ∀ᶠ k in ω, (a k) ^ B.factorial = 1 := by
    filter_upwards [hf] with k hk
    have hfin := finite_zpowers.mpr hk
    have hle := (encard_le_coe_iff_finite_ncard_le.mp (h.small _ (Set.finite_coe_iff.mp hfin))).2
    change Nat.card (Subgroup.zpowers (a k)) ≤ B at hle
    rw [Nat.card_zpowers] at hle
    obtain ⟨m, hm⟩ := Nat.dvd_factorial hk.orderOf_pos hle
    rw [hm, pow_mul, pow_orderOf_eq_one, one_pow]
  exact Germ.coe_eq.mpr hh

end MathlibExt.GroupTheory.Shortening.Internal
