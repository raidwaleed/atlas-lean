/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GroupTheory.Kourovka13Problem12.CutDirections
import Mathlib.Order.Filter.Cofinite

/-!
# Two invariant complementary sides and finite-index cyclic subgroups
-/

@[expose] public section

namespace MathlibExt.GroupTheory.Kourovka13Problem12Wanted.Internal

open Filter EndAlg Subgroup

universe u

variable {G : Type u} [Group G]

/- The action preserves the unordered pair of a side and its complement. -/
def Paired (a : EndAlg G) : Prop := ∀ g : G, g • a = a ∨ g • a = aᶜ

/- Pair invariance is independent of orientation. -/
theorem Paired.compl {a : EndAlg G} (h : Paired a) : Paired aᶜ := by
  intro g
  rw [EndAlg.smul_compl]
  exact (h g).imp (congrArg Compl.compl) (congrArg Compl.compl)

omit [Group G] in
private theorem pick {A : Set G} (ha : A.Infinite) {P : G → Prop}
    (hp : ∀ᶠ x in cofinite, P x) : ∃ x ∈ A, P x := by
  by_contra! hn
  exact ha ((show {x | ¬ P x}.Finite from hp).subset hn)

private theorem almost_pair {A : Set G} (hA : AlmostInvariant A) (ha : A.Infinite)
    (a : EndAlg G) (h : ∀ᶠ g : G in cofinite, g ∈ A → g • a = a ∨ g • a = aᶜ) : Paired a := by
  intro k
  let P (g : G) := g ∈ A → g • a = a ∨ g • a = aᶜ
  have hk : ∀ᶠ g : G in cofinite, P g ∧ P (g * k) ∧ (g ∈ A → g * k ∈ A) := by
    have ht : ∀ᶠ g : G in cofinite, P (g * k) :=
      (show {g | ¬ P g}.Finite from h).preimage (mul_left_injective k).injOn
    have hm : ∀ᶠ g : G in cofinite, g ∈ A → g * k ∈ A := by
      change {g : G | ¬ (g ∈ A → g * k ∈ A)}.Finite
      simpa only [not_imp] using hA k
    exact h.and (ht.and hm)
  obtain ⟨g, hg, h₁, h₂, h₃⟩ := pick ha hk
  have e := h₂ (h₃ hg)
  rw [mul_smul] at e
  rcases h₁ hg with h₁ | h₁ <;> rcases e with e | e
  · exact Or.inl (MulAction.injective g (e.trans h₁.symm))
  · exact Or.inr (MulAction.injective g (by simp only [e, EndAlg.smul_compl, h₁]))
  · exact Or.inr (MulAction.injective g (by simp only [e, EndAlg.smul_compl, h₁, compl_compl]))
  · exact Or.inl (MulAction.injective g (e.trans h₁.symm))

/- In a finitely generated group, if a nontrivial side has no proper nonzero subside, its unordered
pair is invariant. -/
theorem paired_of_thin [Group.FG G] {a : EndAlg G} (ha : a ≠ ⊥) (ha' : a ≠ ⊤)
    (h : ¬ ∃ b, b ≠ ⊥ ∧ b < a) : Paired a := by
  obtain ⟨A, hA, rfl⟩ := exists_rep a
  apply almost_pair hA (mt mk_eq_bot.mpr ha) (mk A hA)
  filter_upwards [hA.eventual_side (mk A hA)] with g hg hmem
  rcases hg hmem with hle | hle
  · exact Or.inl (hle.eq_or_lt.resolve_right fun hl => h ⟨_, mt smul_eq_bot.mp ha, hl⟩)
  · have he := hle.eq_or_lt.resolve_right fun hl =>
      h ⟨_, mt smul_eq_bot.mp (mt compl_eq_bot.mp ha'), hl⟩
    rw [EndAlg.smul_compl] at he
    exact Or.inr (by simpa only [compl_compl] using congrArg Compl.compl he)

/- In a finitely generated group, let `A` be almost invariant with infinite complement. All but
finitely many `g` in `A` which preserve the class of `A` carry `A` into itself, and their inverses
are not in `A`. -/
private theorem AlmostInvariant.eventual_shift [Group.FG G] {A : Set G} (hA : AlmostInvariant A)
    (ha : mk A hA ≠ ⊤) : ∀ᶠ g : G in cofinite, g • mk A hA = mk A hA → g ∈ A →
      g⁻¹ ∉ A ∧ ∀ x ∈ A, g * x ∈ A := by
  filter_upwards [hA.eventual_subset hA, hA.compl.eventual_subset hA] with g h k he hg
  have hn : g⁻¹ ∉ A := by
    intro hgi
    have hl : g • (mk A hA)ᶜ ≤ mk A hA := by
      rw [compl_mk, smul_mk, EndAlg.mk_le_mk]
      apply Set.finite_empty.subset
      rintro x ⟨hx, hn⟩
      exact (hn (by simpa using k hg (not_not.mpr hgi) (g⁻¹ * x) hx)).elim
    rw [EndAlg.smul_compl, he] at hl
    exact ha ((sup_eq_left.mpr hl).symm.trans sup_compl_eq_top)
  exact ⟨hn, h hg hn⟩

private theorem preserving_choice {A : Set G} (hA : AlmostInvariant A) (ha : A.Infinite)
    (hpair : Paired (mk A hA)) {P : G → Prop} (hp : ∀ᶠ g in cofinite, P g) :
    ∃ g ∈ A, g • mk A hA = mk A hA ∧ P g := by
  by_cases h : ∀ g : G, g • mk A hA = mk A hA
  · obtain ⟨g, hg, hpg⟩ := pick ha hp
    exact ⟨g, hg, h g, hpg⟩
  push Not at h
  obtain ⟨k, hk⟩ := h
  have he := (hpair k).resolve_left hk
  have ht : ∀ᶠ g : G in cofinite, P (g * k) :=
    (show {g | ¬ P g}.Finite from hp).preimage (mul_left_injective k).injOn
  have hm : ∀ᶠ g : G in cofinite, g ∈ A → g * k ∈ A := by
    change {g : G | ¬ (g ∈ A → g * k ∈ A)}.Finite
    simpa only [not_imp] using hA k
  obtain ⟨g, hg, h₁, h₂, h₃⟩ := pick ha (hp.and (ht.and hm))
  rcases hpair g with e | e
  · exact ⟨g, hg, e, h₁⟩
  · exact ⟨g * k, h₃ hg, by rw [mul_smul, he, EndAlg.smul_compl, e, compl_compl], h₂⟩

private theorem cyclic_of_shift {A : Set G} (hA : AlmostInvariant A) (h1 : (1 : G) ∈ A)
    {t : G} (hneg : t⁻¹ ∉ A) (hpos : ∀ x ∈ A, t * x ∈ A)
    (hfin : (A \ (fun x => t⁻¹ * x) ⁻¹' A).Finite) : (zpowers t).FiniteIndex := by
  let Y := A \ (fun x => t⁻¹ * x) ⁻¹' A
  have pos (n : ℕ) : t ^ n ∈ A := by
    induction n with
    | zero => simpa using h1
    | succ n ih => rw [pow_succ']; exact hpos _ ih
  have neg (n : ℕ) : (t ^ (n + 1))⁻¹ ∉ A := by
    induction n with
    | zero => simpa using hneg
    | succ n ih =>
      intro h
      have hh := hpos _ h
      rw [pow_succ t (n + 1), mul_inv_rev, mul_inv_cancel_left] at hh
      exact ih hh
  have inj : Function.Injective (fun n : ℕ => t ^ n) := by
    have lt (i j : ℕ) (h : i < j) : t ^ i ≠ t ^ j := by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt h
      intro he
      rw [Nat.add_assoc, pow_add] at he
      have eq : t ^ (k + 1) = 1 := mul_left_cancel (a := t ^ i) (by rw [← he, mul_one])
      exact neg k (by rw [eq, inv_one]; exact h1)
    exact fun i j he => le_antisymm (le_of_not_gt fun h => lt _ _ h he.symm)
      (le_of_not_gt fun h => lt _ _ h he)
  have hit (x : G) : ∃ y ∈ Y, x * y⁻¹ ∈ zpowers t := by
    by_contra! hn
    have step (g : G) (hg : g ∈ zpowers t) : g * x ∈ A ↔ t⁻¹ * (g * x) ∈ A := by
      constructor
      · intro h
        by_contra h'
        exact hn (g * x) ⟨h, h'⟩ (by rw [mul_inv_rev, mul_inv_cancel_left]; exact inv_mem hg)
      · intro h; simpa using hpos _ h
    by_cases hx : x ∈ A
    · have mem (n : ℕ) : (t ^ n)⁻¹ * x ∈ A := by
        induction n with
        | zero => simpa using hx
        | succ n ih =>
          rw [pow_succ, mul_inv_rev, mul_assoc]
          exact (step _ (inv_mem (pow_mem (mem_zpowers t) n))).mp ih
      have inf := Set.infinite_range_of_injective
        (show Function.Injective (fun n : ℕ => (t ^ (n + 1))⁻¹) from
          fun _ _ h => Nat.succ.inj (inj (inv_injective h)))
      apply inf
      apply (hA.compl x).subset
      rintro _ ⟨n, rfl⟩
      exact ⟨neg n, not_not.mpr (mem (n + 1))⟩
    · have out (n : ℕ) : t ^ n * x ∉ A := by
        induction n with
        | zero => simpa using hx
        | succ n ih =>
          intro h
          have hh := (step _ (pow_mem (mem_zpowers t) (n + 1))).mp h
          rw [pow_succ', mul_assoc, inv_mul_cancel_left] at hh
          exact ih hh
      apply Set.infinite_range_of_injective inj
      apply (hA x).subset
      rintro _ ⟨n, rfl⟩
      exact ⟨pos n, out n⟩
  have : Finite Y := hfin.to_subtype
  apply finiteIndex_iff_finite_quotient.mpr
  apply Finite.of_surjective (fun a : Y => (QuotientGroup.mk a.val⁻¹ : G ⧸ zpowers t))
  intro q
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
  obtain ⟨y, hy, he⟩ := hit x⁻¹
  exact ⟨⟨y, hy⟩, (QuotientGroup.eq.mpr he).symm⟩

/- In a finitely generated group, the orientation of a nontrivial invariant pair
containing the identity admits a strict shift generating a finite-index subgroup. -/
theorem Paired.shift [Group.FG G] {A : Set G} {hA : AlmostInvariant A} (hp : Paired (mk A hA))
    (h1 : (1 : G) ∈ A) (ha : mk A hA ≠ ⊥) (ha' : mk A hA ≠ ⊤) :
    ∃ t : G, (zpowers t).FiniteIndex ∧ t • mk A hA = mk A hA ∧
      t⁻¹ ∉ A ∧ ∀ x ∈ A, t * x ∈ A := by
  obtain ⟨t, ht, he, hs⟩ := preserving_choice hA (mt mk_eq_bot.mpr ha) hp (hA.eventual_shift ha')
  obtain ⟨hn, hs⟩ := hs he ht
  refine ⟨t, cyclic_of_shift hA h1 hn hs ?_, he, hn, hs⟩
  rw [smul_mk] at he
  exact (mk_eq_mk.mp he).2

private theorem cyclic_of_pair_origin [Group.FG G] {A : Set G} (hA : AlmostInvariant A)
    (h1 : (1 : G) ∈ A) (ha : mk A hA ≠ ⊥) (ha' : mk A hA ≠ ⊤) (hp : Paired (mk A hA)) :
    ∃ t : G, (zpowers t).FiniteIndex := by
  obtain ⟨t, ht, -⟩ := hp.shift h1 ha ha'
  exact ⟨t, ht⟩

/- A nontrivial side whose unordered pair is invariant gives a finite-index cyclic
subgroup of a finitely generated group. -/
private theorem Paired.virtuallyCyclic [Group.FG G] {a : EndAlg G} (hp : Paired a)
    (ha : a ≠ ⊥) (ha' : a ≠ ⊤) : ∃ t : G, (zpowers t).FiniteIndex := by
  obtain ⟨A, hA, rfl⟩ := exists_rep a
  by_cases h : (1 : G) ∈ A
  · exact cyclic_of_pair_origin hA h ha ha' hp
  · have hb : (mk A hA)ᶜ ≠ ⊥ := mt compl_eq_bot.mp ha'
    have hc : (mk A hA)ᶜ ≠ ⊤ := mt compl_eq_top.mp ha
    exact cyclic_of_pair_origin hA.compl h hb hc hp.compl

/- In a finitely generated group with no finite-index cyclic subgroup, every nontrivial
almost invariant class has finite stabilizer. -/
theorem finite_stabilizer_of_not_vc [Group.FG G] (hn : ∀ t : G, ¬ (zpowers t).FiniteIndex)
    {a : EndAlg G} (ha : a ≠ ⊥) (ha' : a ≠ ⊤) : Finite (MulAction.stabilizer G a) := by
  have sub (b : EndAlg G) (hb : b ≠ ⊥) (hb' : b ≠ ⊤) : ∃ c, c ≠ ⊥ ∧ c < b := by
    by_contra h
    obtain ⟨t, ht⟩ := (paired_of_thin hb hb' h).virtuallyCyclic hb hb'
    exact hn t ht
  exact finite_side_stabilizer (sub _ ha ha')
    (sub _ (mt compl_eq_bot.mp ha') (mt compl_eq_top.mp ha))

end MathlibExt.GroupTheory.Kourovka13Problem12Wanted.Internal
