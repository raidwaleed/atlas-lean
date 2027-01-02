/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Central extensions for groups satisfying `IsMonsterFirstKind`

The counterexample below concerns the predicate `IsMonsterFirstKind` as defined here.
It does not resolve Kourovka Problem 14.104 or its periodic version.
-/

module

public import Mathlib.GroupTheory.OrderOfElement
public import MathlibExt.GroupTheory.MonsterFirstKind
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Basic
import Mathlib.Tactic.Group
import MathlibExt.GroupTheory.MonsterTorsionFreeCentralExtensionKourovka14Problem104.Generation

namespace MathlibExt.GroupTheory.PrefixPerm

private theorem infinite_group : Infinite groupV := by
  have move (n : ℕ) : ∃ a : groupV, a.val 2 = Nat.bit true (2 ^ n) := by
    have value (m : ℕ) : put (List.replicate m false) 1 = 2 ^ m := by
      induction m with
      | zero => rfl
      | succ m ih => simp [List.replicate_succ, put, ih, pow_succ']
    obtain ⟨a, ha, tr⟩ := chart_trade (put_inj _) (put_inj _) (table_put _) (table_put _)
      (other_bit Bool.false_ne_true [] (List.replicate n false))
    exact ⟨⟨a, ha⟩, (tr.left 1).trans (congrArg (Nat.bit true) (value n))⟩
  choose f hf using move
  apply Infinite.of_injective f
  intro n m h
  have he := hf n
  rw [h, hf m] at he
  exact Nat.pow_right_injective (a := 2) le_rfl (bit_eq.mp he.symm).2

private theorem big_order {G : Type} [Group G] (a : G) :
    orderOf a ∉ ({1, 2} : Set ℕ) ↔ a * a ≠ 1 := by
  rw [← sq, ne_eq, ← orderOf_dvd_iff_pow_eq_one, Nat.dvd_prime Nat.prime_two]
  rfl

private theorem exists_big : ∃ a : groupV, orderOf a ∉ ({1, 2} : Set ℕ) := by
  obtain ⟨s, row, _⟩ := partition 2 []
  obtain ⟨p, hp, step, _⟩ := row.cycle
  refine ⟨⟨p, hp⟩, (big_order _).mpr ?_⟩
  intro h
  have e : p (p (s 0 0)) = s 0 0 := Equiv.Perm.ext_iff.mp (congrArg Subtype.val h) _
  rw [step 0 (by decide), step 1 (by decide)] at e
  exact Set.disjoint_range_iff.mp (row.dis 2 le_rfl 0 (by decide) (by decide)) 0 0 e

private theorem generate_inside (a : groupV) (h : a * a ≠ 1) :
    ∃ b : groupV, Subgroup.closure {a, b * a * b⁻¹} = ⊤ := by
  obtain ⟨b, hb, g⟩ := generates a.property (fun he ↦ h (Subtype.ext he))
  let t : groupV := ⟨b, hb⟩
  let L := Subgroup.closure ({a, t * a * t⁻¹} : Set groupV)
  have aL : a ∈ L := Subgroup.subset_closure (by simp)
  have bL : t * a * t⁻¹ ∈ L := Subgroup.subset_closure (by simp)
  have incl := g (L.map groupV.subtype) (Subgroup.map_subtype_le L)
    (Subgroup.mem_map_of_mem _ aL) (Subgroup.mem_map_of_mem _ bL)
  refine ⟨t, L.eq_top_iff'.mpr ?_⟩
  intro x
  obtain ⟨z, hz, he⟩ := Subgroup.mem_map.mp (incl x.property)
  exact (Subtype.ext he : z = x) ▸ hz

private theorem outside_subgroup {G : Type} [Group G] {a b : G}
    (gen : Subgroup.closure {a, b * a * b⁻¹} = ⊤) (H : Subgroup G) (proper : H ≠ ⊤) :
    ∃ g ∉ H, Subgroup.closure {a, g⁻¹ * a * g} = ⊤ := by
  by_cases hb : b⁻¹ ∈ H
  · have ha : a ∉ H := by
      intro ha
      have le : Subgroup.closure {a, b * a * b⁻¹} ≤ H := by
        rw [Subgroup.closure_le, Set.insert_subset_iff, Set.singleton_subset_iff]
        exact ⟨ha, H.mul_mem (H.mul_mem (H.inv_mem_iff.mp hb) ha) hb⟩
      exact proper (top_unique (gen ▸ le))
    refine ⟨a * b⁻¹, fun h ↦ ha ((H.mul_mem_cancel_right hb).mp h), ?_⟩
    rw [show (a * b⁻¹)⁻¹ * a * (a * b⁻¹) = b * a * b⁻¹ by group]
    exact gen
  exact ⟨b⁻¹, hb, by rw [inv_inv, gen]⟩

private theorem monster :
    MonsterTorsionFreeCentralExtensionKourovka14Problem104Wanted.IsMonsterFirstKind groupV := by
  refine ⟨infinite_group, exists_big, ?_⟩
  intro a ha H proper
  obtain ⟨b, gen⟩ := generate_inside a ((big_order _).mp ha)
  exact outside_subgroup gen H proper

private theorem klein : ∃ x y : groupV, x ≠ 1 ∧ y ≠ 1 ∧ x * y ≠ 1 ∧
    x ^ 2 = 1 ∧ y ^ 2 = 1 ∧ Commute x y := by
  obtain ⟨s, row, _⟩ := partition 3 []
  have pair (i j : ℕ) (hi : i ≤ 3) (hj : j ≤ 3) (ne : i ≠ j) :
      ∃ x : groupV, Trades (s i) (s j) x.val ∧ x ≠ 1 ∧ x ^ 2 = 1 := by
    obtain ⟨x, hx, tr⟩ := chart_trade (s i).injective (s j).injective
      (row.table _ hi) (row.table _ hj) (row.dis _ hi _ hj ne)
    refine ⟨⟨x, hx⟩, tr, ?_, by rw [sq]; exact Subtype.ext (Equiv.Perm.ext tr.invol)⟩
    intro e
    exact row.miss hi hj ne 0 ⟨0, (tr.left 0).symm.trans
      (Equiv.Perm.ext_iff.mp (congrArg Subtype.val e) _)⟩
  obtain ⟨x, hx, nx, sx⟩ := pair 0 1 (by decide) (by decide) (by decide)
  obtain ⟨y, hy, ny, sy⟩ := pair 2 3 (by decide) le_rfl (by decide)
  have fix (i : ℕ) (hi : i ≤ 1) (t : ℕ) : y.val (s i t) = s i t :=
    hy.off _ (row.miss (by omega) (by decide) (by omega) t)
      (row.miss (by omega) le_rfl (by omega) t)
  have d : x.val.Disjoint y.val := by
    intro z
    by_cases h : z ∈ Set.range (s 0) ∪ Set.range (s 1)
    · rcases h with ⟨t, rfl⟩ | ⟨t, rfl⟩
      · exact .inr (fix 0 (by decide) t)
      exact .inr (fix 1 le_rfl t)
    exact .inl (hx.off z (fun k ↦ h (.inl k)) (fun k ↦ h (.inr k)))
  refine ⟨x, y, nx, ny, ?_, sx, sy, Subtype.ext d.commute.eq⟩
  intro e
  have he : x.val (y.val (s 0 0)) = s 0 0 := Equiv.Perm.ext_iff.mp (congrArg Subtype.val e) _
  rw [fix 0 (by decide), hx.left] at he
  exact row.miss (i := 1) (j := 0) (by decide) (by decide) (by decide) 0 ⟨0, he.symm⟩

variable {E : Type} [Group E] {C : Subgroup E} {π : E →* groupV}

private theorem no_square (tf : ∀ x : E, x ≠ 1 → ¬ IsOfFinOrder x) {x : E}
    (hx : x ^ 2 = 1) : x = 1 := by
  by_contra h
  exact tf x h (isOfFinOrder_iff_pow_eq_one.mpr ⟨2, by decide, hx⟩)

private theorem lift_commute (tf : ∀ x : E, x ≠ 1 → ¬ IsOfFinOrder x)
    (central : C ≤ Subgroup.center E) (ker : ∀ z, π z = 1 ↔ z ∈ C)
    {x y : E} (hy : π y ^ 2 = 1) (hc : Commute (π x) (π y)) : Commute x y := by
  let k := x * y * x⁻¹ * y⁻¹
  have hk : k ∈ C := (ker k).mp (by simp only [k, map_mul, map_inv, hc.mul_inv_cancel,
    mul_inv_cancel])
  have kc : Commute k y := (Subgroup.mem_center_iff.mp (central hk) y).symm
  have yc : Commute x (y ^ 2) :=
    Subgroup.mem_center_iff.mp (central ((ker _).mp (by rw [map_pow, hy]))) x
  have ksq : k ^ 2 = 1 := by
    apply mul_right_cancel (b := y ^ 2)
    rw [← kc.mul_pow, one_mul, show k * y = x * y * x⁻¹ by simp [k],
      show (x * y * x⁻¹) ^ 2 = x * y ^ 2 * x⁻¹ by simp [sq, mul_assoc], yc.mul_inv_cancel]
  have he := no_square tf ksq
  unfold k at he
  exact mul_inv_eq_iff_eq_mul.mp (mul_inv_eq_one.mp he)

private theorem odd_square (tf : ∀ x : E, x ≠ 1 → ¬ IsOfFinOrder x)
    (central : C ≤ Subgroup.center E) (ker : ∀ z, π z = 1 ↔ z ∈ C)
    (z : C) {x : E} (hx : π x ≠ 1) {r : ℤ} (hr : (z : E) ^ r = x ^ 2) : r % 2 = 1 := by
  by_contra hn
  let t := r / 2
  have he : r = t + t := by unfold t; omega
  have hz : (z : E) ^ t ∈ C := C.zpow_mem z.property _
  have hc : Commute x ((z : E) ^ t) := Subgroup.mem_center_iff.mp (central hz) x
  have hsq : (x * ((z : E) ^ t)⁻¹) ^ 2 = 1 := by
    rw [hc.inv_right.mul_pow, inv_pow, ← hr, he, zpow_add, sq, mul_inv_cancel]
  exact hx ((mul_inv_eq_one.mp (no_square tf hsq)) ▸ (ker _).mpr hz)

private theorem obstruction (tf : ∀ x : E, x ≠ 1 → ¬ IsOfFinOrder x)
    (central : C ≤ Subgroup.center E) (cyclic : IsCyclic C)
    (surj : Function.Surjective π) (ker : ∀ z, π z = 1 ↔ z ∈ C) : False := by
  obtain ⟨u, v, nu, nv, nuv, su, sv, comm⟩ := klein
  obtain ⟨x, rfl⟩ := surj u
  obtain ⟨y, rfl⟩ := surj v
  have hc := lift_commute tf central ker sv comm
  obtain ⟨z, gen⟩ := cyclic.exists_zpow_surjective
  have lift (w : E) (hw : π w ^ 2 = 1) : ∃ r : ℤ, (z : E) ^ r = w ^ 2 := by
    obtain ⟨r, hr⟩ := gen ⟨w ^ 2, (ker _).mp (by rw [map_pow, hw])⟩
    exact ⟨r, congrArg Subtype.val hr⟩
  obtain ⟨r, hr⟩ := lift x su
  obtain ⟨s, hs⟩ := lift y sv
  have a := odd_square tf central ker z nu hr
  have b := odd_square tf central ker z nv hs
  have c := odd_square tf central ker z (x := x * y) (r := r + s)
    (by rw [map_mul]; exact nuv) (by rw [zpow_add, hr, hs, hc.mul_pow])
  omega

end MathlibExt.GroupTheory.PrefixPerm

@[expose] public section

namespace MathlibExt.GroupTheory.MonsterTorsionFreeCentralExtensionKourovka14Problem104Wanted

/-!
Source: E. I. Khukhro and V. D. Mazurov (eds.), Unsolved Problems in Group Theory: The Kourovka
Notebook, 21st issue, arXiv:1401.0300v49 (2026), Archive of Solved Problems, Problem 14.104 (V. P.
Shunkov). UnsolvedMath record UM-00701088 (`KOU-14.104`), dataset ulamai/UnsolvedMath v1.8.0,
CC BY 4.0.

`IsMonsterFirstKind` does not require periodicity. Its order condition includes elements of
infinite order, since Mathlib assigns them `orderOf a = 0`.
-/

/-- **The central extension assertion without a periodicity hypothesis.**
The assertion is that every group $M$ satisfying `IsMonsterFirstKind` is isomorphic to
$E / C$ for some torsion-free group $E$ and some cyclic subgroup $C$ of its center.

Here `IsMonsterFirstKind` requires $M$ to be infinite and to contain an element $a$ whose
order is neither one nor two. For every such $a$ and every proper subgroup $H$ of $M$,
some $g \notin H$ must make $a$ and $g^{-1}ag$ generate $M$. Elements of infinite order
count because `orderOf` returns zero for them. No periodicity is assumed. -/
def monsterHasTorsionFreeCyclicCentralExtension : Prop :=
  ∀ (M : Type) [Group M], IsMonsterFirstKind M →
    ∃ (E : Type) (_ : Group E) (C : Subgroup E), (∀ x : E, x ≠ 1 → ¬ IsOfFinOrder x) ∧
      C ≤ Subgroup.center E ∧ IsCyclic C ∧ ∃ _ : C.Normal, Nonempty (E ⧸ C ≃* M)

/--
**A counterexample to the central extension assertion without periodicity.**
Some group $M$ satisfying `IsMonsterFirstKind` is not isomorphic to $E / C$ for any
torsion-free group $E$ and cyclic subgroup $C$ of its center.

Here `IsMonsterFirstKind` requires $M$ to be infinite and to contain an element $a$ whose
order is neither one nor two. For every such $a$ and every proper subgroup $H$ of $M$,
some $g \notin H$ must make $a$ and $g^{-1}ag$ generate $M$. Elements of infinite order
count because `orderOf` returns zero for them. No periodicity is assumed.

The group of binary prefix permutations used here contains elements of infinite order.
This counterexample concerns only `IsMonsterFirstKind` as defined here. It does not
resolve Kourovka Problem 14.104 or its periodic version.

Source claims:
The Kourovka Archive records a negative answer by A. I. Sozutov: if a torsion-free group $E$
has a central cyclic subgroup $C$ with $E / C \cong M$, then every finite subgroup of $M$ is
cyclic, and some monsters of the first kind have non-cyclic finite subgroups.

Source: E. I. Khukhro and V. D. Mazurov
(eds.), Unsolved Problems in Group Theory: The Kourovka Notebook, 21st issue, arXiv:1401.0300v49
(2026), Archive of Solved Problems, Problem 14.104 (V. P. Shunkov); resolution: A. I. Sozutov,
letter of 20 November 2001, Kourovka Archive, Problem 14.104: such an extension forces every finite
subgroup of the monster to be cyclic, ruling out this extension for some monsters.
-/
public theorem monsterHasTorsionFreeCyclicCentralExtension_refuted :
    ¬ monsterHasTorsionFreeCyclicCentralExtension := by
  intro h
  obtain ⟨E, inst, C, tf, central, cyclic, normal, ⟨e⟩⟩ :=
    h PrefixPerm.groupV PrefixPerm.monster
  let π := e.toMonoidHom.comp (QuotientGroup.mk' C)
  apply PrefixPerm.obstruction tf central cyclic (π := π)
    (e.surjective.comp (QuotientGroup.mk'_surjective C))
  intro z
  change e (QuotientGroup.mk' C z) = 1 ↔ _
  rw [← map_one e, e.injective.eq_iff]
  exact QuotientGroup.eq_one_iff z

end MathlibExt.GroupTheory.MonsterTorsionFreeCentralExtensionKourovka14Problem104Wanted
