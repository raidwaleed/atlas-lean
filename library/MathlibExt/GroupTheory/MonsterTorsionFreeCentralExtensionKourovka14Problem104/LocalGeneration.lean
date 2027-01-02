/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.MonsterTorsionFreeCentralExtensionKourovka14Problem104.Tours
public import Mathlib.GroupTheory.Perm.ViaEmbedding
public import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.Tactic.Group

/-!
# Generation within a slot

A commutator with a cycle on five consecutive slots yields the same action on two
neighbors. Commuting products on overlapping pairs isolates their common slot.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.PrefixPerm

local notation "Sym" => Equiv.Perm ℕ
attribute [local instance] commutatorElement
local notation "liftAt" => Equiv.Perm.viaEmbeddingHom

variable {s : ℕ → ℕ ↪ ℕ} {p d w : Sym} {L : Subgroup Sym}

/-- Transport a local action along a permutation carrying the first embedding to
the second pointwise. -/
theorem transport {a : Sym} {f h : ℕ ↪ ℕ} (ha : ∀ x, a (f x) = h x) (u : Sym) :
    a * liftAt f u * a⁻¹ = liftAt h u := by
  rw [mul_inv_eq_iff_eq_mul]
  ext x
  rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, Equiv.Perm.viaEmbeddingHom_apply,
    Equiv.Perm.viaEmbeddingHom_apply]
  by_cases hx : x ∈ Set.range f
  · obtain ⟨y, rfl⟩ := hx
    rw [Equiv.Perm.viaEmbedding_apply, ha, ha, Equiv.Perm.viaEmbedding_apply]
  · have hn : a x ∉ Set.range h := by
      rintro ⟨z, hz⟩
      exact hx ⟨z, a.injective ((ha z).trans hz)⟩
    rw [Equiv.Perm.viaEmbedding_apply_of_notMem _ _ _ hx,
      Equiv.Perm.viaEmbedding_apply_of_notMem _ _ _ hn]

/-- For a forward shift between slots 0 through 1506, powers translate any slot
as long as the translated index is at most 1506. -/
theorem shift_pow (step : ∀ i < 1506, ∀ x, p (s i x) = s (i + 1) x)
    (i n : ℕ) (h : i + n ≤ 1506) (x : ℕ) : (p ^ n) (s i x) = s (i + n) x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ih (by omega), step _ (by omega), Nat.add_assoc]

private theorem lift_comm {f h : ℕ ↪ ℕ} (dis : Disjoint (Set.range f) (Set.range h))
    (u v : Sym) : Commute (liftAt f u) (liftAt h v) := by
  apply Equiv.Perm.Disjoint.commute
  intro x
  by_cases hx : x ∈ Set.range f
  · exact .inr (v.viaEmbedding_apply_of_notMem h x (Set.disjoint_left.mp dis hx))
  · exact .inl (u.viaEmbedding_apply_of_notMem f x hx)

private theorem local_conj {a b v : Sym} {U : Set ℕ}
    (ha : ∀ x ∈ U, a x = b x) (hv : ∀ x ∉ U, v x = x) :
    a * v * a⁻¹ = b * v * b⁻¹ := by
  have dis : (b⁻¹ * a).Disjoint v := by
    intro x
    by_cases hx : x ∈ U
    · exact .inl (by simp [ha x hx])
    · exact .inr (hv x hx)
  calc
    _ = b * ((b⁻¹ * a) * v * (b⁻¹ * a)⁻¹) * b⁻¹ := by group
    _ = _ := by rw [dis.commute.mul_inv_cancel]

private theorem window_pair (hp : p ∈ L) (hd : d ∈ L) (hw : w ∈ L)
    (step : ∀ i < 1506, ∀ x, p (s i x) = s (i + 1) x)
    (off : ∀ x ∉ window (fun i ↦ s i) 1, w x = x) (rot : ∀ x, w (s 1 x) = s 2 x)
    {j : ℕ} (lo : 1 ≤ j) (hi : j + 4 ≤ 1506)
    (u : Sym) (hu : u * u = 1)
    (agree : ∀ x ∈ window (fun i ↦ s i) j, d x = liftAt (s j) u x) :
    liftAt (s j) u * liftAt (s (j + 1)) u ∈ L := by
  let a := p ^ (j - 1)
  have ha := L.pow_mem hp (j - 1)
  let v := a * w * a⁻¹
  have hv : v ∈ L := L.mul_mem (L.mul_mem ha hw) (L.inv_mem ha)
  have move (i : ℕ) (h : i ≤ 5) (x : ℕ) : a (s i x) = s (i + (j - 1)) x :=
    shift_pow step _ _ (by omega) _
  have idle (x : ℕ) (hx : x ∉ window (fun i ↦ s i) j) : v x = x := by
    have hn : a⁻¹ x ∉ window (fun i ↦ s i) 1 := by
      rintro ⟨i, hi₁, hi₂, y, hy⟩
      refine hx ⟨i + (j - 1), by omega, by omega, y, ?_⟩
      change s i y = a⁻¹ x at hy
      change s (i + (j - 1)) y = x
      rw [← move i hi₂, hy]
      simp
    unfold v
    rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, off _ hn]
    simp
  have next (x : ℕ) : v (s j x) = s (j + 1) x := by
    have e : a⁻¹ (s j x) = s 1 x := by
      rw [Equiv.Perm.inv_eq_iff_eq, move 1 (by decide), show 1 + (j - 1) = j by omega]
    simp only [v, Equiv.Perm.mul_apply, e, rot, move 2 (by decide),
      show 2 + (j - 1) = j + 1 by omega]
  have hiu : (liftAt (s j) u)⁻¹ = liftAt (s j) u :=
    inv_eq_of_mul_eq_one_right (by rw [← map_mul, hu, map_one])
  have key := L.mul_mem (L.mul_mem (L.mul_mem hd hv) (L.inv_mem hd)) (L.inv_mem hv)
  rw [local_conj agree idle, hiu, mul_assoc (liftAt (s j) u) v,
    mul_assoc (liftAt (s j) u) (v * _), transport next] at key
  exact key

private theorem unshift (hp : p ∈ L)
    (step : ∀ i < 1506, ∀ x, p (s i x) = s (i + 1) x)
    (j : ℕ) (hi : j < 1506) (u : Sym) :
    liftAt (s j) u * liftAt (s (j + 1)) u ∈ L ↔ liftAt (s 0) u * liftAt (s 1) u ∈ L := by
  have e (i : ℕ) (h : i ≤ 1) (x : ℕ) : (p ^ j) (s i x) = s (j + i) x := by
    rw [shift_pow step i j (by omega), Nat.add_comm]
  have he : p ^ j * (liftAt (s 0) u * liftAt (s 1) u) * (p ^ j)⁻¹ =
      liftAt (s j) u * liftAt (s (j + 1)) u := by
    have e₀ : ∀ x, (p ^ j) (s 0 x) = s j x := e 0 (by decide)
    rw [← transport e₀, ← transport (e 1 le_rfl)]
    group
  rw [← he]
  have h := L.pow_mem hp j
  constructor
  · intro hm
    simpa [mul_assoc] using L.mul_mem (L.inv_mem h) (L.mul_mem hm h)
  · exact fun hm ↦ L.mul_mem (L.mul_mem h hm) (L.inv_mem h)

private theorem overlap {f h k : ℕ ↪ ℕ}
    (fh : Disjoint (Set.range f) (Set.range h))
    (fk : Disjoint (Set.range f) (Set.range k))
    (hk : Disjoint (Set.range h) (Set.range k))
    {x y : Sym} (a : liftAt f x * liftAt h x ∈ L) (b : liftAt h y * liftAt k y ∈ L) :
    liftAt h ⁅x, y⁆ ∈ L := by
  have key : ⁅liftAt f x * liftAt h x, liftAt h y * liftAt k y⁆ ∈ L :=
    L.mul_mem (L.mul_mem (L.mul_mem a b) (L.inv_mem a)) (L.inv_mem b)
  rw [(lift_comm fh x x).eq, commutatorElement_mul_left_eq_conj_mul,
    ((lift_comm fh x y).mul_right (lift_comm fk x y)).commutator_eq, mul_one,
    mul_inv_cancel, one_mul, commutatorElement_mul_right_eq_mul_conj,
    (lift_comm hk x y).commutator_eq, mul_one, mul_inv_cancel_right] at key
  rwa [map_commutatorElement]

private theorem payload_window (g : ℕ → Sym) (i : ℕ) (hi : i < 225)
    (k : ℕ) (hk : 7 + 6 * i ≤ k) (hk' : k ≤ 7 + 6 * i + 4) :
    payload g k = if k = 7 + 6 * i then g i else 1 := by
  have h : ¬(k + 1) % 6 = 1 := by omega
  unfold payload mark
  rw [ite_eq_right (fun hh ↦ h hh.2.2 : ¬(7 ≤ k + 1 ∧ k + 1 ≤ 1351 ∧ (k + 1) % 6 = 1)), mul_one]
  split_ifs with h₁ h₂
  · rw [show (k - 7) / 6 = i by omega]
  · omega
  · omega
  · rfl

/-- For disjoint slots, suppose a subgroup contains the forward shift (up to slot 1506),
a permutation supported on slots 1 through 5 carrying 1 to 2 pointwise, and the payload
action on slots 6 through 1505. It then contains the copy at slot 0 of every commutator
of elements generated by the 225 input involutions. -/
theorem local_commutator (hp : p ∈ L) (hd : d ∈ L) (hw : w ∈ L)
    (dis : ∀ i ≤ 1506, ∀ j ≤ 1506, i ≠ j → Disjoint (Set.range (s i)) (Set.range (s j)))
    (step : ∀ i < 1506, ∀ x, p (s i x) = s (i + 1) x)
    (off : ∀ x ∉ window (fun i ↦ s i) 1, w x = x) (rot : ∀ x, w (s 1 x) = s 2 x)
    {g : ℕ → Sym} (invol : ∀ i < 225, Function.Involutive (g i))
    (act : ∀ i < 1506, 6 ≤ i → ∀ x, d (s i x) = s i (payload g i x))
    {x y : Sym} (hx : x ∈ Subgroup.closure (g '' Set.Iio 225))
    (hy : y ∈ Subgroup.closure (g '' Set.Iio 225)) : liftAt (s 0) ⁅x, y⁆ ∈ L := by
  have a := dis 0 (by decide) 1 (by decide) (by decide)
  have b := dis 0 (by decide) 2 (by decide) (by decide)
  have e := dis 1 (by decide) 2 (by decide) (by decide)
  let pair : Sym →* Sym := {
    toFun := fun u ↦ liftAt (s 0) u * liftAt (s 1) u
    map_one' := by simp
    map_mul' := fun u v ↦ by
      rw [map_mul, map_mul, (lift_comm a v u).mul_mul_mul_comm] }
  have le : Subgroup.closure (g '' Set.Iio 225) ≤ L.comap pair := by
    rw [Subgroup.closure_le]
    rintro _ ⟨i, (hi : i < 225), rfl⟩
    let j := 7 + 6 * i
    apply (unshift hp step j (by omega) (g i)).mp
    refine window_pair hp hd hw step off rot (by omega) (by omega) _
      (Equiv.Perm.ext (invol i hi)) ?_
    rintro _ ⟨k, hk, hk', z, rfl⟩
    change d (s k z) = liftAt (s j) (g i) (s k z)
    rw [act _ (by omega) (by omega), payload_window g i hi k hk hk',
      Equiv.Perm.viaEmbeddingHom_apply]
    split
    · subst k
      rw [Equiv.Perm.viaEmbedding_apply]
    · exact ((g i).viaEmbedding_apply_of_notMem (s j) _
        (Set.disjoint_left.mp (dis k (by omega) j (by omega) (by omega)) ⟨z, rfl⟩)).symm
  have pa : ∀ u ∈ Subgroup.closure (g '' Set.Iio 225), liftAt (s 0) u * liftAt (s 1) u ∈ L :=
    fun u hu ↦ show u ∈ L.comap pair from le hu
  have hxy := overlap a b e (pa x hx) ((unshift hp step 1 (by decide) y).mpr (pa y hy))
  rw [← transport (step 0 (by decide))] at hxy
  simpa [mul_assoc] using L.mul_mem (L.inv_mem hp) (L.mul_mem hxy hp)

end MathlibExt.GroupTheory.PrefixPerm
