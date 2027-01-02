/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.Index
public import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-!
# The subgroups of prime index of `ℤ × ℤ`

For a prime `p`, the subgroups of index `p` of `ℤ × ℤ` are exactly the `p + 1` subgroups
`{(m, n) | p ∣ n}` and `{(m, n) | p ∣ m - k n}`, `0 ≤ k < p`
(`AddSubgroup.primeIndexOfIntProd`, `AddSubgroup.bijective_primeIndexOfIntProd`).

Let `p` be prime and `H` a subgroup of index `p`. The quotient `(ℤ × ℤ) ⧸ H` has order `p`, so its
nonzero elements have order `p`. If `(1, 0) ∈ H`, then `(0, 1) ∉ H`, as `H` is proper, and
`(m, n) ∈ H` exactly when `p ∣ n`. Otherwise `(1, 0)` generates the quotient, so
`(0, 1) ≡ c (1, 0)` modulo `H` for some integer `c`, and `(m, n) ∈ H` exactly when `p ∣ m - k n`,
where `0 ≤ k < p` and `k ≡ -c` modulo `p`.

## References

* A. V. Sutherland, *18.783 Elliptic Curves*, lecture notes, MIT, Fall 2025, Lecture 20,
  Lemma 20.2 and its proof, p. 2.
-/

@[expose] public section

namespace AddSubgroup

/-- The subgroups `{(m, n) | p ∣ n}` (for `none`) and `{(m, n) | p ∣ m - k n}` (for `some k`) of
`ℤ × ℤ`, the kernels of `(m, n) ↦ n` and `(m, n) ↦ m - k n` modulo `p`. When `p` is prime, these
are the `p + 1` subgroups of index `p`, each listed once
(`AddSubgroup.bijective_primeIndexOfIntProd`). -/
def primeIndexOfIntProd (p : ℕ) : Option (Fin p) → AddSubgroup (ℤ × ℤ)
  | none => (Int.castAddHom (ZMod p)).comp (AddMonoidHom.snd ℤ ℤ) |>.ker
  | some k => ((Int.castAddHom (ZMod p)).comp
      (AddMonoidHom.fst ℤ ℤ - (k : ℤ) • AddMonoidHom.snd ℤ ℤ)).ker

/-- Membership in `AddSubgroup.primeIndexOfIntProd p none`: `p ∣ n`. -/
theorem mem_primeIndexOfIntProd_none {p : ℕ} (x : ℤ × ℤ) :
    x ∈ primeIndexOfIntProd p none ↔ (p : ℤ) ∣ x.2 := by
  simp [primeIndexOfIntProd, ZMod.intCast_zmod_eq_zero_iff_dvd]

/-- Membership in `AddSubgroup.primeIndexOfIntProd p (some k)`: `p ∣ m - k n`. -/
theorem mem_primeIndexOfIntProd_some {p : ℕ} (k : Fin p) (x : ℤ × ℤ) :
    x ∈ primeIndexOfIntProd p (some k) ↔ (p : ℤ) ∣ x.1 - k * x.2 := by
  simp [primeIndexOfIntProd, ← ZMod.intCast_zmod_eq_zero_iff_dvd]

/-- For `p ≠ 0`, each `AddSubgroup.primeIndexOfIntProd p i` has index `p`. -/
theorem index_primeIndexOfIntProd (p : ℕ) [NeZero p] (i : Option (Fin p)) :
    (primeIndexOfIntProd p i).index = p := by
  cases i <;> rw [primeIndexOfIntProd, index_ker, AddMonoidHom.range_eq_top.mpr,
    AddSubgroup.card_top, Nat.card_zmod]
  exacts [fun z => ⟨(0, z.val), by simp⟩, fun z => ⟨(z.val, 0), by simp⟩]

/-- **The subgroups of prime index of `ℤ × ℤ`.** Let `p` be a prime. The `p + 1` subgroups
`{(m, n) | p ∣ n}` and `{(m, n) | p ∣ m - k n}`, `0 ≤ k < p`, of `ℤ × ℤ`
(`AddSubgroup.primeIndexOfIntProd p`), that is, `ℤ(1, 0) + ℤ(0, p)` and `ℤ(p, 0) + ℤ(k, 1)`, are
exactly the subgroups of index `p`, each counted once: `i ↦ primeIndexOfIntProd p i` is a
bijection from `Option (Fin p)` onto the subgroups of index `p`.

Source: A. V. Sutherland, *18.783 Elliptic Curves*, lecture notes, MIT, Fall 2025, Lecture 20,
Lemma 20.2 and its proof, p. 2. -/
theorem bijective_primeIndexOfIntProd (p : ℕ) [hp : Fact p.Prime] :
    Function.Bijective (fun i : Option (Fin p) =>
      (⟨primeIndexOfIntProd p i, index_primeIndexOfIntProd p i⟩ :
        {H : AddSubgroup (ℤ × ℤ) // H.index = p})) := by
  refine ⟨fun i j hij => ?_, fun ⟨H, hH⟩ => ?_⟩
  · have key (x) : x ∈ primeIndexOfIntProd p i ↔ x ∈ primeIndexOfIntProd p j := by
      rw [show primeIndexOfIntProd p i = primeIndexOfIntProd p j from congrArg Subtype.val hij]
    have hp1 : ¬ (p : ℤ) ∣ 1 := by exact_mod_cast hp.out.one_lt.ne' ∘ Nat.dvd_one.mp
    rcases i with _ | k <;> rcases j with _ | k'
    · rfl
    · simpa [mem_primeIndexOfIntProd_none, mem_primeIndexOfIntProd_some, hp1] using key (1, 0)
    · simpa [mem_primeIndexOfIntProd_none, mem_primeIndexOfIntProd_some, hp1] using key (1, 0)
    · have h := key (k, 1)
      simp only [mem_primeIndexOfIntProd_some, mul_one, sub_self, dvd_zero, true_iff] at h
      rw [Fin.ext (Nat.ModEq.eq_of_lt_of_lt (Int.natCast_modEq_iff.mp (Int.modEq_iff_dvd.mpr h))
        k'.isLt k.isLt)]
  · have hcard : Nat.card ((ℤ × ℤ) ⧸ H) = p := by rw [← index_eq_card, hH]
    have hord {u : (ℤ × ℤ) ⧸ H} (hu : u ≠ 0) (c : ℤ) : c • u = 0 ↔ (p : ℤ) ∣ c := by
      rw [← addOrderOf_dvd_iff_zsmul_eq_zero,
        addOrderOf_eq_prime (hcard ▸ card_nsmul_eq_zero') hu]
    have hx (x : ℤ × ℤ) : x ∈ H ↔
        x.1 • (((1, 0) : ℤ × ℤ) : (ℤ × ℤ) ⧸ H) + x.2 • (((0, 1) : ℤ × ℤ) : (ℤ × ℤ) ⧸ H) = 0 := by
      rw [← QuotientAddGroup.eq_zero_iff, ← QuotientAddGroup.mk_zsmul, ← QuotientAddGroup.mk_zsmul,
        ← QuotientAddGroup.mk_add]
      simp
    by_cases hu : (((1, 0) : ℤ × ℤ) : (ℤ × ℤ) ⧸ H) = 0
    · have hv : (((0, 1) : ℤ × ℤ) : (ℤ × ℤ) ⧸ H) ≠ 0 := fun hv => hp.out.ne_one <| by
        rw [← hH, index_eq_one, eq_top_iff']
        exact fun x => (hx x).mpr (by simp [hu, hv])
      refine ⟨none, Subtype.ext (AddSubgroup.ext fun x => ?_)⟩
      rw [mem_primeIndexOfIntProd_none, hx, hu, smul_zero, zero_add, hord hv]
    · obtain ⟨m, hm⟩ := mem_zmultiples_of_prime_card hcard hu
        (g' := (((0, 1) : ℤ × ℤ) : (ℤ × ℤ) ⧸ H))
      refine ⟨some ⟨((-m : ℤ) : ZMod p).val, ZMod.val_lt _⟩,
        Subtype.ext (AddSubgroup.ext fun x => ?_)⟩
      rw [mem_primeIndexOfIntProd_some, hx, ← hm, ← mul_zsmul, ← add_zsmul, hord hu,
        ← ZMod.intCast_zmod_eq_zero_iff_dvd, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
      simp [mul_comm]

end AddSubgroup
