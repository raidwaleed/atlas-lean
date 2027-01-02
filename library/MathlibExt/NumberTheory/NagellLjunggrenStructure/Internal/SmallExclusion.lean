/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Prime.Defs
import MathlibExt.NumberTheory.NagellLjunggrenStructure.Internal.PrimeSplit
import MathlibExt.NumberTheory.NagellLjunggrenStructure.Internal.SmallCube
import MathlibExt.NumberTheory.NagellLjunggrenStructure.Internal.EqualCase
import MathlibExt.NumberTheory.NagellLjunggrenStructure.Internal.SmallBase
import MathlibExt.NumberTheory.NagellLjunggrenStructure.Internal.SmallDiagTwist
import MathlibExt.NumberTheory.NagellLjunggrenStructure.Internal.SmallDiagonalBound
import MathlibExt.NumberTheory.NagellLjunggrenStructure.Internal.SmallTwists
import MathlibExt.NumberTheory.NagellLjunggrenStructure.Internal.SmallOffDiagonal
import Mathlib.Tactic.IntervalCases

open NumberField IsCyclotomicExtension
namespace MetaMathlibExt.NagellLjunggrenStructure.Internal

private theorem diagonal_exclusion {r X W c : ℕ} (hr : r ∈ [7, 11, 13, 17, 19, 23])
    (hrp : r.Prime) (hr7 : 7 ≤ r) (hx : 256 ≤ X) (hc : c = 1 ∨ c = r)
    (he : (X ^ r - 1) / (X - 1) = c * W ^ r) : False := by
  have : Fact r.Prime := ⟨hrp⟩
  let L := CyclotomicField r ℚ
  have : IsCyclotomicExtension {r} ℚ L := CyclotomicField.isCyclotomicExtension r ℚ
  have : NumberField L := IsCyclotomicExtension.numberField {r} ℚ L
  have hz := zeta_spec r ℚ L
  have hx2 : 2 ≤ X := by omega
  obtain ⟨m, U, _, hm, hU, _⟩ := small_twisted hr hx2 hc he L hz
  have hm' := SmallSieve.diagonal_phase hr hm hz hU
  obtain ⟨rows, ht, hs, hsize⟩ := Small.twist_certificates hr hm'
  have hlarge := (SmallSieve.packet_diagonal hrp (by omega) hx2 ht hs hm' hz hU).2.2
  have hub := Small.diagonal_bound hr hx hc he
  exact hsize.not_ge (hlarge.trans (Nat.pow_le_pow_left (by omega) 2))

private theorem small_conductors {r : ℕ} (hr : r.Prime) (hr7 : 7 ≤ r) (hr29 : r < 29) :
    r ∈ [7, 11, 13, 17, 19, 23] := by
  interval_cases r <;> first | decide | exact (absurd hr (by decide))

private theorem possible_equal {r l : ℕ} (hs : r ∈ [7, 11, 13, 17, 19, 23]) (hl : l.Prime)
    (hl5 : 5 ≤ l) (hd : l ∣ r - 1) : (r = 11 ∧ l = 5) ∨ (r = 23 ∧ l = 11) := by
  have hr : 7 ≤ r ∧ r ≤ 23 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    omega
  have hl' : l < 23 := by have := Nat.le_of_dvd (by omega : 0 < r - 1) hd; omega
  have ht : ∀ a b : Fin 24, a.val ∈ [7, 11, 13, 17, 19, 23] → b.val.Prime → 5 ≤ b.val →
      b.val ∣ a.val - 1 → (a.val = 11 ∧ b.val = 5) ∨ (a.val = 23 ∧ b.val = 11) := by
    decide +kernel
  exact ht ⟨r, by omega⟩ ⟨l, by omega⟩ hs hl hl5 hd

public theorem remaining_small {x y n l : ℕ} (hx : 2 ≤ x) (hy : 2 ≤ y) (hn : 3 ≤ n)
    (hl : l.Prime) (hl3 : 3 ≤ l) (h : (x ^ n - 1) / (x - 1) = y ^ l)
    (h2 : ¬2 ∣ n) (h3 : ¬3 ∣ n) (h5 : ¬5 ∣ n) : 29 ≤ n.minFac := by
  have hr := Nat.minFac_prime (by omega : n ≠ 1)
  have hd := Nat.minFac_dvd n
  have hr7 : 7 ≤ n.minFac := by
    have hne : n.minFac ≠ 2 ∧ n.minFac ≠ 3 ∧ n.minFac ≠ 5 :=
      ⟨fun he => h2 (he ▸ hd), fun he => h3 (he ▸ hd), fun he => h5 (he ▸ hd)⟩
    have h4 : n.minFac ≠ 4 := fun e => (by decide : ¬Nat.Prime 4) (e ▸ hr)
    have h6 : n.minFac ≠ 6 := fun e => (by decide : ¬Nat.Prime 6) (e ▸ hr)
    have := hr.two_le
    omega
  by_cases hlc : l = 3
  · subst l
    exact small_cube hx hy hn h hr7
  have h4 : l ≠ 4 := fun e => (by decide : ¬Nat.Prime 4) (e ▸ hl)
  have hl5 : 5 ≤ l := by omega
  by_contra! hr29
  have hs := small_conductors hr hr7 hr29
  by_cases heq : l ∣ n.minFac - 1
  · exact equal_case hx hy hn h (possible_equal hs hl hl5 heq)
  obtain ⟨k, hk⟩ := hd
  have hk0 : 0 < k := Nat.pos_of_ne_zero (fun e => by rw [e, mul_zero] at hk; omega)
  have hxk : 2 ≤ x ^ k := hx.trans (Nat.le_pow hk0)
  have h' : (x ^ (k * n.minFac) - 1) / (x - 1) = y ^ l := by rwa [mul_comm, ← hk]
  obtain ⟨c, W, hc, he⟩ := prime_split hx hk0 hr (by omega) h'
  have hx' : 256 ≤ x ^ k := le_of_not_gt fun hlt => Small.small_base hs hxk hlt hc hl hl5 he
  by_cases hdiag : l = n.minFac
  · subst l
    exact diagonal_exclusion hs hr hr7 hx' hc he
  exact Small.off_diagonal hs hx' hc hl hl5 hdiag heq he

end MetaMathlibExt.NagellLjunggrenStructure.Internal
