/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.NagellLjunggrenStructure.Internal.SmallDiagIntegral
public import MathlibExt.NumberTheory.NagellLjunggrenStructure.Internal.SmallSplitMono
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

noncomputable section
open scoped NumberField
open NumberField IsCyclotomicExtension Finset

namespace MetaMathlibExt.NagellLjunggrenStructure.Internal
namespace SmallDiagonal

variable {L : Type*} [Field L] {r h : ℕ}

-- Clear the contribution of one column to the r-th power of each monomial.
private lemma column {z n d : 𝓞 L} {u : L} {a b : ℕ} (ha : a ≤ b)
    (hd : (d : L) ≠ 0) (hu : u ^ r = (z : L) * ((n : L) / (d : L))) :
    (d : L) ^ b * (u ^ a) ^ r =
      algebraMap (𝓞 L) L (n ^ a * (z ^ a * d ^ (b - a))) := by
  have hh : (d : L) * u ^ r = (n : L) * (z : L) := by
    rw [hu, mul_left_comm, mul_div_cancel₀ _ hd, mul_comm]
  calc
    _ = ((d : L) * u ^ r) ^ a * (d : L) ^ (b - a) := by
      rw [mul_pow, mul_right_comm, ← pow_add, Nat.add_sub_of_le ha, pow_right_comm u]
    _ = _ := by
      rw [hh]
      simp only [map_mul, map_pow, mul_pow, mul_assoc]

-- Isolate the power of the first numerator from the remaining integral factors.
private lemma row (j₀ : Fin h) (z n d : Fin h → 𝓞 L) (u : Fin h → L)
    (hd : ∀ j, (d j : L) ≠ 0) (hu : ∀ j, u j ^ r = (z j : L) * ((n j : L) / (d j : L)))
    (hz : ∀ j, IsUnit (z j)) (hc : ∀ j, IsCoprime (n j₀) (d j))
    (hn : ∀ j, j ≠ j₀ → IsCoprime (n j₀) (n j))
    (a b : Fin h → ℕ) (ha : ∀ j, a j ≤ b j) (A : 𝓞 L) :
    ∃ t : 𝓞 L, IsCoprime (n j₀) t ∧
      algebraMap (𝓞 L) L (∏ j, d j ^ b j) * ((A : L) * ∏ j, u j ^ a j) ^ r =
        algebraMap (𝓞 L) L (n j₀ ^ a j₀ * (A ^ r * t)) := by
  let e := algebraMap (𝓞 L) L
  let P := ∏ j ∈ univ.erase j₀, n j ^ a j
  let Q := ∏ j, z j ^ a j * d j ^ (b j - a j)
  have hp : IsCoprime (n j₀) P :=
    IsCoprime.prod_right fun j hj => (hn j (mem_erase.mp hj).1).pow_right
  have hq : IsCoprime (n j₀) Q := by
    refine IsCoprime.prod_right fun j _ => ?_
    exact (isCoprime_mul_unit_left_right ((hz j).pow _) _ _).mpr (hc j).pow_right
  refine ⟨P * Q, hp.mul_right hq, ?_⟩
  have he : e (∏ j, d j ^ b j) * (∏ j, u j ^ a j) ^ r = e (n j₀ ^ a j₀ * P * Q) := by
    rw [show n j₀ ^ a j₀ * P = ∏ j, n j ^ a j from
      mul_prod_erase univ (fun j => n j ^ a j) (mem_univ j₀)]
    unfold Q
    rw [← prod_mul_distrib, map_prod, map_prod, ← prod_pow, ← prod_mul_distrib]
    refine prod_congr rfl fun j _ => ?_
    rw [map_pow]
    exact column (a := a j) (b := b j) (ha j) (hd j) (hu j)
  change e _ * (e A * _) ^ r = e _
  rw [mul_pow, mul_left_comm, he, ← map_pow, ← map_mul]
  congr 1
  ring

end SmallDiagonal

open SmallDiagonal

-- If the monomials cancel, the norm of the first nonzero coefficient bounds W.
-- Otherwise use the common denominator for their r-th powers.
public theorem small_diag_bound {r h X W c m : ℕ} (hr : r.Prime) (hr5 : 5 ≤ r)
    (hrh : r = 2 * h + 1) (hx : 2 ≤ X) (hc : c = 1 ∨ c = r)
    (he : (X ^ r - 1) / (X - 1) = c * W ^ r) (L : Type*) [Field L] [NumberField L]
    [IsCyclotomicExtension {r} ℚ L] {ζ : L} (hz : IsPrimitiveRoot ζ r)
    (u : Fin h → L)
    (hu : ∀ j, u j ^ r = ζ ^ (m * (j.val + 1)) *
      (((X : L) - ζ ^ (j.val + 1)) / ((X : L) - (ζ ^ (j.val + 1))⁻¹)))
    (a : Fin (h + 1) → Fin h → ℕ) (b : Fin h → ℕ) (ha : ∀ i j, a i j ≤ b j)
    (hfirst : ∀ i (j : Fin h), j.val = 0 → a i j = i.val)
    (A : Fin (h + 1) → 𝓞 L) (hA : A ≠ 0)
    (hbig : ∀ (ψ : L →+* ℂ) i, ‖ψ (A i : L)‖ ≤ (h.factorial : ℝ)) :
    W ≤ h.factorial ^ (r - 1) ∨ 1 ≤ (W : ℚ) ^ (∑ j, b j) *
      |Algebra.norm ℚ (∑ i, (A i : L) * ∏ j, u j ^ a i j)| := by
  have : Fact r.Prime := ⟨hr⟩
  have : IsCMField L := Rat.isCMField L (S := {r}) ⟨r, rfl, by omega⟩
  rw [← Nat.geomSum_eq hx] at he
  have hw := SmallSplit.W_gt_one hr5 hx hc he
  obtain ⟨y, hyn, hyc, _, hyr⟩ := SmallSplit.factors hr5 hc hr he hw hz
  let j₀ : Fin h := ⟨0, by omega⟩
  let z := fun j : Fin h => hz.toInteger ^ (m * (j.val + 1))
  let n := fun j : Fin h => y (j.val + 1)
  let d := fun j : Fin h => y (r - (j.val + 1))
  let D := ∏ j, d j ^ b j
  have hroot : ∀ j, IsUnit (z j) := fun j =>
    (hz.toInteger_isPrimitiveRoot.isUnit hr.ne_zero).pow _
  have heq (j : Fin h) : u j ^ r = (z j : L) * ((n j : L) / (d j : L)) := by
    have hz' : (z j : L) = ζ ^ (m * (j.val + 1)) :=
      map_pow (algebraMap (𝓞 L) L) hz.toInteger _
    rw [hu, hyr (j.val + 1) (by omega) (by omega), hz']
  have hnorm (j : Fin h) : (Algebra.norm ℤ (d j)).natAbs = W ^ r :=
    hyn (r - (j.val + 1)) (by omega) (by omega)
  have hd (j : Fin h) : (d j : L) ≠ 0 := by
    apply RingOfIntegers.coe_ne_zero_iff.mpr
    apply (Algebra.norm_ne_zero_iff (R := ℤ)).mp
    rw [← Int.natAbs_ne_zero, hnorm]
    positivity
  have hf : n j₀ = y 1 := rfl
  have hnd (j : Fin h) : IsCoprime (n j₀) (d j) := by
    rw [hf]
    exact hyc 1 (r - (j.val + 1)) (by omega) (by omega) (by omega) (by omega) (by omega)
  have hnn (j : Fin h) (hj : j ≠ j₀) : IsCoprime (n j₀) (n j) := by
    have hj0 : j.val ≠ 0 := fun h => hj (Fin.ext h)
    rw [hf]
    exact hyc 1 (j.val + 1) (by omega) (by omega) (by omega) (by omega) (by omega)
  choose t ht hid using fun i => row j₀ z n d u hd heq hroot hnd hnn (a i) b (ha i) (A i)
  have hDn : (Algebra.norm ℤ D).natAbs = (W ^ (∑ j, b j)) ^ r := by
    unfold D
    rw [map_prod, Int.natAbs_prod, pow_right_comm, ← prod_pow_eq_pow_sum]
    exact prod_congr rfl fun j _ => by rw [map_pow, Int.natAbs_pow, hnorm]
  have hFn : (Algebra.norm ℤ (n j₀)).natAbs = W ^ r := hyn 1 (by omega) hr.one_lt
  have h := cleared_sum_bound hr.pos (hr.odd_of_ne_two (by omega)) (by omega : 0 < W)
    (n j₀) D hFn hDn (fun i => (A i : L) * ∏ j, u j ^ a i j) A hA hbig t ht
    (fun i => by rw [← hfirst i j₀ rfl]; exact hid i)
  rwa [Rat.finrank r L, Nat.totient_prime hr] at h

end MetaMathlibExt.NagellLjunggrenStructure.Internal
