/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.NagellLjunggrenStructure.Internal.PrimeCubeDigits
public import MathlibExt.NumberTheory.NagellLjunggrenStructure.Internal.PrimeCubeReduction
public import MathlibExt.NumberTheory.NagellLjunggrenStructure.Internal.PureResidue
import MathlibExt.NumberTheory.NagellLjunggrenStructure.Internal.PrimeCubeHasse
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Ring

noncomputable section
open scoped NumberField
open NumberField PowerSeries Finset

namespace MetaMathlibExt.NagellLjunggrenStructure.Internal.Pure

variable {K k : Type*} [Field K] [NumberField K] [Field k] {N : ℕ}

-- Scale before reducing: the original matrix need not have integral entries.
omit [NumberField K] in
private theorem lift_minor (φ : 𝓞 K →+* k) (B : Matrix (Fin N) (Fin N) (𝓞 K))
    (A : Matrix (Fin N) (Fin N) K) (r c : Fin N → K)
    (h : ∀ i j, (B i j : K) = c j * (r i * A i j)) (hb : (φ.mapMatrix B).det ≠ 0) :
    A.det ≠ 0 := by
  rw [← RingHom.map_det] at hb
  have hB : B.det ≠ 0 := fun h0 => hb (by rw [h0, map_zero])
  let ρ := algebraMap (𝓞 K) K
  have hdet : (ρ.mapMatrix B).det ≠ 0 := by
    rw [← RingHom.map_det]
    exact RingOfIntegers.coe_ne_zero_iff.mpr hB
  let D : Matrix (Fin N) (Fin N) K := Matrix.of fun i j => r i * A i j
  have hid : ρ.mapMatrix B = Matrix.of fun i j => c j * D i j := Matrix.ext h
  rw [hid, Matrix.det_mul_row] at hdet
  have hd := right_ne_zero_of_mul hdet
  unfold D at hd
  rw [Matrix.det_mul_column] at hd
  exact right_ne_zero_of_mul hd

variable {l : ℕ} [CharP k l]

private def scale (l n : ℕ) : K := (l : K) ^ n * n.factorial

-- After division by the scale for the shift j, the reduced entry is the
-- j-th Hasse derivative of the n-th monomial at the indicated point.
private theorem shifted_entry {α : Type*} [Fintype α] (hl : l ≠ 0) {z : α → K}
    (hz : ∀ i, IsIntegral ℤ (z i)) (e : α → ℤ) (n j : ℕ) (φ : 𝓞 K →+* k) :
    ∃ b : 𝓞 K, (b : K) = (scale l j)⁻¹ *
        (scale l n * (if j ≤ n then coeff (n - j) (F l z e) else 0)) ∧
      φ b = (n.choose j : k) * (-(∑ i, (e i : k) * φ ⟨z i, hz i⟩)) ^ (n - j) := by
  by_cases hj : j ≤ n
  · obtain ⟨b, hb, hφ⟩ := F_residue hl hz e (n - j) φ
    refine ⟨(n.choose j : 𝓞 K) * b, ?_, by rw [map_mul, map_natCast, hφ]⟩
    have hscale : (scale l n : K) = scale l j * ((n.choose j : K) * scale l (n - j)) := by
      have hf : (n.factorial : K) = (n.choose j : K) * j.factorial * (n - j).factorial := by
        exact_mod_cast (Nat.choose_mul_factorial_mul_factorial hj).symm
      unfold scale
      rw [hf]
      have hpow : (l : K) ^ n = (l : K) ^ j * (l : K) ^ (n - j) := by
        rw [← pow_add, Nat.add_sub_of_le hj]
      rw [hpow]
      ring
    have hne : (scale l j : K) ≠ 0 := mul_ne_zero (pow_ne_zero j (Nat.cast_ne_zero.mpr hl))
      (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j))
    rw [ite_eq_left hj, hscale, mul_assoc (scale l j : K), inv_mul_cancel_left₀ hne]
    have hcast : (((n.choose j : 𝓞 K) * b : 𝓞 K) : K) = (n.choose j : K) * b := by
      change algebraMap (𝓞 K) K _ = _
      rw [map_mul, map_natCast]
    rw [hcast, hb]
    unfold scale
    ring
  · exact ⟨0, by simp [hj], by simp [Nat.choose_eq_zero_of_lt (lt_of_not_ge hj)]⟩

private theorem shifted_rank {ι α : Type*} [Fintype ι] [Fintype α] {J : ℕ} (hl : l ≠ 0)
    {z : α → K} (hz : ∀ i, IsIntegral ℤ (z i)) (e : ι → α → ℤ) (φ : 𝓞 K →+* k)
    (hinj : Function.Injective (fun u => -(∑ i, (e u i : k) * φ ⟨z i, hz i⟩)))
    (hN : N ≤ Fintype.card ι * (J + 1)) :
    ∃ (I : Fin N → ι) (j : Fin N → ℕ), (∀ i, j i ≤ J) ∧ ∀ a : Fin N → K,
      (∀ n : ℕ, n < N → ∑ i, a i *
        (if j i ≤ n then coeff (n - j i) (F l z (e (I i))) else 0) = 0) → a = 0 := by
  classical
  obtain ⟨b, hb⟩ := hasse_minor hinj hN
  let I (i : Fin N) := (b i).1
  let j (i : Fin N) := (b i).2.val
  let A : Matrix (Fin N) (Fin N) K := Matrix.of fun n i =>
    if j i ≤ n.val then coeff (n.val - j i) (F l z (e (I i))) else 0
  choose c hc hφ using fun n i : Fin N => shifted_entry hl hz (e (I i)) n.val (j i) φ
  have ha : A.det ≠ 0 := by
    refine lift_minor φ (Matrix.of c) A (fun n => scale l n.val) (fun i => (scale l (j i))⁻¹)
      hc ?_
    convert hb using 2
    exact Matrix.ext hφ
  refine ⟨I, j, (fun i => Nat.le_of_lt_succ (b i).2.isLt), ?_⟩
  intro a h
  apply Matrix.eq_zero_of_mulVec_eq_zero ha
  funext n
  rw [Matrix.mulVec, dotProduct, Pi.zero_apply]
  exact (sum_congr rfl (fun i _ => mul_comm (A n i) (a i))).trans (h n.val n.isLt)

public theorem select_series {p J : ℕ} [NeZero p] [NeZero l] [IsCyclotomicExtension {p} ℚ K]
    [Algebra (ZMod l) k] {ζ : K} (hz : IsPrimitiveRoot ζ p) {ξ : k} (hξ : IsPrimitiveRoot ξ p)
    (a : Idx p) (V : Finset (code p l))
    (hinj : Set.InjOn (fourier (ξ ^ (a : ZMod p).val)) (V : Set (code p l)))
    (hN : N ≤ V.card * (J + 1)) :
    ∃ (I : Fin N → code p l) (j : Fin N → ℕ), (∀ i, I i ∈ V) ∧ (∀ i, j i ≤ J) ∧
      ∀ b : Fin N → K, (∀ n : ℕ, n < N → ∑ i, b i * (if j i ≤ n then
        coeff (n - j i) (F l (fun u : Idx p => ζ ^ (u : ZMod p).val) (digit (I i)))
        else 0) = 0) → b = 0 := by
  classical
  obtain ⟨φ, hφ⟩ := code_reduction hz hξ a
  let z (i : Idx p) := ζ ^ (i : ZMod p).val
  have hz' (i : Idx p) : IsIntegral ℤ (z i) := (hz.isIntegral (NeZero.pos p)).pow _
  have hred (u : V) : (∑ i, (digit u.val i : k) * φ ⟨z i, hz' i⟩) =
      fourier (ξ ^ (a : ZMod p).val) u.val := by
    unfold fourier
    apply sum_congr rfl
    intro i _
    have hzi : (⟨z i, hz' i⟩ : 𝓞 K) = hz.toInteger ^ (i : ZMod p).val := by
      apply RingOfIntegers.ext
      exact (map_pow (algebraMap (𝓞 K) K) hz.toInteger _).symm
    have he : (digit u.val i : k) = algebraMap (ZMod l) k (u.val.val i) := by
      rw [← digit_cast, map_intCast]
    rw [hzi, map_pow, hφ, he]
  have hi : Function.Injective (fun u : V => -(∑ i, (digit u.val i : k) * φ ⟨z i, hz' i⟩)) := by
    intro u v h
    dsimp only at h
    rw [neg_inj, hred, hred] at h
    exact Subtype.ext (hinj u.prop v.prop h)
  have hc : N ≤ Fintype.card V * (J + 1) := by simpa using hN
  obtain ⟨I, j, hj, hr⟩ := shifted_rank (NeZero.ne l) hz' (fun u : V => digit u.val) φ hi hc
  exact ⟨fun i => (I i).val, j, (fun i => (I i).prop), hj, hr⟩

end MetaMathlibExt.NagellLjunggrenStructure.Internal.Pure
