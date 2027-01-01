/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.NagellLjunggrenStructure.Internal.FiveDefs
import MathlibExt.NumberTheory.NagellLjunggrenStructure.Internal.SignedPowers

noncomputable section
open scoped ComplexConjugate

namespace MetaMathlibExt.NagellLjunggrenStructure.Internal
open SignedPowers

private lemma mass_sigma (F : Frame) (x : R) : mass (F.σ x) = mass x := by
  apply Nat.cast_injective (R := ℝ)
  unfold mass
  rw [F.prod, F.prod, F.cj, Complex.norm_conj, mul_comm]

private lemma mass_neg (F : Frame) (x : R) : mass (-x) = mass x := by
  apply Nat.cast_injective (R := ℝ)
  unfold mass
  rw [F.prod, F.prod, map_neg, map_neg, map_neg, norm_neg, norm_neg]

private lemma norm_bound (F : Frame) {c W d : ℕ} (hc : c = 1 ∨ c = 5) (T D : R)
    (hT : T ≠ 0) (hram : c = 1 → F.z - 1 ∣ T) (hD : mass D = W ^ d)
    {u v : ℂ} (hu : F.f T = u * F.f D) (hv : F.f (F.σ T) = v * F.f (F.σ D)) :
    5 ≤ (c : ℝ) * W ^ d * ‖u‖ ^ 2 * ‖v‖ ^ 2 := by
  have hpos : 0 < mass T := Int.natAbs_pos.mpr (Algebra.norm_ne_zero_iff.mpr hT)
  have lower : 5 ≤ c * mass T := by
    rcases hc with rfl | rfl
    · rw [one_mul]
      exact F.ram.symm.le.trans (Nat.le_of_dvd hpos
        (Int.natAbs_dvd_natAbs.mpr (map_dvd (Algebra.norm ℤ) (hram rfl))))
    · omega
  calc
    (5 : ℝ) ≤ c * (mass T : ℝ) := by exact_mod_cast lower
    _ = _ := by
      rw [← Nat.cast_pow, ← hD]
      unfold mass
      rw [F.prod, F.prod, hu, hv, norm_mul, norm_mul]
      ring

private lemma mono_clear (f : R →+* ℂ) (hf : Function.Injective f) (z x y r s : R)
    (hx : x ≠ 0) (hy : y ≠ 0) (hr : r ≠ 0) (hs : s ≠ 0) (i : ℕ) (a b : ℤ) :
    f (z ^ i * (pick a x y ^ a.natAbs * pick b r s ^ b.natAbs) -
      pick a y x ^ a.natAbs * pick b s r ^ b.natAbs) =
    mono i a b (f z) (f x / f y) (f r / f s) *
      f (pick a y x ^ a.natAbs * pick b s r ^ b.natAbs) := by
  simp only [mono, map_sub, map_mul, map_pow, ← pick_clear f hf hx hy a,
    ← pick_clear f hf hr hs b]
  ring

private def clearedDet (i j k : ℕ) (z x y r s : R) : R :=
  (1 + z ^ k) * (z ^ i * (x ^ 3 * r) - y ^ 3 * s) * s -
    (z ^ j * (x * r ^ 2) - y * s ^ 2) * y ^ 2

private lemma det_clear (f : R →+* ℂ) (hf : Function.Injective f) (z x y r s : R)
    (hy : y ≠ 0) (hs : s ≠ 0) (i j k : ℕ) :
    f (clearedDet i j k z x y r s) =
      det i j k (f z) (f x / f y) (f r / f s) * f (y ^ 3 * s ^ 2) := by
  have hy' := (map_ne_zero_iff f hf).mpr hy
  have hs' := (map_ne_zero_iff f hf).mpr hs
  simp only [clearedDet, det, map_mul, map_sub, map_add, map_pow, map_one]
  field_simp

private lemma det_coprime {z x y r s : R} (hz : IsUnit z) (hrs : IsCoprime r s)
    (h : IsCoprime (x * y) (r * s)) (i j k : ℕ) :
    IsCoprime s (clearedDet i j k z x y r s) := by
  -- Modulo s only the term with coefficient -z^j survives.
  have hs := h.of_mul_right_right.symm
  apply IsCoprime.mul_sub_right_right_iff.mpr
  refine IsCoprime.mul_right ?_ hs.of_mul_right_right.pow_right
  rw [pow_two s, ← mul_assoc y, IsCoprime.sub_mul_right_right_iff,
    isCoprime_mul_unit_left_right (hz.pow j)]
  exact hs.of_mul_right_left.mul_right hrs.symm.pow_right

private lemma twist_dvd {z x y r s : R} (hxy : z - 1 ∣ x - y) (hrs : z - 1 ∣ r - s)
    (i m n : ℕ) : z - 1 ∣ z ^ i * (x ^ m * r ^ n) - y ^ m * s ^ n := by
  simpa only [one_pow, one_mul] using dvd_mul_sub_mul (sub_dvd_pow_sub_pow z 1 i)
    (dvd_mul_sub_mul (hxy.trans (sub_dvd_pow_sub_pow x y m))
      (hrs.trans (sub_dvd_pow_sub_pow r s n)))

private lemma forms_bound (F : Frame) {W c : ℕ} (hw : 11 ≤ W) (hc : c = 1 ∨ c = 5)
    (x y r s : R) (hx : mass x = W) (hy : mass y = W) (hr : mass r = W) (hs : mass s = W)
    (hxy : IsCoprime x y) (hrs : IsCoprime r s) (h : IsCoprime (x * y) (r * s))
    (hres : c = 1 → F.z - 1 ∣ x - y ∧ F.z - 1 ∣ r - s)
    (hv : F.f (F.σ x) / F.f (F.σ y) = F.f r / F.f s)
    (hu : F.f (F.σ r) / F.f (F.σ s) = conj (F.f x / F.f y)) :
    ¬ (SmallMono c W (F.f F.z) (F.f x / F.f y) (F.f r / F.f s) ∨
       SmallDet c W (F.f F.z) (F.f x / F.f y) (F.f r / F.f s)) := by
  have nz {t : R} (ht : mass t = W) : t ≠ 0 := by
    apply (Algebra.norm_ne_zero_iff (R := ℤ)).mp
    apply Int.natAbs_pos.mp
    change 0 < mass t
    omega
  have hz := F.root.isUnit (by decide)
  let g := F.f.comp F.σ.toRingHom
  have hg : Function.Injective g := F.inj.comp F.σ.injective
  have gz : g F.z = F.f F.z ^ 2 := by
    change F.f (F.σ F.z) = _
    rw [F.sq, map_pow]
  have gv : g x / g y = F.f r / F.f s := hv
  have gu : g r / g s = conj (F.f x / F.f y) := hu
  rintro (⟨i, a, b, hab, hlt⟩ | ⟨i, j, k, hlt⟩)
  · let P := pick a x y ^ a.natAbs * pick b r s ^ b.natAbs
    let D := pick a y x ^ a.natAbs * pick b s r ^ b.natAbs
    have hD : mass D = W ^ (a.natAbs + b.natAbs) := denom_mass hx hy hr hs a b
    have hT : F.z ^ i * P - D ≠ 0 := by
      have cop : IsCoprime (F.z ^ i * P) D :=
        (isCoprime_mul_unit_left_left (hz.pow i) P D).mpr (mono_coprime hxy hrs h a b)
      intro heq
      have hd := cop.symm.isUnit_of_dvd (dvd_of_eq (sub_eq_zero.mp heq).symm)
      apply not_unit (x := D) _ hd
      rw [hD]
      exact Nat.one_lt_pow (by omega) (by omega)
    have hram : c = 1 → F.z - 1 ∣ F.z ^ i * P - D := by
      intro hc1
      obtain ⟨hx', hr'⟩ := hres hc1
      have flip {p q : R} (h' : F.z - 1 ∣ p - q) (m : ℤ) :
          F.z - 1 ∣ pick m p q - pick m q p := by
        unfold pick
        split
        · exact h'
        · exact dvd_sub_comm.mp h'
      exact twist_dvd (flip hx' a) (flip hr' b) i a.natAbs b.natAbs
    have eval := mono_clear g hg F.z x y r s (nz hx) (nz hy) (nz hr) (nz hs) i a b
    rw [gz, gv, gu] at eval
    exact hlt.not_ge (norm_bound F hc _ D hT hram hD
      (mono_clear F.f F.inj F.z x y r s (nz hx) (nz hy) (nz hr) (nz hs) i a b) eval)
  · have hT : clearedDet i j k F.z x y r s ≠ 0 := by
      intro heq
      have cop := det_coprime hz hrs h i j k
      rw [heq, isCoprime_zero_right] at cop
      exact not_unit (by rw [hs]; omega) cop
    have hram : c = 1 → F.z - 1 ∣ clearedDet i j k F.z x y r s := by
      intro hc1
      obtain ⟨hx', hr'⟩ := hres hc1
      have hi := twist_dvd hx' hr' i 3 1
      have hj := twist_dvd hx' hr' j 1 2
      simp only [pow_one] at hi hj
      exact dvd_sub (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hi _) _)
        (dvd_mul_of_dvd_left hj _)
    have hD : mass (y ^ 3 * s ^ 2) = W ^ 5 := by
      rw [mass_powers, hy, hs, ← pow_add]
    have eval := det_clear g hg F.z x y r s (nz hy) (nz hs) i j k
    rw [gz, gv, gu] at eval
    exact hlt.not_ge (norm_bound F hc _ _ hT hram hD
      (det_clear F.f F.inj F.z x y r s (nz hy) (nz hs) i j k) eval)

-- Clear denominators to get a nonzero algebraic integer, divisible by z−1 if c=1.
public theorem five_norm (F : Frame) {W c : ℕ} {b : R} (hw : 11 ≤ W)
    (hc : c = 1 ∨ c = 5) (hb : Split F W b) :
    ¬ (SmallMono c W (F.f F.z) (ratio c (F.f b)) (ratio c (F.f (F.σ b))) ∨
       SmallDet c W (F.f F.z) (ratio c (F.f b)) (ratio c (F.f (F.σ b)))) := by
  let x := if c = 1 then b else -b
  let y := F.σ (F.σ b)
  have hx : mass x = W := by
    unfold x
    split
    · exact hb.norm
    · exact (mass_neg F b).trans hb.norm
  have hy : mass y = W := ((mass_sigma F _).trans (mass_sigma F b)).trans hb.norm
  have hxy : IsCoprime x y := by
    unfold x
    split
    · exact hb.second
    · exact hb.second.neg_left
  have cross : IsCoprime (x * y) (F.σ x * F.σ y) := by
    have h₁ := hb.first.map F.σ.toRingHom
    have h₂ : IsCoprime (b * y) (F.σ b * F.σ y) :=
      (hb.first.mul_right hb.third).mul_left (h₁.symm.mul_right (h₁.map F.σ.toRingHom))
    unfold x
    split
    · exact h₂
    · rw [map_neg, neg_mul, neg_mul]
      exact h₂.neg_neg
  have u : ratio c (F.f b) = F.f x / F.f y := by
    simp only [x, y, ratio, F.cj, apply_ite F.f, map_neg]
  have v : ratio c (F.f (F.σ b)) = F.f (F.σ x) / F.f (F.σ y) := by
    simp only [x, y, ratio, F.cj, apply_ite F.σ, apply_ite F.f, map_neg]
  rw [u, v]
  refine forms_bound F hw hc x y (F.σ x) (F.σ y) hx hy ((mass_sigma F x).trans hx)
    ((mass_sigma F y).trans hy) hxy (hxy.map F.σ.toRingHom) cross ?_ rfl ?_
  · intro hc1
    simp only [x, hc1, ite_true]
    exact ⟨F.diff b, F.diff (F.σ b)⟩
  · rw [F.cj, F.cj, map_div₀]

end MetaMathlibExt.NagellLjunggrenStructure.Internal
