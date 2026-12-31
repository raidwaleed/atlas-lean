/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.QuadraticForms.Internal.PeriodicMask
public import MathlibExt.NumberTheory.QuadraticForms.Internal.LocalTranslation
public import MathlibExt.NumberTheory.QuadraticForms.Internal.ReceiverCertificate
import Mathlib.Tactic.Ring

/-!
# Local residue tables

Each probe covers a progression of residues in the common modulus. The recorded mask
is checked to be the union of these progressions. The Hensel test itself is performed
once per probe, not once per residue and not once per translated form.
-/

open Matrix

@[expose] public section

namespace NumberTheory.QuadraticForms.Internal

local notation "Vec3" => Fin 3 → ℤ
local notation "Gram3" => Matrix (Fin 3) (Fin 3) ℤ

/- A collection of Hensel probes sharing a form and a linear coefficient. -/
structure LocalTable where
  /- Prime of the local calculation. -/
  p : ℕ
  /- Common modulus, a multiple of all the individual precisions. -/
  modulus : ℕ
  /- The linear coefficient after translation and rescaling. -/
  b : Vec3
  /- Number of solution probes. -/
  count : ℕ
  /- Probe coordinates, least significant record first. -/
  data : ℕ
  /- Target residues covered by the probes. -/
  mask : ℕ

namespace LocalTable

/- Three coordinates occupying successive six-bit fields. -/
def vector (n : ℕ) : Vec3 :=
  ![((n % 64 : ℕ) : ℤ), (((n >>> 6) % 64 : ℕ) : ℤ), (((n >>> 12) % 64 : ℕ) : ℤ)]

/- Decode the two vectors, derivative factor, step and target residue. -/
def read (L : LocalTable) (i : ℕ) : Probe :=
  let n := L.data >>> (56*i)
  ⟨vector n, vector (n >>> 18), (n >>> 36) % 64, (n >>> 42) % 8, (n >>> 45) % 2048⟩

/- Check the integer hypotheses of the translated lifting lemma. -/
def verify (L : LocalTable) (T : Gram3) (R : Probe) : Bool :=
  let h := R.precision L.p
  let r := Keys.dot R.u (Receiver.row T R.x) + Keys.dot L.b R.u
  decide (0 < h ∧ 0 ≤ R.n ∧ h ∣ (L.modulus : ℤ) ∧ R.g * L.p ∣ (L.modulus : ℤ) ∧
    2 * R.g ∣ Receiver.val T R.u * R.e ∧ R.g ∣ r ∧ ¬ R.g * L.p ∣ r ∧
    2 * h ∣ Receiver.val T R.x + 2 * Keys.dot L.b R.x - 2 * R.n)

/- For a verified probe of precision `h`, the set bits are the numbers `R.n + j * h` for
`j < L.modulus / h`. If `R.n < h`, these are all the lifts of its target that lie below the common
modulus. -/
def spread (L : LocalTable) (R : Probe) : ℕ :=
  let h := (R.precision L.p).toNat
  Mask.union (fun j => 1 <<< (R.n.toNat + j*h)) (List.range (L.modulus / h))

/- Verify the lifting data and the mask. -/
def check (L : LocalTable) (T : Gram3) : Bool :=
  let rs := (List.range L.count).map L.read
  rs.all (L.verify T) && (Mask.union L.spread rs == L.mask)

private theorem verify_sound {L : LocalTable} {T : Gram3} {R : Probe}
    (h : L.verify T R = true) : 0 < R.precision L.p ∧ 0 ≤ R.n ∧
      R.correct T L.b L.p L.modulus := by
  simp only [verify, decide_eq_true_eq, Keys.dot_eq, Receiver.val_eq,
    Receiver.row_fun] at h
  simpa only [Probe.correct, Extension.slope, Extension.value, one_mul, mul_one, mul_zero,
    zero_mul, add_zero] using h

private theorem spread_sound {L : LocalTable} {R : Probe} {n : ℕ}
    (hp : 0 < R.precision L.p) (hn : 0 ≤ R.n) (h : (L.spread R).testBit n = true) :
    R.precision L.p ∣ (n : ℤ) - R.n := by
  obtain ⟨j, _, hj⟩ := Mask.of_union h
  have he : n = R.n.toNat + j * (R.precision L.p).toNat := by
    simp [Nat.one_shiftLeft, Nat.testBit_two_pow] at hj
    omega
  rw [he, Nat.cast_add, Nat.cast_mul, Int.toNat_of_nonneg hn, Int.toNat_of_nonneg hp.le]
  exact ⟨j, by ring⟩

/- If the shifted and rescaled residue is accepted, there is a local point. -/
theorem soluble {L : LocalTable} [Fact L.p.Prime] {A : Extension} (hc : L.check A.T = true)
    (hs : A.T.IsSymm) {v : Vec3} {a w : ℤ} {m n : ℕ} (hu : IsCoprime (L.p : ℤ) a)
    (hlin : ∀ i, (L.modulus : ℤ) ∣ (A.T *ᵥ v) i + w * A.b i - a * L.b i)
    (hm : 2 * (L.modulus : ℤ) ∣ A.value v w + 2 * a ^ 2 * n - 2 * m)
    (hn : L.mask.testBit n = true) : A.solubleAt L.p m w := by
  simp only [check, Bool.and_eq_true, beq_iff_eq] at hc
  rw [← hc.2] at hn
  obtain ⟨R,hr,hbit⟩ := Mask.of_union hn
  obtain ⟨hp, h0, hR⟩ := verify_sound (List.all_eq_true.mp hc.1 R hr)
  have hrn := spread_sound hp h0 hbit
  have hq : R.precision L.p ∣ (L.modulus : ℤ) := hR.1
  have hlin' : ∀ i, R.precision L.p ∣ (A.T *ᵥ v) i + w * A.b i - a * L.b i :=
    fun i => hq.trans (hlin i)
  have hR' : R.correct A.T L.b L.p (R.precision L.p) := by
    refine ⟨dvd_refl _, ?_, hR.2.2⟩
    exact ⟨R.e, by unfold Probe.precision; ring⟩
  apply Probe.apply hR' hs hu hlin'
  have hdiff := dvd_sub ((mul_dvd_mul_left 2 hq).trans hm)
    ((mul_dvd_mul_left 2 hrn).mul_left (a ^ 2))
  convert hdiff using 1
  ring

end LocalTable

end NumberTheory.QuadraticForms.Internal
