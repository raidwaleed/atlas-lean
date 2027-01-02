/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.QuadraticForms.Internal.TernaryStages
import MathlibExt.NumberTheory.QuadraticForms.Internal.ClearDenominator
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Transport of discriminant marks

A rational isometry between two forms of the same nonzero determinant is invertible on the
discriminant group if its denominator is prime to that determinant. This lets a transfer
argument keep a residue condition without having to track the particular automorphism
induced by each change of coordinates.
-/

open Matrix

namespace NumberTheory.QuadraticForms.Internal

private abbrev Vec := Fin 3 → ℤ
private abbrev Mat := Matrix (Fin 3) (Fin 3) ℤ

public theorem map_dvd {d : ℤ} (P : Matrix (Fin 3) (Fin 3) ℤ) {x : Fin 3 → ℤ}
    (h : ∀ i, d ∣ x i) :
    ∀ i, d ∣ (P *ᵥ x) i := by
  intro i
  change d ∣ ∑ j, P i j * x j
  exact Finset.dvd_sum fun j _ => (h j).mul_left (P i j)

private theorem reflect_dvd {d : ℤ} {P : Mat} (hp : IsCoprime P.det d) {x : Vec}
    (h : ∀ i, d ∣ (P *ᵥ x) i) : ∀ i, d ∣ x i := by
  have hh := map_dvd P.adjugate h
  rw [adjugate_mulVec_mulVec] at hh
  exact fun i => hp.symm.dvd_of_dvd_mul_left (hh i)

private theorem det_coprime {d a : ℤ} {T B P : Mat} (hd : T.det = d) (hb : B.det = d)
    (hne : d ≠ 0) {n : ℤ} (hc : IsCoprime a n) (heq : Pᵀ * B * P = a ^ 2 • T) :
    IsCoprime P.det n := by
  have h := congrArg Matrix.det heq
  rw [det_mul, det_mul, det_transpose, det_smul, hd, hb, Fintype.card_fin] at h
  have h' : P.det * P.det = (a ^ 2) ^ 3 := by
    apply mul_right_cancel₀ hne
    rw [mul_right_comm, h]
  exact (show IsCoprime ((a ^ 2) ^ 3) n from hc.pow_left.pow_left).of_isCoprime_of_dvd_left
    ⟨P.det, h'.symm⟩

private theorem order_preserved {d a : ℤ} {x y : Vec} {P : Mat}
    (hp : IsCoprime P.det d) (ha : IsCoprime a d) (h : ∀ i, d ∣ a * y i - (P *ᵥ x) i) (r : ℤ) :
    (∀ i, d ∣ r * y i) ↔ (∀ i, d ∣ r * x i) := by
  constructor
  · intro hy
    apply reflect_dvd (x := r • x) hp
    rw [mulVec_smul]
    intro i
    change d ∣ r * (P *ᵥ x) i
    have hh := dvd_sub ((hy i).mul_left a) ((h i).mul_left r)
    convert hh using 1
    ring
  · intro hx i
    have hh := map_dvd (x := r • x) P hx
    rw [mulVec_smul] at hh
    apply ha.symm.dvd_of_dvd_mul_left
    have h' : d ∣ r * (P *ᵥ x) i := hh i
    convert dvd_add ((h i).mul_left r) h' using 1
    ring

private theorem radical_preserved {d a : ℤ} {x y : Vec} {P B T : Mat}
    (hp : IsCoprime P.det d) (ha : IsCoprime a d) (h : ∀ i, d ∣ a * y i - (P *ᵥ x) i)
    (heq : Pᵀ * B * P = a ^ 2 • T) (hr : ∀ i, d ∣ (T *ᵥ x) i) : ∀ i, d ∣ (B *ᵥ y) i := by
  have hh := map_dvd (Pᵀ * B) (x := a • y - P *ᵥ x) h
  rw [mulVec_sub, mulVec_smul, mulVec_mulVec, heq, smul_mulVec,
    ← mulVec_mulVec] at hh
  have ht : IsCoprime Pᵀ.det d := by rwa [det_transpose]
  apply reflect_dvd ht
  intro i
  apply ha.symm.dvd_of_dvd_mul_left
  have hi : d ∣ a * (Pᵀ *ᵥ B *ᵥ y) i - a ^ 2 * (T *ᵥ x) i := hh i
  convert dvd_add hi ((hr i).mul_left (a ^ 2)) using 1
  ring

/- A rational isometry between forms of the same nonzero determinant transports the radical and its
orders at any modulus prime to the denominator. -/
public theorem transport_modulus {n a : ℤ} {x y : Fin 3 → ℤ}
    {T B P : Matrix (Fin 3) (Fin 3) ℤ} (hd : T.det ≠ 0) (hb : B.det = T.det)
    (ha : IsCoprime a n) (heq : Pᵀ * B * P = a ^ 2 • T)
    (h : ∀ i, n ∣ a * y i - (P *ᵥ x) i) (hr : ∀ i, n ∣ (T *ᵥ x) i) :
    (∀ i, n ∣ (B *ᵥ y) i) ∧ ∀ r : ℤ, (∀ i, n ∣ r * y i) ↔ (∀ i, n ∣ r * x i) := by
  have hp := det_coprime rfl hb hd ha heq
  exact ⟨radical_preserved hp ha h heq hr, order_preserved hp ha h⟩

/- An admissible rational step preserves both the lifted condition and the represented value. -/
public theorem Extension.lifted.step {A : Extension} {w r : ℤ}
    {B C R : Matrix (Fin 3) (Fin 3) ℤ} {y z : Fin 3 → ℤ} (h : A.lifted w B y)
    (hr : 0 < r) (hc : IsCoprime r A.T.det) (hR : Rᵀ * C * R = r ^ 2 • B)
    (hy : R *ᵥ y = r • z) : A.lifted w C z ∧ z ⬝ᵥ C *ᵥ z = y ⬝ᵥ B *ᵥ y := by
  obtain ⟨P, a, ha, hcop, hp, hmark⟩ := h
  refine ⟨⟨R * P, a * r, mul_pos ha hr, hcop.mul_left hc, ?_, ?_⟩, scaled_value hr.ne' hR hy⟩
  · calc
      _ = Pᵀ * (Rᵀ * C * R) * P := by rw [transpose_mul]; simp only [Matrix.mul_assoc]
      _ = _ := by
        rw [hR, Matrix.mul_smul, Matrix.smul_mul, hp, smul_smul, mul_pow, mul_comm (r ^ 2)]
  · have hh := map_dvd R (x := a • y - P *ᵥ A.shift w) hmark
    rw [mulVec_sub, mulVec_smul, hy, mulVec_mulVec] at hh
    simpa only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_assoc] using hh

public theorem Extension.shift_norm {A : Extension} {m : ℕ} {w : ℤ} {y : Fin 3 → ℤ}
    (hy : y ⬝ᵥ A.T *ᵥ y = -A.T.det * A.residual m w) :
    2 * A.T.det ^ 2 ∣ y ⬝ᵥ A.T *ᵥ y - A.shift w ⬝ᵥ A.T *ᵥ A.shift w := by
  refine ⟨(m : ℤ) - A.t * w ^ 2, ?_⟩
  rw [hy, shift, mulVec_smul, mulVec_adjugate_mulVec, residual, discriminant]
  simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul, dotProduct_comm A.b]
  ring

public theorem Extension.marked_of_orbit {A : Extension} {m : ℕ} {w : ℤ} {y : Fin 3 → ℤ}
    (hu : A.uniqueMark w) (hy : y ⬝ᵥ A.T *ᵥ y = -A.T.det * A.residual m w)
    (hr : ∀ i, A.T.det ∣ (A.T *ᵥ y) i)
    (ho : ∀ r : ℤ, (∀ i, A.T.det ∣ r * y i) ↔ (∀ i, A.T.det ∣ r * A.shift w i)) :
    A.marked m w := by
  obtain ⟨Q, hQ, hres⟩ := hu y hr (shift_norm hy) ho
  exact ⟨Q *ᵥ y, by rw [pull_pairing, hQ, hy], hres⟩

/- A vector returned to the original form can be adjusted to the exact required residue. -/
public theorem Extension.marked_of_return {A : Extension} {m : ℕ} {w a : ℤ}
    {P : Matrix (Fin 3) (Fin 3) ℤ} {y : Fin 3 → ℤ} (hd : A.T.det ≠ 0)
    (hu : A.uniqueMark w) (ha : IsCoprime a A.T.det) (heq : Pᵀ * A.T * P = a ^ 2 • A.T)
    (hy : y ⬝ᵥ A.T *ᵥ y = -A.T.det * A.residual m w)
    (hz : ∀ i, A.T.det ∣ a * y i - (P *ᵥ A.shift w) i) : A.marked m w := by
  have hp := det_coprime rfl rfl hd ha heq
  exact marked_of_orbit hu hy (radical_preserved hp ha hz heq (A.shift_radical w))
    (order_preserved hp ha hz)

private theorem solve_modulo {a r : ℤ} (ha : IsCoprime a r) (hr : 0 < r) (z : Vec) :
    ∃ y : Vec, (∀ i, 0 ≤ y i ∧ y i < r) ∧ ∀ i, r ∣ a * y i - z i := by
  choose y hy h using fun i => solve_congruence ha hr (z i)
  exact ⟨fun i => y i, fun i => ⟨Int.natCast_nonneg _, hy i⟩, h⟩

public theorem same_mark_norm {a r : ℤ} {T B P : Matrix (Fin 3) (Fin 3) ℤ} {x y : Fin 3 → ℤ}
    (hb : B.IsSymm) (he : ∀ i, 2 ∣ B i i) (ha : IsCoprime a (2 * r ^ 2))
    (hi : Pᵀ * B * P = a ^ 2 • T) (hxy : ∀ i, r ∣ a * y i - (P *ᵥ x) i)
    (hy : ∀ i, r ∣ (B *ᵥ y) i) : 2 * r ^ 2 ∣ y ⬝ᵥ B *ᵥ y - x ⬝ᵥ T *ᵥ x := by
  choose u hu using hxy
  have e : P *ᵥ x = a • y - r • u := by
    ext i
    change (P *ᵥ x) i = a * y i - r * u i
    rw [← hu i, sub_sub_cancel]
  have hd : r ∣ u ⬝ᵥ B *ᵥ y := by
    change r ∣ ∑ i, u i * (B *ᵥ y) i
    exact Finset.dvd_sum fun i _ => (hy i).mul_left (u i)
  obtain ⟨k, hk⟩ := hd
  obtain ⟨j, hj⟩ := even_value hb he u
  have hval : (P *ᵥ x) ⬝ᵥ B *ᵥ (P *ᵥ x) = a ^ 2 * (x ⬝ᵥ T *ᵥ x) := by
    rw [pull_pairing, hi, smul_mulVec, dotProduct_smul, smul_eq_mul]
  rw [e] at hval
  simp only [mulVec_sub, mulVec_smul, sub_dotProduct, dotProduct_sub, smul_dotProduct,
    dotProduct_smul, smul_eq_mul, hb.dotProduct_mulVec_comm (x := y) (y := u), hk, hj] at hval
  apply (show IsCoprime (a ^ 2) (2 * r ^ 2) from ha.pow_left).symm.dvd_of_dvd_mul_left
  refine ⟨a * k - j, ?_⟩
  linear_combination hval

/- Let `r > 0` divide `T.det` and let `p` divide `r`. Every vector in the radical of `T` modulo `r`
that is nonzero modulo `p` must have a partner with coordinates in `[0, r)`, in the radical of `B`
modulo `r`, nonzero modulo `p` and of the same norm modulo `2 * r ^ 2`. -/
@[expose] public def RadicalImage (T B : Matrix (Fin 3) (Fin 3) ℤ) : Prop :=
  ∀ (r p : ℤ) (x : Fin 3 → ℤ), 0 < r → r ∣ T.det → p ∣ r →
    (∀ i, r ∣ (T *ᵥ x) i) → (¬ ∀ i, p ∣ x i) →
    ∃ y : Fin 3 → ℤ, (∀ i, 0 ≤ y i ∧ y i < r) ∧ (∀ i, r ∣ (B *ᵥ y) i) ∧
      (¬ ∀ i, p ∣ y i) ∧ 2 * r ^ 2 ∣ y ⬝ᵥ B *ᵥ y - x ⬝ᵥ T *ᵥ x

/- A lifted vector certifies transport of all radical classes, not just its own class. -/
public theorem Extension.lifted.radicalImage {A : Extension} {w : ℤ}
    {B : Matrix (Fin 3) (Fin 3) ℤ} {v : Fin 3 → ℤ} (h : A.lifted w B v)
    (hb : B.PosDef) (he : ∀ i, 2 ∣ B i i) (hd : B.det = A.T.det) (h2 : 2 ∣ A.T.det) :
    RadicalImage A.T B := by
  obtain ⟨P, a, _, hc, hi, _⟩ := h
  have hne : A.T.det ≠ 0 := hd ▸ hb.det_pos.ne'
  have hp := det_coprime rfl hd hne hc hi
  intro r p x hr hrd hpr hx hprim
  have hcr := hc.of_isCoprime_of_dvd_right hrd
  have hpr' := hp.of_isCoprime_of_dvd_right hrd
  obtain ⟨y, hy, hxy⟩ := solve_modulo hcr hr (P *ᵥ x)
  have hrad := radical_preserved hpr' hcr hxy hi hx
  refine ⟨y, hy, hrad, ?_, same_mark_norm hb.isHermitian.isSymm he
    ((hc.of_isCoprime_of_dvd_right h2).mul_right hcr.pow_right) hi hxy hrad⟩
  intro hpy
  apply hprim
  apply reflect_dvd (hp.of_isCoprime_of_dvd_right (hpr.trans hrd))
  intro i
  have h1 := hpr.trans (hxy i)
  have h3 := dvd_sub ((hpy i).mul_left a) h1
  rwa [sub_sub_cancel] at h3

end NumberTheory.QuadraticForms.Internal
